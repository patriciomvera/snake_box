import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s35465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 57349) (lf 57349)) (node (lf 12148056197) (lf 819754091852234796) (lf 12148056197) (lf 12148056197)) (node (lf 119860459299010) (lf 1117004865827897420) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826572574823) (lf 1130522265135022122) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155085) (lf 117659824873524) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 119853881704492) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 1008926170815397978) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264484952) (lf 882806691161735176) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10256524826167014998022) (lf 123159664394251) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1126004372998013082) (lf 9150539922645040398388) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1558297154224275530) (lf 1103500665089097736) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 828753601639006240) (lf 3260685) (lf 3260685))) (node (node (lf 14832328853) (lf 810731503327019032) (lf 14832328853) (lf 14832328853)) (node (lf 15369609413) (lf 1008906379606097974) (lf 15369609413) (lf 15369609413)) (node (lf 1603338648727093284) (lf 1130534358420930582) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3195211) (lf 1044949475108126800) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597573) (lf 83571943768088) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 117659958427692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 1008922871877861460) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317723713640) (lf 16845832286) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1695879) (lf 1116991672695062580) (lf 1695879) (lf 1695879)) (node (lf 1098979476296204436) (lf 126451354222636) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311307530389) (lf 1144034160576168026) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056429) (lf 7231790286609372577804) (lf 2056429) (lf 2056429))) (node (node (lf 18143619768341) (lf 1035951066443415563) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819325087) (lf 9371927873127721943092) (lf 12819325087) (lf 12819325087)) (node (lf 1810645) (lf 1130507969470382092) (lf 1810645) (lf 1810645)) (node (lf 3326231) (lf 855785095276511268) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 963882480644489240) (lf 4228112411) (lf 4228112411)) (node (lf 14430036163) (lf 1026938375267713082) (lf 14430036163) (lf 14430036163)) (node (lf 61029808136231) (lf 1130493677161185312) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 8781695125257353756746) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 102258474057739) (lf 4630683653) (lf 4630683653)) (node (lf 1908921) (lf 102262098051116) (lf 1908921) (lf 1908921)) (node (lf 7449747535) (lf 1117009263874408532) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 1130534361507938372) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 1144014369970962486) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 819754095341912116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270018969750) (lf 9371981942711529554020) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445881521099734106302) (lf 828744804740546580) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88520954929289) (lf 126451354222603) (lf 88520954929289) (lf 88520954929289)) (node (lf 140750240546976) (lf 98963563561012) (lf 140750240546976) (lf 140750240546976)) (node (lf 1585320401457315920) (lf 1130507970007253012) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227943) (lf 1044936279760633894) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884619280) (lf 1026938372986011672) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564253833) (lf 1026922977138868282) (lf 14564253833) (lf 14564253833)) (node (lf 1908841) (lf 137999447474208) (lf 1908841) (lf 1908841)) (lf 3408225))) (node (node (node (lf 1122439) (lf 9060565036) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 1026937269984591916) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 1035953272982913124) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147447) (lf 138003205570648) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 1144016568389681163) (lf 14295408787) (lf 14295408787)) (node (lf 16711622837) (lf 963882482523537460) (lf 16711622837) (lf 16711622837)) (node (lf 15101272279) (lf 1130485978969063432) (lf 15101272279) (lf 15101272279)) (node (lf 3293443) (lf 882806692101259286) (lf 3293443) (lf 3293443))) (node (node (lf 10404224882845061103626) (lf 1008889885857513496) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8338874188302428700867) (lf 954863184077553718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806339) (lf 1130496975025029142) (lf 6778806339) (lf 6778806339)) (node (lf 3277119) (lf 972881985465417790) (lf 3277119) (lf 3277119))) (node (node (lf 11476967587) (lf 9371954879332323426328) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874766020744) (lf 1008923977966157900) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 2040041) (lf 138001058676774) (lf 2040041) (lf 2040041)) (lf 3441003)))) (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 1026919682161262724) (lf 117659824193580) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921869) (lf 1026938377012543572) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324271) (lf 134702926594110) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13758472325) (lf 1008905281637974068) (lf 13758472325) (lf 13758472325)) (node (lf 12282388627) (lf 1026943867054456876) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 1026940568922259546) (lf 14430134467) (lf 14430134467)) (node (lf 136905775456473) (lf 101164197330952) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 100615985504407) (lf 14362165259) (lf 100615985504407) (lf 100615985504407)) (node (lf 434221) (lf 1026938374865059892) (lf 434221) (lf 434221)) (node (lf 1126020867820241098) (lf 1103509461182251016) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211535) (lf 891813892027105312) (lf 3211535) (lf 3211535))) (node (node (lf 14832279693) (lf 8412535036313332006936) (lf 14832279693) (lf 14832279693)) (node (lf 125908377247941) (lf 1035927976967716918) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041039229124) (lf 134702523695130) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375437) (lf 127555697705054) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335443) (lf 837753097467133963) (lf 1335443) (lf 1335443)) (node (lf 1515687) (lf 100062672109612) (lf 1515687) (lf 1515687)) (node (lf 130306155323533) (lf 8486529211176512684116) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 138004682702958) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 1144013269854748683) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 136347495776300) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002018649834406084) (lf 9150612004428334268512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105565) (lf 7969660049559096819724) (lf 2105565) (lf 2105565))) (node (node (lf 48930482233367) (lf 1117015861950873696) (lf 48930482233367) (lf 48930482233367)) (node (lf 17114325151) (lf 1008905280094470196) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701855) (lf 1130517865075179532) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244315) (lf 972878685588357156) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 9150503878454858579992) (lf 6375858207) (lf 6375858207)) (node (lf 15503909063) (lf 8412697184591615311930) (lf 15503909063) (lf 15503909063)) (node (lf 131407143526567) (lf 134702523744288) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277145) (lf 1071984262045827166) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221568645) (lf 14362402860) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 117661435002924) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1026940576170016858) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 138001997611078) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 981886982408585274) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 7527109350565335220276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 1117018059967430756) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067257) (lf 936849887495585812) (lf 17249067257) (lf 17249067257))) (node (node (lf 88520954912905) (lf 1144040757645852683) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033746499) (lf 1144013269855240244) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 137998642167828) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195179) (lf 972868785286086694) (lf 3195179) (lf 3195179))) (node (node (lf 1319071) (lf 1117010365533585432) (lf 1319071) (lf 1319071)) (node (lf 14027366537) (lf 9150620990736868098106) (lf 14027366537) (lf 14027366537)) (node (lf 66528037642341) (lf 1130496975964553252) (lf 66528037642341) (lf 66528037642341)) (lf 3514795))) (node (node (node (lf 1122313) (lf 7516553227) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 1144030862041055276) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 1144039664040001636) (lf 14027448525) (lf 14027448525)) (node (lf 17114800375) (lf 1103512766159634536) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295441557) (lf 981901276059746388) (lf 14295441557) (lf 14295441557)) (node (lf 1515673) (lf 8486421107193269551156) (lf 1515673) (lf 1515673)) (node (lf 136903762043033) (lf 1103472077786349576) (lf 136903762043033) (lf 136903762043033)) (node (lf 3482023) (lf 101165136855062) (lf 3482023) (lf 3482023))) (node (node (lf 12550660251) (lf 83570400264216) (lf 12550660251) (lf 12550660251)) (node (lf 46734412128261) (lf 1008923976489762870) (lf 46734412128261) (lf 46734412128261)) (node (lf 7181459491) (lf 1130507970141470742) (lf 7181459491) (lf 7181459491)) (node (lf 3178821) (lf 972885284000301124) (lf 3178821) (lf 3178821))) (node (node (lf 12013887651) (lf 9150611964845915668504) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 1144031966787518540) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098570) (lf 1130514568285077542) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3285391)))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 1035926877187244076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495237412451287052) (lf 1117010369560117332) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203773452495) (lf 138001998348358) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647185) (lf 1035926879402246196) (lf 647185) (lf 647185)) (node (lf 1482805) (lf 1117015860944044076) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 1035947768177016922) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9445854497302812360888) (lf 5534689831825006821388) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 118209782145171) (lf 1008926172358901850) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216705583) (lf 1117010367412633652) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305051) (lf 1130484879725854732) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 101165807943712) (lf 3326223) (lf 3326223))) (node (node (lf 120956615032972) (lf 7822257240352062128152) (lf 120956615032972) (lf 120956615032972)) (node (lf 8412670172895966150788) (lf 1116992771199942710) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 1130512368456482842) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490125) (lf 972885277960503364) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 1035911486239457304) (lf 872488965) (lf 872488965)) (node (lf 15637880999) (lf 918836583665713196) (lf 15637880999) (lf 15637880999)) (node (lf 8707800064226900869260) (lf 9371972926716181774420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1666396739890462770) (lf 1130517868430622782) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436088337) (lf 954863185621057590) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 1144050653250650156) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834291348) (lf 9371981940512506298464) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153058959936815324) (lf 828750301761896460) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 48929945329673) (lf 125351439925259) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819308705) (lf 1026919678201331764) (lf 12819308705) (lf 12819308705)) (node (lf 105785658228184424664121374) (lf 1130485979774369812) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178785) (lf 828755801064947750) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 8412670144302153367576) (lf 10671579287) (lf 10671579287)) (node (lf 14027382981) (lf 9150566947541339553850) (lf 14027382981) (lf 14027382981)) (node (lf 131407143297191) (lf 1130511269347491872) (lf 131407143297191) (lf 131407143297191)) (lf 3473755))) (node (node (node (lf 11074183301) (lf 119852807585803) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1035940071326973996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 1117012568717590618) (lf 14027448519) (lf 14027448519)) (node (lf 9224480056518695862450) (lf 134703731163210) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801122323) (lf 1035930177937129530) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107974297) (lf 8264979113515059462196) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549291054346960920) (lf 1117019159479058534) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 2105593) (lf 909808494898135060) (lf 2105593) (lf 2105593))) (node (node (lf 7969714099905612644488) (lf 1144050653854679160) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13624713411) (lf 8412553067204515938358) (lf 13624713411) (lf 13624713411)) (node (lf 1013430876934635680) (lf 1103466581167652886) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375405) (lf 891813892698193962) (lf 3375405) (lf 3375405))) (node (node (lf 15100813465) (lf 981868288764755992) (lf 15100813465) (lf 15100813465)) (node (lf 15638143185) (lf 1144016568390074426) (lf 15638143185) (lf 15638143185)) (node (lf 15638257893) (lf 1130514568150859812) (lf 15638257893) (lf 15638257893)) (lf 3457381))) (node (node (node (lf 1188963496369373188) (lf 139646432804875) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7449600047) (lf 126458199326764) (lf 7449600047) (lf 7449600047)) (node (lf 123159329751244) (lf 14362214506) (lf 123159329751244) (lf 123159329751244)) (node (lf 17114783975) (lf 828744803935240200) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408773) (lf 1035944469373550603) (lf 14295408773) (lf 14295408773)) (node (lf 4228341803) (lf 9371864822732938641460) (lf 4228341803) (lf 4228341803)) (node (lf 14564368537) (lf 134702523547656) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 828750302701420570) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 7527082313574408159256) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565911115702276) (lf 117659958902838) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15504007363) (lf 1130512368188047382) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 972886383511928902) (lf 3342661) (lf 3342661))) (node (node (lf 55528357404707) (lf 9150620972045170425880) (lf 55528357404707) (lf 55528357404707)) (node (lf 99740291233317385788735498) (lf 8486529206778466173004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164155175485482) (lf 1130534359494672422) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282290339) (lf 1144013269854748716) (lf 12282290339) (lf 12282290339)) (node (lf 130306155323595) (lf 9150566961834990714964) (lf 130306155323595) (lf 130306155323595)) (node (lf 139654017630414) (lf 138002669437008) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 647199) (lf 98963160465419) (lf 647199) (lf 647199)) (node (lf 99517816152213) (lf 125351842578476) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 119854284488794) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 6124985642184786214924) (lf 2089211) (lf 2089211))) (node (node (lf 7896026202252887867526) (lf 1117012563415990362) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11732696719070832476190) (lf 8486484157588052852788) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101305045) (lf 1130491476795719692) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 882793494203629600) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 837753100688637976) (lf 2214846487) (lf 2214846487)) (node (lf 1468229558381068294) (lf 8265096210403906191418) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 57731273252903) (lf 1103509462390210586) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 1044943972181196870) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 1116976279532273688) (lf 1409392645) (lf 1409392645)) (node (lf 12416491657) (lf 1008908577555300396) (lf 12416491657) (lf 12416491657)) (node (lf 1695823) (lf 9371981933915436531796) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 1130534361105285182) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 1035927978913873974) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 963870387895451700) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004270019068102) (lf 1144037459111051360) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1720444884563640382) (lf 909828289194442764) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10330573015638421454856) (lf 1144039658134208523) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 17248542881) (lf 1035926877456089140) (lf 17248542881) (lf 17248542881)) (node (lf 53332690018385) (lf 1130496974890811412) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326241) (lf 909828290939273254) (lf 3326241) (lf 3326241))) (node (node (lf 1318945) (lf 9150539907251877609496) (lf 1318945) (lf 1318945)) (node (lf 14564335815) (lf 1008908578629353530) (lf 14564335815) (lf 14564335815)) (node (lf 8781695141208057757862) (lf 1103496268653133856) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277151))) (node (node (node (lf 73735) (lf 125351036813323) (lf 73735) (lf 73735)) (node (lf 1523883) (lf 1144026463994478636) (lf 1523883) (lf 1523883)) (node (lf 16040714439) (lf 123159664476256) (lf 16040714439) (lf 16040714439)) (node (lf 2007221) (lf 134704133816400) (lf 2007221) (lf 2007221))) (node (node (lf 10182981044251920580612) (lf 102263641997370) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639129) (lf 837768494254080052) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509781) (lf 1144050653250650218) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195139) (lf 828752501456273430) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 918817891967926296) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 9371783759039157452854) (lf 14161600707) (lf 14161600707)) (node (lf 9445746396616225063072) (lf 1103472078725873686) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3391797) (lf 7969903260431649685546) (lf 3391797) (lf 3391797))) (node (node (lf 2617548835) (lf 8486511163792654336024) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874766020804) (lf 8043735291414593568844) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1908967) (lf 1130531060825522212) (lf 1908967) (lf 1908967)) (lf 3228009))) (node (node (node (lf 106507) (lf 837768490630152203) (lf 106507) (lf 106507)) (node (lf 3691405347) (lf 139652339056684) (lf 3691405347) (lf 3691405347)) (node (lf 5704933395) (lf 139652339056752) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 828753600028393480) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 8412670159695316156468) (lf 105015911276699) (lf 105015911276699)) (node (lf 9150593986187843240088) (lf 1103490769484300296) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3326217) (lf 972878684917268506) (lf 3326217) (lf 3326217))) (node (node (lf 10805797013) (lf 8264952076524132401176) (lf 10805797013) (lf 10805797013)) (node (lf 117111747289283) (lf 981884781439172662) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 1130517865746268182) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 936859785516154954) (lf 3260743) (lf 3260743))) (node (node (lf 10773348927598900822020) (lf 1143997876692402200) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416439491) (lf 1035940071998275660) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856929895) (lf 1130511270018580522) (lf 62129856929895) (lf 62129856929895)) (lf 3359091))))) (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 15369412773) (lf 837768490630152236) (lf 15369412773) (lf 15369412773)) (node (lf 119860593516738) (lf 9372062994310682837068) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129856897071) (lf 138000118562858) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9887652990688889487364) (lf 117659824193547) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148170899) (lf 119854284357676) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 9150593986731289870426) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161192) (lf 891813890416492552) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256632915856673923078) (lf 125358687969380) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1126002723126591642) (lf 9371900851529957670964) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558297154224275482) (lf 1130522262853320712) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293453) (lf 8560036935707285307424) (lf 3293453) (lf 3293453))) (node (node (lf 10805747853) (lf 9150395792063801491480) (lf 10805747853) (lf 10805747853)) (node (lf 15369674949) (lf 9371954895824997842998) (lf 15369674949) (lf 15369674949)) (node (lf 130307497681061) (lf 1130491477735243802) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244363) (lf 118759604600920) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204359) (lf 810731504870522904) (lf 1204359) (lf 1204359)) (node (lf 1368229) (lf 981884780365135916) (lf 1368229) (lf 1368229)) (node (lf 121510062301381) (lf 1008922872280514644) (lf 121510062301381) (lf 121510062301381)) (node (lf 202317723713616) (lf 134705745166440) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695903) (lf 1116991671687872523) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 1117019159478976556) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 9372063002007264231514) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056413) (lf 7305577262904345001996) (lf 2056413) (lf 2056413))) (node (node (lf 13745439023113) (lf 123154362876000) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325179) (lf 8412724202890844700724) (lf 17114325179) (lf 17114325179)) (node (lf 1810637) (lf 1130511268005314572) (lf 1810637) (lf 1810637)) (node (lf 3490073) (lf 882806693040783396) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 8265060162915189489688) (lf 6375596059) (lf 6375596059)) (node (lf 15503777987) (lf 117660227338298) (lf 15503777987) (lf 15503777987)) (node (lf 108203214782563847118798918) (lf 1103473178908606496) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 1071971067906211920) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 112155286667271) (lf 4630814725) (lf 4630814725)) (node (lf 1908873) (lf 1116994970222805036) (lf 1908873) (lf 1908873)) (node (lf 5302214727) (lf 1144030862041284692) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 1130514570432561222) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 1144014369366392843) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 819754095744565300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 125351842627684) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153061709118619838) (lf 828750302298767380) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 101715631349911) (lf 1117019160485757030) (lf 101715631349911) (lf 101715631349911)) (node (lf 1597507) (lf 1116991671688314932) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 1130512368053829652) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260711) (lf 1071957877524906022) (lf 3260711) (lf 3260711))) (node (node (lf 1297089471455674384) (lf 1035945572240769048) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15637995657) (lf 9150611983537613340730) (lf 15637995657) (lf 15637995657)) (node (lf 62129454243941) (lf 1103509462792863776) (lf 62129454243941) (lf 62129454243941)) (lf 3440993))) (node (node (node (lf 1237127) (lf 7113900043) (lf 1237127) (lf 1237127)) (node (lf 3020251149) (lf 116555346772012) (lf 3020251149) (lf 3020251149)) (node (lf 12396644407632502292496) (lf 125358687731812) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800679) (lf 1103509466550960216) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136283283) (lf 1117004866834595916) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622745) (lf 8043699249423435006004) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 1130488177992351752) (lf 123709622509721) (lf 123709622509721)) (node (lf 3318163) (lf 891813891356016662) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033136959498) (lf 1026904284635430936) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1613893) (lf 9150539923744552026166) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 134702523662358) (lf 6778806307) (lf 6778806307)) (node (lf 3309887) (lf 1044939579503476798) (lf 3309887) (lf 3309887))) (node (node (lf 12013838499) (lf 8486529178191163850776) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874766004360) (lf 1035945575730430028) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 61030076801099) (lf 1130507971215212582) (lf 61030076801099) (lf 61030076801099)) (lf 3457387)))) (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 981883680853491756) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1035945576267300948) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 138001461477438) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13691363460) (lf 1008905279020367883) (lf 13691363460) (lf 13691363460)) (node (lf 12550824099) (lf 1035951066443415596) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 1026940569324912730) (lf 14430134419) (lf 14430134419)) (node (lf 141303956185305) (lf 1044936277747367944) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 118208171548823) (lf 14362402928) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 1035945574119817268) (lf 1564735) (lf 1564735)) (node (lf 1126020867820241050) (lf 1130531058946473992) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3244303) (lf 909828290536620064) (lf 3244303) (lf 3244303))) (node (node (lf 87971266199692) (lf 8486322012608304431128) (lf 87971266199692) (lf 87971266199692)) (node (lf 117111747289221) (lf 1035927977370370102) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041039229092) (lf 138001058578458) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391821) (lf 130854232637534) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 117657945825304) (lf 1597587) (lf 1597587)) (node (lf 1368201) (lf 100063074762796) (lf 1368201) (lf 1368201)) (node (lf 130305886822541) (lf 1026937270387376212) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 1130511271360757822) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 837769595309211702) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 139646433312812) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834406036) (lf 9371972933313251541088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 666609716973174796) (lf 2007277) (lf 2007277))) (node (node (lf 48929945346057) (lf 1144037459715145824) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200551866551) (lf 9150593965840568942644) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451407) (lf 137998105296908) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 101166076379172) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 963886878691065880) (lf 10805829787) (lf 10805829787)) (node (lf 127008023044291) (lf 8486484160886587736122) (lf 127008023044291) (lf 127008023044291)) (node (lf 127008828350631) (lf 138001058627616) (lf 127008828350631) (lf 127008828350631)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 14361657355) (lf 10000375941) (lf 10000375941)) (node (lf 58827026571307) (lf 981896874993221676) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 1035947775424774234) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 1130534361642156102) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 981886979388424203) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 7822257255745224917044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 1144039658134306916) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249067233) (lf 972878684514615316) (lf 17249067233) (lf 17249067233))) (node (node (lf 119307817394325) (lf 136348502524010) (lf 119307817394325) (lf 119307817394325)) (node (lf 5570617411) (lf 9372062981116543303732) (lf 5570617411) (lf 5570617411)) (node (lf 141302345441489) (lf 1103509461987557396) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244331) (lf 1044926379995152422) (lf 3244331) (lf 3244331))) (node (node (lf 15100813471) (lf 1144031963297857560) (lf 15100813471) (lf 15100813471)) (node (lf 15638143173) (lf 9371981919621785370682) (lf 15638143173) (lf 15638143173)) (node (lf 1621361843598311524) (lf 134702523777060) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3375461))) (node (node (node (lf 9739988966106397196292) (lf 136348502523948) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468971) (lf 119861129461804) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 126458199359590) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 1130534363923857512) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516071190661) (lf 1008922873824018516) (lf 99516071190661) (lf 99516071190661)) (node (lf 2039993) (lf 918833287144243252) (lf 2039993) (lf 2039993)) (node (lf 15101272277) (lf 1103473177297993736) (lf 15101272277) (lf 15101272277)) (node (lf 3514795) (lf 1044936278686892054) (lf 3514795) (lf 3514795))) (node (node (lf 14698143899) (lf 1116976278525018136) (lf 14698143899) (lf 14698143899)) (node (lf 55531042021381) (lf 1026938374999277622) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 1103489670912180246) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 107764488323140) (lf 3195205) (lf 3195205))) (node (node (lf 15235113123) (lf 9371972893730832941080) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 981896876469731404) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545429098538) (lf 1130517866820010022) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3309935)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 10847144912192639614982) (lf 98963160465452) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495239061920055308) (lf 1144031967324389460) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 17047609574) (lf 134703731900490) (lf 17047609574) (lf 17047609574))) (node (node (lf 385035) (lf 1035926877187244043) (lf 385035) (lf 385035)) (node (lf 3557187605) (lf 1144037459110920236) (lf 3557187605) (lf 3557187605)) (node (lf 1744981) (lf 1035947768579670106) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 5682263784414951669772) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118209782210711) (lf 1035947770123173978) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823216672815) (lf 1144031965176905780) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853205) (lf 1103464381473275916) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 1044936279357980704) (lf 3178773) (lf 3178773))) (node (node (lf 120957017686156) (lf 8264979098121896673304) (lf 120957017686156) (lf 120957017686156)) (node (lf 1630279) (lf 1144014369366818870) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1130514567479771162) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 8781695121958818873412) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 1035911484024225803) (lf 1409359877) (lf 1409359877)) (node (lf 1515685) (lf 954865381221548076) (lf 1515685) (lf 1515685)) (node (lf 8707854109071898132620) (lf 1035944469642133588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023669) (lf 138001460740158) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 117659959091254) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 6863008549512073887796) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 1117015860944126048) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089087) (lf 828752500785184780) (lf 2089087) (lf 2089087))) (node (node (lf 48930482233353) (lf 125353386180708) (lf 48930482233353) (lf 48930482233353)) (node (lf 17248542905) (lf 1026919678603984948) (lf 17248542905) (lf 17248542905)) (node (lf 12913288357932668928030) (lf 1103469879568367636) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211553) (lf 855785095410728998) (lf 3211553) (lf 3211553))) (node (node (lf 12819095707) (lf 8486457120597125791768) (lf 12819095707) (lf 12819095707)) (node (lf 14564253893) (lf 9371927876426256826426) (lf 14564253893) (lf 14564253893)) (node (lf 135805189808295) (lf 1103490771094913056) (lf 135805189808295) (lf 135805189808295)) (lf 3490139))) (node (node (node (lf 13221666949) (lf 123151745122311) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 112157300195372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 1144034166481862746) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 138002266046538) (lf 2040053) (lf 2040053))) (node (node (lf 46732801155093) (lf 1035930175722176523) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515703) (lf 8412553066105004310580) (lf 1515703) (lf 1515703)) (node (lf 1549304248486494232) (lf 1144040757645934694) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 2105569) (lf 828747003898052630) (lf 2105569) (lf 2105569))) (node (node (lf 7969822186296669536392) (lf 810731499300421656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 14161584323) (lf 8486340043499488362550) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214430691488) (lf 1130488178931875862) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3391789) (lf 972878685991010346) (lf 3391789) (lf 3391789))) (node (node (lf 1843361) (lf 981868289167409176) (lf 1843361) (lf 1843361)) (node (lf 14564335753) (lf 1116994970223247418) (lf 14564335753) (lf 14564335753)) (node (lf 15638257893) (lf 134701181026340) (lf 15638257893) (lf 15638257893)) (lf 3506533))) (node (node (node (lf 1188963496839159814) (lf 819754097288069172) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1466419) (lf 14362165292) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 136353804124266) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 828747002958528520) (lf 17114783959) (lf 17114783959))) (node (node (lf 14295670933) (lf 116555346771975) (lf 14295670933) (lf 14295670933)) (node (lf 4228341787) (lf 963886880570114100) (lf 4228341787) (lf 4228341787)) (node (lf 16711950553) (lf 138001058430984) (lf 16711950553) (lf 16711950553)) (node (lf 3227913) (lf 828752501724708890) (lf 3227913) (lf 3227913))) (node (node (lf 120409073901723) (lf 7822230218754297856024) (lf 120409073901723) (lf 120409073901723)) (node (lf 13758931139) (lf 1144031965311123510) (lf 13758931139) (lf 13758931139)) (node (lf 15504007331) (lf 1103492969447112726) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 108863999950918) (lf 3162439) (lf 3162439))) (node (node (lf 55528894341157) (lf 9371981900930087698456) (lf 55528894341157) (lf 55528894341157)) (node (lf 113813212455107) (lf 1026932872743518284) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676941) (lf 134702523826218) (lf 15906676941) (lf 15906676941)) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 837769590141796396) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 9371927890719907987540) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017630414) (lf 134704671424600) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 647215) (lf 98963563118599) (lf 647215) (lf 647215)) (node (lf 1098979476296319140) (lf 1117018059967332396) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1531272257522516036) (lf 1117012562409242714) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056411) (lf 6272559594774731063308) (lf 2056411) (lf 2056411))) (node (node (lf 7896026205551489900678) (lf 1144034161180262490) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11732696719070564040734) (lf 981883681927544884) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 8781695102167609573408) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 837753101091291160) (lf 4228128799) (lf 4228128799)) (node (lf 1468229558850871302) (lf 954865383100809274) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 61029808365639) (lf 1130531060154433562) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375445) (lf 1071965570348073030) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 1143997877296545816) (lf 2483134469) (lf 2483134469)) (node (lf 15637880997) (lf 1026922976333217836) (lf 15637880997) (lf 15637880997)) (node (lf 5436465227) (lf 116555749605460) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 1130512371275055172) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 100064618692662) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 8043600170231632674868) (lf 105015642742935) (lf 105015642742935)) (node (lf 972895731106496662) (lf 9372063005305799114848) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1720444884563509310) (lf 936849886958714892) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88520954929301) (lf 126452897759334) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515681) (lf 1035926877858742324) (lf 1515681) (lf 1515681)) (node (lf 53332690018337) (lf 134702523645972) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 936849888703545382) (lf 3227941) (lf 3227941))) (node (node (lf 53328528793625) (lf 9371900836136794882072) (lf 53328528793625) (lf 53328528793625)) (node (lf 15638077639) (lf 9371954898024021098554) (lf 15638077639) (lf 15638077639)) (node (lf 9076843046387410583718) (lf 1130517866417356832) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163))) (node (node (node (lf 188423) (lf 126452897726508) (lf 188423) (lf 188423)) (node (lf 12483649698) (lf 117661971939372) (lf 12483649698) (lf 12483649698)) (node (lf 1071971074416656582) (lf 123159664525408) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023543) (lf 138002668699728) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 1116994971229945914) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 9150422829054728552500) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 1144050653250650224) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 828753600967917590) (lf 3227907) (lf 3227907))) (node (node (lf 50029859659795) (lf 954846689523761176) (lf 50029859659795) (lf 50029859659795)) (node (lf 15235342531) (lf 8486421108292781178934) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 1130493676490096662) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 8781695107665167712298) (lf 3359031) (lf 3359031))) (node (node (lf 2885984291) (lf 1008889886529028120) (lf 2885984291) (lf 2885984291)) (node (lf 972891882010476680) (lf 8265096220299510841420) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16712016101) (lf 1130534359360454692) (lf 16712016101) (lf 16712016101)) (lf 3309929))) (node (node (node (lf 221195) (lf 918833285130780683) (lf 221195) (lf 221195)) (node (lf 3691405331) (lf 1008926169741606956) (lf 3691405331) (lf 3691405331)) (node (lf 6107586627) (lf 1144050659156279416) (lf 6107586627) (lf 6107586627)) (node (lf 16577650871) (lf 747672311242735624) (lf 16577650871) (lf 16577650871))) (node (node (lf 30238247673875) (lf 1144030862645379156) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911211163) (lf 8486457135990288580660) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 1130512367248523272) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 101165405290522) (lf 3178765) (lf 3178765))) (node (node (lf 10805797005) (lf 8412526029114077249560) (lf 10805797005) (lf 10805797005)) (node (lf 125907840311491) (lf 981884781841825846) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339076) (lf 1103500666028621846) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3293511) (lf 111063023206474) (lf 3293511) (lf 3293511))) (node (node (lf 12148056227) (lf 1116976278525575192) (lf 12148056227) (lf 12148056227)) (node (lf 981897982156300482) (lf 9150621000632472748108) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826572574827) (lf 1130512369530224682) (lf 69826572574827) (lf 69826572574827)) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 918833285130780716) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 981902380738756692) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 1130531061228175402) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887797105876965343236) (lf 981883683873701940) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550856883) (lf 1117012562409111596) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 9371954915616207143002) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161176) (lf 936849886690279432) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256632915856606773254) (lf 126458199597158) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 483381) (lf 981902378591273012) (lf 483381) (lf 483381)) (node (lf 1558297154224209946) (lf 134699301978120) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326221) (lf 828755800662294560) (lf 3326221) (lf 3326221))) (node (node (lf 14832378005) (lf 9371756720948718764056) (lf 14832378005) (lf 14832378005)) (node (lf 14295801989) (lf 9150611981338590085174) (lf 14295801989) (lf 14295801989)) (node (lf 128108474179749) (lf 1130494776270176282) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260747) (lf 1044953873154637912) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335431) (lf 819738704125280280) (lf 1335431) (lf 1335431)) (node (lf 12416508069) (lf 1008906378532012076) (lf 12416508069) (lf 12416508069)) (node (lf 130306155323589) (lf 9150593983432754987092) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317723664464) (lf 138004280049768) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 13825720454) (lf 1144013269854748679) (lf 13825720454) (lf 13825720454)) (node (lf 34638307581975) (lf 1144040757645852716) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237781) (lf 8486529217773582450784) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105589) (lf 7453151215494289850380) (lf 2105589) (lf 2105589))) (node (node (lf 48929945346069) (lf 123152416636939) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819292319) (lf 8486511179185817124916) (lf 12819292319) (lf 12819292319)) (node (lf 69825498701915) (lf 1130512367516958732) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 891813892295540772) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 8412634115505134338072) (lf 4228112407) (lf 4228112407)) (node (lf 14430101703) (lf 1144031965579558970) (lf 14430101703) (lf 14430101703)) (node (lf 108203214782563847118798886) (lf 1130494776672829472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178841) (lf 1044953867785846872) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9463472261) (lf 112155286667275) (lf 9463472261) (lf 9463472261)) (node (lf 15637880969) (lf 1144016568389681196) (lf 15637880969) (lf 15637880969)) (node (lf 6375989323) (lf 9372062998708729348180) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 1130517868967493702) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 954865384644313146) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9150404814656219037748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1117018059967381604) (lf 1777753) (lf 1777753)) (node (lf 1153061709118554302) (lf 828753600833699860) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 119307817394327) (lf 1117019159478976523) (lf 119307817394327) (lf 119307817394327)) (node (lf 4765294659) (lf 1144013269855191092) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 1130514567077117972) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309863) (lf 891803991993270310) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884619280) (lf 117657945587736) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564335813) (lf 1035930175990972474) (lf 14564335813) (lf 14564335813)) (node (lf 66527500755045) (lf 1130534359092019232) (lf 66527500755045) (lf 66527500755045)) (lf 3473761))) (node (node (node (lf 1368199) (lf 7516553223) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 116555749425196) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396716465226540220432) (lf 125358687780964) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8523800631) (lf 138004279394398) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268876933) (lf 117661972357204) (lf 10268876933) (lf 10268876933)) (node (lf 16711622837) (lf 8265060178308352278580) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 1103469878763061256) (lf 16711885015) (lf 16711885015)) (node (lf 3326211) (lf 936849887629803542) (lf 3326211) (lf 3326211))) (node (node (lf 10404369013426501148682) (lf 1035911484024389656) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 55531042021443) (lf 9371900852629469298742) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181492323) (lf 138001058545686) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 909834889216999492) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 1026904285038542872) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 117661435297868) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 1130511269750145062) (lf 61030076604459) (lf 61030076604459)) (lf 3506539)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 1008905279020367916) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 117661972119636) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 134703329247300) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253969) (lf 1026919680147488820) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 123152416636972) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 9150612001129799385178) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 1071957875511640072) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 118209782161559) (lf 136353804247160) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576148527) (lf 117659824635956) (lf 34638576148527) (lf 34638576148527)) (node (lf 1126020867820175514) (lf 1130534357481406472) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3260687) (lf 936849888300892192) (lf 3260687) (lf 3260687))) (node (node (lf 120957017735316) (lf 819738702581776408) (lf 120957017735316) (lf 120957017735316)) (node (lf 125907840311429) (lf 9371981917422762115126) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003056068993060733092) (lf 1130507970409906202) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440973) (lf 1071984267011932264) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597603) (lf 1008889888475185176) (lf 1597603) (lf 1597603)) (node (lf 1908903) (lf 1116992771199516716) (lf 1908903) (lf 1908903)) (node (lf 8707854109071898132676) (lf 1026937270790029396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 1130512370872401982) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 837769590141796363) (lf 2214731785) (lf 2214731785)) (node (lf 11437512780695877238806) (lf 136347495825452) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9002984002601856041108) (lf 1035951067114553440) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 8559955859918876213260) (lf 2007261) (lf 2007261))) (node (node (lf 18143619751945) (lf 1035953267681312868) (lf 18143619751945) (lf 18143619751945)) (node (lf 1144019321196298398) (lf 9371954894725486215220) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 12913288357932669026382) (lf 1130534357749841932) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3293467) (lf 1044936279626416164) (lf 3293467) (lf 3293467))) (node (node (lf 10805829783) (lf 8043735262827291246616) (lf 10805829783) (lf 10805829783)) (node (lf 127008023109831) (lf 981886980462428218) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941383) (lf 1103486373048336416) (lf 135805726941383) (lf 135805726941383)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 119852807585799) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 1008918473160097836) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 119861129592922) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 1130517869235929162) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 1026922978682372154) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 963872586918740020) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769369) (lf 9372063007504822370404) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105599) (lf 1044936278552674324) (lf 2105599) (lf 2105599))) (node (node (lf 119307280490633) (lf 136348502524016) (lf 119307280490633) (lf 119307280490633)) (node (lf 6644359235) (lf 963872587052957750) (lf 6644359235) (lf 6644359235)) (node (lf 123709622460577) (lf 1130531059751780372) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260715) (lf 1071947978162028582) (lf 3260715) (lf 3260715))) (node (node (lf 10805829785) (lf 8265123213309972791320) (lf 10805829785) (lf 10805829785)) (node (lf 14564237449) (lf 102262098444346) (lf 14564237449) (lf 14564237449)) (node (lf 1621361844068098148) (lf 1130507971080994852) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3391845))) (node (node (node (lf 9739988966106397196292) (lf 136347495268363) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243495) (lf 123159664394284) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 126458199408742) (lf 15101206735) (lf 15101206735)) (node (lf 16712130775) (lf 5460866824533992112136) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108257235077) (lf 1026937272333533268) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622809) (lf 918833287546896436) (lf 16711622809) (lf 16711622809)) (node (lf 123709622493337) (lf 1130494775062216712) (lf 123709622493337) (lf 123709622493337)) (node (lf 3383707) (lf 7969903249436533407766) (lf 3383707) (lf 3383707))) (node (node (lf 12550627475) (lf 1143997876691894296) (lf 12550627475) (lf 12550627475)) (node (lf 11953868503918561476612) (lf 1035945574254034998) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15369789635) (lf 1130511268676403222) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 1044942878038360132) (lf 3227973) (lf 3227973))) (node (node (lf 8338730055520019054755) (lf 1035911484293300248) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 9150593979034708475980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 137999850127398) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3342703)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 98963563118636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082885) (lf 8412697198885266473044) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902862) (lf 138002266783818) (lf 16040902862) (lf 16040902862))) (node (node (lf 385031) (lf 98963160465415) (lf 385031) (lf 385031)) (node (lf 3557072917) (lf 1035953265466703916) (lf 3557072917) (lf 3557072917)) (node (lf 48933972369429) (lf 9150621008329054142554) (lf 48933972369429) (lf 48933972369429)) (node (lf 9187586568371679461560) (lf 5903624713299868942348) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6715326495144419672198) (lf 1035947767908483083) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216672799) (lf 8265123228703135580212) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832853197) (lf 1130485979237498892) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 8560145022098342395936) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 8412553050711841521688) (lf 1302559) (lf 1302559)) (node (lf 1468216364241534982) (lf 1144014369366868022) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 61029942616135) (lf 1130517866014703642) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 7969903275824812474438) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 83571944275992) (lf 2483101701) (lf 2483101701)) (node (lf 1351817) (lf 117660226895916) (lf 1351817) (lf 1351817)) (node (lf 8707854107422429315212) (lf 1035944470044786772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056437) (lf 1103509464806129726) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 981884783385329718) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 7527091336166825705524) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1144037459111002208) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826438225983) (lf 828753600296828940) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10330573015638421454868) (lf 1117018060974129252) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1564833) (lf 9150611980239078457396) (lf 1564833) (lf 1564833)) (node (lf 12913288357382577569822) (lf 1130491477332590612) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244321) (lf 882806693175001126) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 954846691000483864) (lf 12819095703) (lf 12819095703)) (node (lf 15637995717) (lf 8412724206189379584058) (lf 15637995717) (lf 15637995717)) (node (lf 9076870068535266394310) (lf 1130512368859136032) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162463))) (node (node (node (lf 13221798021) (lf 123154362794028) (lf 13221798021) (lf 13221798021)) (node (lf 12483649698) (lf 112157702848556) (lf 12483649698) (lf 12483649698)) (node (lf 13893198023) (lf 1026943874704900192) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 1130531063375659082) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122309) (lf 102263641948218) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416639129) (lf 8486340042399976734772) (lf 12416639129) (lf 12416639129)) (node (lf 1549304248956297240) (lf 9372063008604333998182) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3162371) (lf 828750302432985110) (lf 3162371) (lf 3162371))) (node (node (lf 7969822190145161576584) (lf 819738698689380376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15235326147) (lf 837769593363054646) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214430625952) (lf 1103469879702585366) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3506477) (lf 101166479032362) (lf 3506477) (lf 3506477))) (node (node (lf 15100813465) (lf 9150566928849641881624) (lf 15100813465) (lf 15100813465)) (node (lf 15638077577) (lf 1144016568390123578) (lf 15638077577) (lf 15638077577)) (node (lf 16712016103) (lf 137999715909668) (lf 16712016103) (lf 16712016103)) (lf 3359079))) (node (node (node (lf 1122437) (lf 819754091852234763) (lf 1122437) (lf 1122437)) (node (lf 3691421747) (lf 14362214444) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 139652339056746) (lf 6107603027) (lf 6107603027)) (node (lf 17114783927) (lf 828750301493461000) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136283269) (lf 116555346771979) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959775259) (lf 8043735278220454035508) (lf 3959775259) (lf 3959775259)) (node (lf 15101272217) (lf 1103486371437723656) (lf 15101272217) (lf 15101272217)) (node (lf 3260681) (lf 828753601236353050) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 963869286504759320) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295802051) (lf 8412697182392592056374) (lf 14295802051) (lf 14295802051)) (node (lf 1035953273856082082) (lf 1130514567211335702) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211591) (lf 1044943977549987910) (lf 3211591) (lf 3211591))) (node (node (lf 55528357404677) (lf 83570400772120) (lf 55528357404677) (lf 55528357404677)) (node (lf 120410416455883) (lf 9150611993433217990732) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906668748) (lf 138001058709546) (lf 15906668748) (lf 15906668748)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 918834384642424876) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871749) (lf 8412724220483030745172) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913489) (lf 138003206307928) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81605370723245044590002182) (lf 98965107114036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1098979476296319124) (lf 1144039658134208556) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1531272257522515988) (lf 1144034160576118874) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056379) (lf 828743704692031500) (lf 2056379) (lf 2056379))) (node (node (lf 7896026205551422750854) (lf 1026943869403299936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 96114251522628260181950494) (lf 981883682330198068) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843421) (lf 1130496974353940492) (lf 1843421) (lf 1843421)) (node (lf 3277079) (lf 828753601907441700) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 9150422813661565763608) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106338197510) (lf 981902378993926202) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 56631493189671) (lf 1130534358689366042) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 8781695123058330501190) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 98959536521227) (lf 4630618117) (lf 4630618117)) (node (lf 15637717129) (lf 1035930175722176556) (lf 15637717129) (lf 15637717129)) (node (lf 5436465223) (lf 1117009263874359380) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 138001863393348) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 100064618741814) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 8264961099116549947444) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270019068054) (lf 1035953265735155812) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1720444884026638398) (lf 1044936278015803404) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84122774184073) (lf 126450951569419) (lf 84122774184073) (lf 84122774184073)) (node (lf 2105529) (lf 9150620987438333214772) (lf 2105529) (lf 2105529)) (node (lf 53332689952801) (lf 138001058529300) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 972878685722574886) (lf 3162407) (lf 3162407))) (node (node (lf 53328528744465) (lf 981902376712224792) (lf 53328528744465) (lf 53328528744465)) (node (lf 14027382921) (lf 8486529196882861523002) (lf 14027382921) (lf 14027382921)) (node (lf 9076870068535266164902) (lf 1103500666699710496) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342687))) (node (node (node (lf 319495) (lf 126450682658827) (lf 319495) (lf 319495)) (node (lf 12483649698) (lf 981901273039798316) (lf 12483649698) (lf 12483649698)) (node (lf 1712209) (lf 1117015867252473952) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 1130531063778312272) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235091) (lf 1116994970222805003) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515701) (lf 9371783757939645825076) (lf 1515701) (lf 1515701)) (node (lf 136903762043093) (lf 1103463281693196296) (lf 136903762043093) (lf 136903762043093)) (node (lf 3252619) (lf 747680007824130070) (lf 3252619) (lf 3252619))) (node (node (lf 50031738740763) (lf 117657945079832) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 8412670160794827784246) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 1103473178237517846) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 882809992917844030) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 1008889886931681304) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476048404616) (lf 9150539935839179931724) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16712016101) (lf 1130496976098770982) (lf 16712016101) (lf 16712016101)) (lf 3359083))) (node (node (node (lf 352267) (lf 954862086109429812) (lf 352267) (lf 352267)) (node (lf 12282405043) (lf 1026940568519524396) (lf 12282405043) (lf 12282405043)) (node (lf 6107586579) (lf 8412724223781565628506) (lf 6107586579) (lf 6107586579)) (node (lf 9372063017957162926262) (lf 828755799051681800) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 30238650343447) (lf 119861129830490) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004372998078634) (lf 954862084163272756) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909905995) (lf 1130514566271811592) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195149) (lf 7969903251635556663322) (lf 3195149) (lf 3195149))) (node (node (lf 14832378011) (lf 8486313005409049673752) (lf 14832378011) (lf 14832378011)) (node (lf 125908377182403) (lf 9371927874227233570870) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727339044) (lf 137998776385558) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342663) (lf 972891881070067792) (lf 3342663) (lf 3342663))) (node (node (lf 15369281699) (lf 1143997876692451352) (lf 15369281699) (lf 15369281699)) (node (lf 113263389532354) (lf 112157703094348) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129856929871) (lf 1130514568553513002) (lf 62129856929871) (lf 62129856929871)) (lf 3424627))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 954862082686615596) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 1008923978503028820) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324303) (lf 1130534359763107882) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017446539126980612) (lf 981883680853491723) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 1144034160575987756) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 8486529214475047567450) (lf 14698602707) (lf 14698602707)) (node (lf 206716307046488) (lf 972878683709308936) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 100615582834835) (lf 126458199326731) (lf 100615582834835) (lf 100615582834835)) (node (lf 483373) (lf 1008923976355545140) (lf 483373) (lf 483373)) (node (lf 1558295504352788506) (lf 137997836861448) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 882806692772347936) (lf 3162383) (lf 3162383))) (node (node (lf 14832377997) (lf 7822239225953552613400) (lf 14832377997) (lf 14832377997)) (node (lf 15369543813) (lf 9371972910223507357750) (lf 15369543813) (lf 15369543813)) (node (lf 130307497435301) (lf 1130496975293464602) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342667) (lf 1071975470918910040) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597575) (lf 837753102634795032) (lf 1597575) (lf 1597575)) (node (lf 11208532105) (lf 1026920777309929516) (lf 11208532105) (lf 11208532105)) (node (lf 114912724033677) (lf 9371954912317672259668) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 134706147819630) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 1144013270459334708) (lf 1140957193) (lf 1140957193)) (node (lf 11437260579116744491030) (lf 7517061164) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311307415701) (lf 1026943867859796064) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105581) (lf 7674512144379207122956) (lf 2105581) (lf 2105581))) (node (node (lf 18143619768329) (lf 123154362925152) (lf 18143619768329) (lf 18143619768329)) (node (lf 17114325175) (lf 1008905279691817012) (lf 17114325175) (lf 17114325175)) (node (lf 53332690034719) (lf 1130514566540247052) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195163) (lf 936849888569327652) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 8486421091800106762264) (lf 6375596055) (lf 6375596055)) (node (lf 15503843527) (lf 8265123232001670463546) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526599) (lf 1130496975696117792) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227993) (lf 1071975465952723032) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10000343173) (lf 116557292929068) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279761125512) (lf 954875276826345516) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449731147) (lf 1008926177660502106) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 134703462727750) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 117660227526714) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9371765743541136310324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 1144039658134257764) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555360443678910) (lf 747678908312502292) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 119307280507017) (lf 1144040758250029158) (lf 119307280507017) (lf 119307280507017)) (node (lf 5033730115) (lf 1116991671688364084) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961617) (lf 1130517865612050452) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326247) (lf 7969903258232626429990) (lf 3326247) (lf 3326247))) (node (node (lf 10805829785) (lf 117657945636888) (lf 10805829785) (lf 10805829785)) (node (lf 15638077637) (lf 1035930176393625658) (lf 15638077637) (lf 15638077637)) (node (lf 66528037642343) (lf 1103473179177041956) (lf 66528037642343) (lf 66528037642343)) (lf 3490145))) (node (node (node (lf 1630343) (lf 9060614188) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 1117009263874179116) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771728) (lf 1117018066275729508) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986798647) (lf 138004682096734) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147957909) (lf 117661971939339) (lf 12147957909) (lf 12147957909)) (node (lf 136901614280857) (lf 8412634130898297126964) (lf 136901614280857) (lf 136901614280857)) (node (lf 14564384921) (lf 1130491476527284232) (lf 14564384921) (lf 14564384921)) (node (lf 3350935) (lf 972878684648833046) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 83569997611032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 981902378725490742) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181459523) (lf 1103486372377247766) (lf 7181459523) (lf 7181459523)) (node (lf 3547567) (lf 936856486981271620) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 1026904285441196056) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 1117010369023246412) (lf 58829979623499) (lf 58829979623499)) (node (lf 58830516477995) (lf 1130512369261789222) (lf 58830516477995) (lf 58830516477995)) (lf 3539307)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 10846928735012479320070) (lf 1026919677798285356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920104460) (lf 117661972168788) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110621361578709332299202606) (lf 134703463465030) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 385041) (lf 1026919677798285323) (lf 385041) (lf 385041)) (node (lf 6863008549520194945170) (lf 123152819290156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 9371972930014716657754) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812360920) (lf 8781695088973470040072) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 100615985488019) (lf 139652339130494) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823216705591) (lf 117659824685108) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224362949183415074970) (lf 1103463281961631756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 972878685319921696) (lf 3293455) (lf 3293455))) (node (node (lf 120957017735308) (lf 9150404799263056248856) (lf 120957017735308) (lf 120957017735308)) (node (lf 125908377182341) (lf 100063075188790) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 1130511268944838682) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 936856480941473860) (lf 3457357) (lf 3457357)))) (node (node (node (lf 873787397950718084) (lf 1026904286984699928) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416508041) (lf 1144014369366392876) (lf 12416508041) (lf 12416508041)) (node (lf 8117504253868195217548) (lf 9150611997831264501844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 1130514569895690302) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 918834388602028086) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503480342) (lf 139646433361964) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002017000365523092) (lf 9150621011627589025888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941725) (lf 8781316788803793485836) (lf 1941725) (lf 1941725))) (node (node (lf 48930482233365) (lf 1035953265466703883) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564857) (lf 8486529193584326639668) (lf 1564857) (lf 1564857)) (node (lf 12913153249393756454942) (lf 1103464382010146836) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 8781695104366632828964) (lf 3326235) (lf 3326235))) (node (node (lf 12819112095) (lf 8265096191712208519192) (lf 12819112095) (lf 12819112095)) (node (lf 8486466157489704943750) (lf 981886980865081402) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941351) (lf 1130507970812559392) (lf 135805726941351) (lf 135805726941351)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 119855827861548) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 1026932871938015276) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 119861129642074) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 1103500669518282826) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 1026922976333217803) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 8043618184630142189620) (lf 12416639157) (lf 12416639157)) (node (lf 1549304248956297300) (lf 1117019159479009382) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 17249018081) (lf 891794096388620308) (lf 17249018081) (lf 17249018081))) (node (node (lf 6789122479188201341064) (lf 139647037456496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13356277955) (lf 8043618185729653817398) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214430691536) (lf 1130534358286712852) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3309867) (lf 855785095679164458) (lf 3309867) (lf 3309867))) (node (node (lf 1319065) (lf 8412697165899917639704) (lf 1319065) (lf 1319065)) (node (lf 15637979273) (lf 1116994970223198266) (lf 15637979273) (lf 15637979273)) (node (lf 136904835916005) (lf 1130512369127571492) (lf 136904835916005) (lf 136904835916005)) (lf 3424613))) (node (node (node (lf 1188959098322862084) (lf 139646432804871) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449468967) (lf 125358687682604) (lf 7449468967) (lf 7449468967)) (node (lf 15101206733) (lf 1144040763551629414) (lf 15101206733) (lf 15101206733)) (node (lf 16712130743) (lf 828743704423596040) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925125) (lf 1035944471588290644) (lf 12147925125) (lf 12147925125)) (node (lf 1531963) (lf 9150503893848021368884) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 1130496974085505032) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 972859989193064470) (lf 3178761) (lf 3178761))) (node (node (lf 14698111123) (lf 6715425574329711493144) (lf 14698111123) (lf 14698111123)) (node (lf 11953940561512599404548) (lf 117659958853686) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789603) (lf 1103490770423824406) (lf 15369789603) (lf 15369789603)) (node (lf 3260741) (lf 936857586492899398) (lf 3260741) (lf 3260741))) (node (node (lf 1351717) (lf 1035911484695953432) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 9371954907919625748556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 1103509463195516966) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3375473)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1116991671687872556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301387) (lf 981901274113589332) (lf 121510062301387) (lf 121510062301387)) (node (lf 17047609550) (lf 134704134553680) (lf 17047609550) (lf 17047609550))) (node (node (lf 385055) (lf 98965107064884) (lf 385055) (lf 385055)) (node (lf 1387137825643986964) (lf 125351439925292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 46734814781461) (lf 9371981937213971415130) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854496202495295672) (lf 6051198665889813790732) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7895918115861830975622) (lf 119855828041818) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11732412989545260630046) (lf 8412697181293080428596) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1810651) (lf 1130488178260787212) (lf 1810651) (lf 1810651)) (node (lf 3227925) (lf 7969876233336327274528) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 8486340027006813945880) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106338197510) (lf 918836586081779770) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616103) (lf 137999044821018) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 936857580453101638) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 83571944325144) (lf 4630585349) (lf 4630585349)) (node (lf 1908901) (lf 981886979388424236) (lf 1908901) (lf 1908901)) (node (lf 8707854109071898083468) (lf 9150621005030519259220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 1130531062570352702) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1026920779659116598) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 7822239241346715402292) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415255) (lf 1117015860944175200) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720444884563640414) (lf 882806691430170636) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10330573011789929414664) (lf 1144039658738401380) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2105535) (lf 9371972909123995729972) (lf 2105535) (lf 2105535)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 891813892429758502) (lf 3277089) (lf 3277089))) (node (node (lf 855771900802187414) (lf 954846691403137048) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13356277897) (lf 1008908578226700346) (lf 13356277897) (lf 13356277897)) (node (lf 9076870068535266394278) (lf 1130514567882424352) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211615))) (node (node (node (lf 1105927) (lf 123151745122315) (lf 1105927) (lf 1105927)) (node (lf 1400994) (lf 1117004865827602476) (lf 1400994) (lf 1400994)) (node (lf 16040714443) (lf 1035951073959657568) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 1130534361910591562) (lf 2007253) (lf 2007253))) (node (node (lf 10182836929063844724740) (lf 102261695397899) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622839) (lf 837768493851426868) (lf 16711622839) (lf 16711622839)) (node (lf 12691900407449987481624) (lf 136347495825514) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3187075) (lf 8560009908611962896406) (lf 3187075) (lf 3187075))) (node (node (lf 7969822190145161560200) (lf 837753097467297816) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 13624729795) (lf 837769593765707830) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214162190496) (lf 1130491477466808342) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3522861) (lf 1044936280029069354) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 8412724187497681911832) (lf 1335331) (lf 1335331)) (node (lf 15638143113) (lf 963886882180726860) (lf 15638143113) (lf 15638143113)) (node (lf 16712016103) (lf 1103509463061299236) (lf 16712016103) (lf 16712016103)) (lf 3457383))) (node (node (node (lf 1253513) (lf 837768495797583924) (lf 1253513) (lf 1253513)) (node (lf 3959873587) (lf 136353804124204) (lf 3959873587) (lf 3959873587)) (node (lf 5704933443) (lf 136353804124272) (lf 5704933443) (lf 5704933443)) (node (lf 16577781975) (lf 828752500516749320) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230218758660702340) (lf 116557293158484) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576050203) (lf 8265096207105371308084) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711884953) (lf 1130507969201946632) (lf 16711884953) (lf 16711884953)) (node (lf 3293449) (lf 936849887898239002) (lf 3293449) (lf 3293449))) (node (node (lf 981886983952621714) (lf 8043591147639215128600) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15369543875) (lf 8486484158687564480566) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 1103496267982045206) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 1071965575314260038) (lf 3227975) (lf 3227975))) (node (node (lf 55528894275589) (lf 1116976278525526040) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410282221763) (lf 9371972922318135263308) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 1130507971483648042) (lf 1957999) (lf 1957999)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 14362402827) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 954863182198259756) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 8486511196778003169364) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662138960) (lf 16443179102) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1302663) (lf 98963563118603) (lf 1302663) (lf 1302663)) (node (lf 1098977826827436180) (lf 126450951569452) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1531272257522401300) (lf 1117012562409291866) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2105595) (lf 7010429357724455305228) (lf 2105595) (lf 2105595))) (node (node (lf 1253401) (lf 1035951068658057312) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 9150566944242804670516) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 134702523580428) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 828755800930730020) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 9371783742546483036184) (lf 2080595991) (lf 2080595991)) (node (lf 13893165251) (lf 1008923976758198330) (lf 13893165251) (lf 13893165251)) (node (lf 65428391780423) (lf 1103472079396962336) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424597) (lf 7969930299621600002122) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 100059182366731) (lf 2483200005) (lf 2483200005)) (node (lf 1515657) (lf 102261695397932) (lf 1515657) (lf 1515657)) (node (lf 6376005711) (lf 1144030862041235540) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 1103509465208782916) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 1116992772206690358) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 8412535051706494795828) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1035953266137808996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153061709118619886) (lf 7969903243938975268876) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 119307280507029) (lf 126452897808486) (lf 119307280507029) (lf 119307280507029)) (node (lf 2105505) (lf 9371981916323250487348) (lf 2105505) (lf 2105505)) (node (lf 53332287299617) (lf 1103486372243030036) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211559) (lf 101166210596902) (lf 3211559) (lf 3211559))) (node (node (lf 1297054836638023696) (lf 1008923974476496920) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15638143175) (lf 1026922976736215098) (lf 15638143175) (lf 15638143175)) (node (lf 9076870067985174806694) (lf 134700912590880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375457))) (node (node (node (lf 581639) (lf 7113900039) (lf 581639) (lf 581639)) (node (lf 3020251173) (lf 1008922871206674476) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192781) (lf 1144037465016746080) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147495) (lf 1130534362313244752) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147925139) (lf 1144016568994218042) (lf 12147925139) (lf 12147925139)) (node (lf 12416622745) (lf 7822338320538517733428) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764505) (lf 1103464381204840456) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260675) (lf 828755799991205910) (lf 3260675) (lf 3260675))) (node (node (lf 50031738707987) (lf 981868287690637336) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 954863183674900534) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 1130494776001740822) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 891817192172601406) (lf 3244351) (lf 3244351))) (node (node (lf 11208532131) (lf 9150593950447406153752) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874094915720) (lf 9371900864724097204300) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1908965) (lf 134702523793446) (lf 1908965) (lf 1908965)) (lf 3391851))) (node (node (node (lf 614411) (lf 117659824193543) (lf 614411) (lf 614411)) (node (lf 12550840499) (lf 1035947767908483116) (lf 12550840499) (lf 12550840499)) (node (lf 14430150867) (lf 1008926170412744794) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 855785093397463048) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 123159664713824) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1126004372998078618) (lf 954862084565925940) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909840411) (lf 1130517864806744072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 828752502127362080) (lf 3244301) (lf 3244301))) (node (node (lf 10403094669) (lf 810731502924365848) (lf 10403094669) (lf 10403094669)) (node (lf 14295867589) (lf 8412724203990356328502) (lf 14295867589) (lf 14295867589)) (node (lf 1603336999258325028) (lf 1103509462121775126) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162443) (lf 114361558089808) (lf 3162443) (lf 3162443))) (node (node (lf 125906229436579) (lf 9372062965723380514840) (lf 125906229436579) (lf 125906229436579)) (node (lf 119860593524939) (lf 1117004865827848268) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129856929839) (lf 1130517867088445482) (lf 62129856929839) (lf 62129856929839)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p35465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x366e6c690351ad1362e81a8d8a8f3b20443ce4bb7976e192431e86991b363f6487f903521f206cc86082c7043a2a9c30990ef153d43fe5db8d9b21fb0cbc6c54fd98d322aaa6cdd0fd1b1a3f6431a86490c8a18f434c86a115560c3c51482d3154e0b0c111822d043a366c2c58a9f0b862a5a87ecfd90c9218f434c903521fa08a416590ff15560c3c51450ffa1fa090471b86450c6a08cc35082410b160bac5538a970b922aa287ed0351fb2192431e8699058a2aac514830f1c153f6634e8a3e9bb316dc2dd8bcd88b2185a5dbc6490c7a1a6434e83071fb22edc6ec903521f206cc86082c7043a2f345e2861321dd37665db83071b160cd46c1869d05d208fc87090fd13312ede1838bb6979f088c1614bb7979e1a7434d8bad1fb21a7c1a081d3176e14947104bcf8c6a1914350869d046609042c58bbf05d60b745e78ad71bb22f3287ecd53024e338a87dce2f088e38e287cc6990d3a43de0d9832ca1eb00dc0374dd983e617246ec50f38b8a3f0281ac1b1206943c601880331a4205fc6a050ef8c02415a876c127024634d40bd8d10a1d7109c04550e98d32439e22986169027205440990128e2b1c5440786f0a1cb361c2f28d929fab3f5467150e388a60292844c05b1c0642240d38104a197112422290caa1c31a6434e81b505660cb2863c0bd209d430634c869d218d41e68608d53032e355a305d07900ba1c343a1809d0c16085a86fc12700d5437634d8dfd17ea37ea86dc69b07fe430c20280310109436604e907d2061435e3ff8740a1ab358469c8cef21a7048c07f50d18e6a433e3ff86f2a19b049c0df50cb9bd22fd46f350c980b6027483f8104a18f0b4c19650c581460cb2861c69b17ea0ffc692841b1c8943060cc819f1b052e3e34c8b93171e18045c450bf8d3a1a64324863d035e0cc4163832ca17b37a42d08e42a177203c37e50b98d3636146c985a117ea364285bcfb10f9542d617a8baca167203c3a4507da0fa1d02858c05d212d42be0cb809d010a1c1c40686faa15b013c04550ab808a011c0c85041954a1cf62fd8aa08dcf113c82046e38efa027437387108daf1cf43a286d70dc61bbc3bd90748dbb1b74854c70b0139429e04e87070e161b5c36e86ef0eee41d683a806ea14b02741cb870b21471ffc3bb50a18e8a1eec3bd509f80ba017c6f3509d8422426e0eb825ca13337041988e20a12f077410850418d36410284ac3490739424e2d08396a12300a412e508f8bca0d2427f83f0a11b2fd4724508b8e3603fa844c0b30172413c6c3508780d6001407f5085889e0292841d07f013941ee83d809ca1031ffc38d507f8e3641f63ff870aa0f71c3483ccfe501fd41de0cf81a31af941d60048396a0e701ec03e8d86a0e3203438c505380b6414a837c05b006a02b4093906d80d641ae04e902da05a1bba395c7e90e5541a62c9839ca08b411439e5067833e03fa832c80d0e79418e4078726a0c320343b9505f887a017c0d1905d813a1c2c36e87770729416e3939059901e1c2282bc32f1c5141560528439037e027481687308feb192431e806300ca0b1c3fa50538172414604e870b0dba1c6c080504f83664072826c0bb0229412e38e87e90e85412607f806b208f1c64822c80d0ddd410e4078714a083106c1ff503f82f634b281ec6e30e8940ee0e98554a073205c3efc8110fbd40de3a2809d0dc61c3a81ac69d0d3640ba819c69d04b140c60ee820ea05f030c0bb502d901a1c1a815c69b08921114814ce4b17ea395a3fac69d0d32027c19646e98dd21fd2813c65d0d723ece7d98680a04b14942a050238d46191c31a83830951408622e842ca03f080c5f9501d8d3a1a6c0bb4fb58cba3ed280dc65d2033131434250178cae0dfc28f84a88bab194c27785d50d1d405624e86eb8f461a14375880a8ddb1bb440950138cba1aea808c8030eb320443ac500f8cb2403a376c6ed10021a12807c27d0539403633786530da20b5c349500b8cba1a12804c1e5005d401e3cf849ca00b199435d42e781ce0b9a3adc8150eb50b9e329827f05ce0a72801c65708fe137c29080e9095540061d583609fff19b427286d10ca60bac34947fd8ffa18c23cfc8070f3d1c8e37587229ffb1e6c3d5c8150f553fee3d5881510013fe634e82ff06020a2c12b4ff7805200ac2ba4ff583d6095a7f9c6450c6e3f1a7f8c51f0be60e242164fef88ea11f41b680190ed2203436a4fed8d6e187c40988150fdd3fae2a08805100e1f0a7f4c6c90d21078e0f181e106052fee1818bf983c2095a260c35709812fd622a835708052fce32c82dd05352fc65f88bf30b8617245fd4bf3980217145fc4bf197ea2fcc2e38bf086071a74181400180120014000843d072a04047f3c7791fcb1fa438e4fe384fe0a6a7f0c0a1005d07960f181e50ca11a5e36886969fbf19ac34a47b5901a1ed27eec51b086d3f6e27986969fb31a6434e8bd09faf118c3b9880d0f25130622a83fa8977130432084ba9fab33f427f8d069fa70ec425d4fd186a210547e7c44f07f53f3610381ff005d3f2e3308fc9899a1a127e3c5230d613f160f382549f870f9c2f64fc18d0615f47dfc8030f9b20443e64fbd8a361ac27ddc64f0c8206c40d982c49f730f9c2834fb788da02927dac6830d723ece4008fb1902a204a7d7cc5b098e303a7d6c6610d093eae2418485005d) (ReplayFast.packedGroup 6 0x1c6602c87189b430bdc18b46f38e6a1ffc37981271a6f02b4480c05900e51dce23785588e3300d4035431b9c0e444c6ed410382060c6c69b8dec863706ac81a80a30d32440c6d087191b920c6a38cc6a30d3618f434f864700fa01e403f8da71a3a37f45fa86e7098615546ff853d12010c6e8818773063606ac0d9819500b21c646fb8da7015a049c843809d0e16420c3ff80052115421e88180a30d3209c430b8e06a1070c6c0d591031b4e049c056902c8e330c6c0d58719024e08a46d547198e321dcc18d81b3032a0164843800521e203fc13490828e33029c38c50878366065405180590d32421c38c902d013a09a413586171c71432e29e8b9ea05b0164816471982b22edc0d580a30d3202b40578dbb1a321b9c38c8db6a10f05645db819500b2029c886824b20d93686881831b035606cc0ca80591c66370470180ad00fa09a46d0809d0e0e203439891249b43028c34d869920ea394c5fa8e490896185c73347738636040c0d581b3032a028c04f80590d360a8c6d08ded1c66370488180ad024e380c710807d04d208946ea803520de01ac377880d0ee641d47298bf50806392401683430442164c1cc507581461a6422184471c92399c30dc5b10c3541a62f28e529b43040c6d08d379a6e373e8198ddc9a6f040c69b8dcf063606ac6d281270366378c88a819500b201f4134906c9a6f00c40198d1b02fe34da824c059006e01b26e7c69b2195368605186991b42372622686172055368618d81ab036601646e78773101a1bbc6d080351b9241246d74dc99b4200d46e78773101a1bbc881831b035601646e48da7209302b486f4dcd84e2381a6e4cdcf0eee1ffc38581ab032a01f411490688e33179438c4da19b9e1ddc3ff870b035606cc0ca805920ea08946e48dcd1b4201f41349048a0eb373c3bb87ff0e16440c0d581b3032a37d4111807d1b9a41a602c82691b564126056809c9b9f0a8c051809f00b21a6c82490691b9e077c11282211c2a164c5fa84031c220d0c1cb4dcf8146016434d8dd117ea100c83a8dce9b93440c6fa82251b9141a602c81b305464124834910301461a6c8438dfd21ba448e83a8402a0d3028c04f869b1c5e2fd420190691c59421e03e9049063606ac0ca80a300b21a6c134906f1b6e2fd42018db520eb0d0c1ca5049a2060c6c0ac8bb7035606cc0ca807f209217946fb8da704e237d4112906f1b9141261518059209241d42c99095210e16c46e782251c21421e6ed82251c5141d6051809f0d32088430d81df1bb5412603f9103063606ac0d9819501461a6483a861b00fe440c02c8593212a16c47168db5209237ea83ace391b8a381c824c26920dd0c6e0818159176e06ac0d99035032a01646af8d571ad235f488180ad223a358403e8269013a1c1c385880d0ffe1bbc3bb831b054641d46ba85e52092360283ac0a3013e016434d8bf5080635c4834c02d068641a4110431ba06a35f488e81b31ad2040c6af91031ac209a40d58d57015a065402c807d013a1c343f487610e161ffc3bb8707101a1bbc8248d810d6a0c6a824c0a300b21a6430d85b10b2641d46b846fd8a7a119a081c1ab036640d40ca80590dfa040c6ab8d691afa02b4136911d2246027438587ff0e821a74818820f213635823a2c059210e1eec3a2820f0026001c82441038dfa06ac0ca80590d3a040c136912f2256370409390870f761d14818820f2136380a843c0590dee1c7c843512f820609b437e81ab032a016405680a71a3205fc8198d351b4e048c05a9031209603fa895c10304da1bf40ca80a300b21a6489587e90e1a1d0c1078215001e164c04e861b225b1134815512b82061bf481a81b30c9218f410582cb02b22edc0d5912b225a44ba83ed07d042944be34c869d16b240cc517824d1b4d44b60d580a30d321ad438cc6171b89040e37e81b30356065402c90f11b5e02b4093806b0dde203438c8102a2571c740ca8059024e040a894c7e90ec144960ca90cc8dfb1bf481a8d7d223a06cc6b4826d0356355c0568159176e065405180590d361a64891809d0e0e203437d91251a2a00c4042840507fe40cc6ba8d610bca449e30b8d80a24b40d46be911d036635a413681ab1aae02b40ca805922460274383880d0dde05fc6988033025a01aa891c07d2066358288ec69b088a11246ba8bf51ae11bf60d581b300b20a948788daf015a049c03586ef0de2203440787070e321bf488e912184ce447e8198df6a23b06cc0d58daf024e065402c911d1a8202d4080511d836606ac6d780ad1c660654051805902fe348403c809d088a10fc22490db1c5d416600c809d20b21b623bec77d1b39444e0f091128efb0bdc703472d834201ec396476d8ffe1db23b1c7650ef91cb618b81610ec61eec396511b901e4466384809ca22f0bdc82dc09d20b6058288ac0ad014e36940bd8d1aa2271a7412d5111a1a206fa887c6450c7a1a646ec510d80b2029c041806d2217433c37f5109817203fa883c2f704a1441603e8250a2071a747e25101a06a192431e814f218e0b1287fc059015a06640df80ff21df420439a50ed8d46407405e8193010240d48768d31025a355a3a7c7990eca1c12381c74f0f761c0a370c74f00321eec370502da05a01b2860c3a90985405623a84cb20293f6632e86828f5b20443d64805900e2012387c70f0139)) (q (ReplayFast.packedGroup 6 0x191c0dc81af227237dc71c8d23098638bc2f284ff18991df66989141227e040c379910320e6065402c8e2b211e02741c9869b0c7a1a6432384c3036e1df482b508f9a62094408186f3220641cc0ca8709101e1c9c0b180b9226a35a2715cd31228244fc08186f3220641cc0ca805902be356c6b6809c9b9b37dc1358e389adb1bcc8818103032a028c02c869b036e415c1358da71ac2380c27f8e3d1bfa1c7420187e906861de41ca4d5b8e0e20343988d31020606540db832f1b56433469880a30d3635f427f8d75080643d41a88d6c9a6309448a0913f02061bcc8819073032a01640da8e331bee38e4135809d0e12203c3c08d23211e38ba691c1030de6440c8399141032a0164128913f1c7237dc135809d01461a6c20190f506a238aa3becc4d0c12314a128d141227e040c379910320e6065402c8db1013a1c24385870d101e1ffc3f487270e921ddc3dc8d8f1a4606b43be8161228a004c05b80b904a234c411181831ab6098468a477d8de6440c08180a300b21a6c3be82f71b9a448c6fe51458c8e18f41c984c30d321a7470391271c05363e89f810301461a6c86d840321ea0d446c74d239a46040c379910320e645040ca8059227e36c404e870d0fd21ee48a28e071bfe369c8a58e030d6a14f4298514b9a46040c379910320e645040ca8059227e36c404e8707101a1e4c051869b1bfe369c70184ff0a7a37f4231840507fd4526091806ca28f048c0804e3d80b2049c0804d238de6440c89f869b0d321a7469190db228e38f47035147a27e348c86d914585ee040c379910320e645040ca8059227e36c404e8709101e1c9c383880d0dde01bc0028160a22b02e40b050db8de6440c08190af976e43946ce4e418bca0fc271ecdfd21b6380a6e6c195222a380a6d8c2691b99348e8a0913f02061bcc8819073032a028c02c869b07fe105437384051a46381c6fc827121ea0272691d141227e040c379910320e6065402c8269013a38f487a8e411b1e348c35a82f70062450c85781ad1b61450e1c9863d0d321a7432384c3174943d6383880d0dde016487a4e3d82061bcc88190732282065402c8269013a1c1c40686ef21ea38f28a0d13f08961124733513f814644f634c8616a277100c6fe51399c6606bc6e05137865e388289ac32f1ac944ce8678796a2631794897c2530026058230dc6990c3544ae13482f7002a005c0b383eb04a5449e35a8ba4a24b0164853511d97ea394a87fc12721fd42e60939108a1271c1c04e508b8dce38ba843d1031c051bce05186990c2e1bca82fc2f7174d346e5fa8e2c8de71bcc0da8d1b205740ac13782711bc540ae6f8826d1c71346e84586f3035a06d4081819500b21a7468d8d9d1b8a38e4733902b00f60274383880d0dde417c703825d03c2376e8438ddaa0bf040c6ce807b032a0164815809d0e12203c39380a30d360bdc0b08165002a001427f8e5717ea0ffc7258405215e34b4373905f1cbd346e84586f3036a040c34d8d1b1bda38cc6cb90b91c060bdc8498447089642368468e52a12742e470181dd0206365c03d81950146016434d809d0e121c2c40787ff0e921ddc12985e51ca62fd42018e490686424a85cc1031b2e01ec0ca80a300b21a6c34e825d005a07842018dd51ca600d4223909c9a3711348458103032a028c02c869b1a362edc81990731b0e439404e85e517ea100c38590b91b220d0c3ff8777072d427604e8de58e0e2034377806e9a37113484586f3035a06d40ca805900f60274385870d0ffe1fa43bb87b91a36379484e8daf1b6e445635a84ff0a694276226908b032a016403d809d0e161ffc3bb8d1b1bca1c343f487b90de606d434e909d223e1ad488a84ff04b237f288ac1950a6214ec29e90331bf6444e70083b91bfd4276226908b032a016403d809d0e161ffc3bb8d1b1bca1bcc0da869b0c8a18f434c869d072616fc84e8de31bd2436e35a84ff217f0bcc5d9509d889a065402c807b013a1c2c3ff87410d3a168484e90978d361a646fb8dfd0d6a13fc64b4de58146016434d869d07ca100c016834304ba377484990dc9a371134845819500b201ec04e870d0fd21d8438587ff0e821c1c40686fb0de606d4051869b217e0ffc201840522260d4422e86e71a36425c86d4d1b80f6379468d80370109425e02c85a1212d444e051869b0de606d40d6844d032a016403d809d0e1a1fa43b090bf08060d0c5fa870b0ffe1ddc8898da5212636d2889c6f30d36028c0da844d032a016403d809d0e1a1fa43b090bf07fe1014383880d0f26444c718853d08c542fe0ca869b0d3a444c85f8e2ea2271ad417b83189abf1a6c34e8d5f1b5d437e2f28baca1171bcc0d681b502061a6c34e80ad014e02bc6c18daf1b82371468c8dbb20661b9c6d38d5f9b6e0bdc2f284ff17591bce379869d1abe09646b05037a06e08426afc6f301461a6489386f31abe099c6be911d0206354c34d869d211635d485fc4ff216b179485a508ba116040c6a9807b032a028c02c869b17ea100c6b8834306a216846b68037072e1dd43bb880f0ffe1b643858019013a02dc05680a71a62355c0c18d14a1171a740eb81dd04ba3582379c6f3061603e408181c9036d421e01a806e8de7421c37981c91b5d421e07c86f3217e420e1978daa9b93002403747fb90221fec31846f38de6049c0568195037d) (ReplayFast.packedGroup 6 0xaec6e090b92139056e08186990d3a0cb41518e5b015e01ec02c910304ba37b40eb81e11baa00d403786ef101a1b5400c815b1bc935a60ae84591c920d2421d80af00f6016434c81a104a2380c134809d0e161ffc3bb8d5b872e34562c9861284a3016434e910304ba37b40f0826d04a237520afc09d0e0e20343c9846482bb1a6487386990c2e05740af84ff0d4618f434f869d0c8e116422b8e431c5e345426191430a4a2e7c19a855482bf43a4081869b02be2e9622b877da0ea100a0afc15f04d22e9427f81a302ba01ec02c909d1c9a02e4057843f20b5057e27f81a300f61a6c0af877d08ae009c2014ba58d32439c031815d02061df413486f30d32185c03d84ff1c9a02bc0d18059087e027438587ff0eee1c24407872708b2390c0b0801507291df627f81a300f6057c5d2877d21b9057e726843f0dc105760af8d5b02ba35f408186990d3a35a4719832d054643fc84c5075804e02920aec15d0d36115c201802720a7040c052415d82ba13fc6ad815f02061a6434e909d1c5e0cb415190ff1cc336dc1988e1482bb13fc34d869d05ee057401280270142097489d4d5b9ab635a47198e2ba1c238826f2ce5b00f610ec8198e0304ce43626b4c69d05ee09647014d5b80c6057427f8d151a2f115c89e4d159c5e438470a415d8d3a0bdc0ae82591a452e9634e825d005a1a6c22b840282bb0bdc0ae810321c61df622484ff00f6040c37986e180b21a746fe8e4d220602bc37046f388ae0292370c25d1bd20784136861b9ba2094604e80351bc9040e34c80a30206094405380af0c36345c6ca86e70c2e436a30dc251015e029c051869b0d3a1b840d7861b21862e9489e86f30efa38cc7298e6705ee437a3bec6f3174a094405380af0146186c86186e1035e1a6c34c869d1ab62eb45d98d150d6a1df268acba50d3a1a6c6ad8b9d0dc206b40518251015e186c89e8e5f1a2a392a6adc6f301460944057861b227a2e9405390c30dc206bc0d6869b0c7a191c17b8e391c5e17946ad84bd1899356e37081af04a202bc30d86f305ee38c41dc8e2c8de7028c379913d174a1b840d791030d361a646fb8e031c0e1ad462986f304a202bc30d91030dc206b46ff8dfb1a2b18f432383b909792e9612880a7015e028c30d90c30dc206bc0d686f3220618f434c869d0c8e34c469182f7227a363c68a8e530d6a356c25e8ba49ab7186c0518251014e02bc8618d151c9a0ee47214d158c361b8405186f304a2029c057913d1b1e440c69181af1a620bdc0d68d150d3a13fc2f28e491ab6398409581cd1331356e12880af0772396a30dc6e1035e06b412880af014e1bcc881869b0c7a1a743238393098644fc30d8d5b1ad20bdc5ce4d698c8e18f41c984c30d3638e47188d210dce1df46264d5b8c8e18f41c984c30d361a646fb8e031c0e1ad4629461ba27e191c370863d035a0e4c26181af04a202bc05386f32206346468e82f71ad2186c6ad4d699abe35a4695cd2b0dce396a6b4c6990d3a449a6afcd2d0dce397a6adce571ca61ad48a1461b8de6440c12880a7015e1b8468c81af1a3a0bdc0d68d15017244fc047810320e60d2427f8e670bca186c1118dd49a3b38cc7188d2109fe422a68ad09d1a2a1b9c6bc4d199c0634746ff84ff0dce37f2370c251015a420c12880ad014e34640578dbb0dce1bcc8818da7227e37146af8dc08c37016401a81db0dc2094a128c6f30206028c34d82511ab636445fa861b21b5356e12881030de6440c839819501460164829908f035a06bc83a8e2b013a1c24407872702c6356c0b1816501720bdc6b4508f8de6440c847913f0146094483a905704d60cbc6fa508fa27e1bcc1288e2b20a6040c8819073032a016404e908f065e06d482b911321ea36ac34d8bf502061bcc8819073032a016404e8709101e1e04383880d0dde414c6b28127222a390470a511580b20024036511384a2384287ac6f3220637d2847c709101e1e043939073032a1a6c0b28163002a423c17b8e2d1c722fd47208e2ea11f1c343f487b91bee37ec6d38e031c0e1ad4298853d0a76444a388c7110139414e12881030de6440c83981950146016434d9053035a06bc69890751a4638ac17b809d0e12203c393908f17ea445484ecd7d09fe35d26c7ce6709fe363a847c2291c2141d683a826904d638b430d8e38a0eb440c6fb8dfb0c3636c26e6cdb11b99414e12881030de6440c839819500b2348c7159075036e423c82b826b013a1c1c406873120a635f48668dc0a0a71bcc88182511a46040c83a81b7211e415c1358e2b20e6065434d84ff213a2fd46db90531ae9427612881030de6440c83981951b6a35c4829c12720a5423e3798103036e0cbc12880a30c36384283ac6f304a238ac8818d23020641cc0ca8059036a34c417b8269013a1c24407872702c2001408186f3220641cc0ca902980b24272715c0a30d3644f48968e4920ea447218cc6b50631363e34d90289a631a6c7168e3317ea13fc7174d23a1ba13fc701425182061bcc8819073032a016489f914104a236746c38d8f04d602723bec5e51c5d094634d82510efa1a746918bad0d322ecc698913f020606dc82b8d6d8bf62eba691c2511a62450489f81030de6440c839819500b206dc82b8d23013a09ac6b68d5b81723582691cd5b04a334c4128913f07261bcc881869b0c7a))) (q (q (ReplayFast.packedGroup 6 0x417a83ac393072a0e6c1a183491b4a42f472b4e5d887a01ec02c8e5d1c66378c0d190751a3240ac2d0809d0e161ffc3bb839aa0eb10f403d80590d32115c717907520f334546ad50758eee1ffc38591210139397621e807b00b2068472e902b013a1c2c3ff87770e12203c39381a1087a056c03d8059072a399600a81629cbb068421e807b00b2397404e826904da373a72ec457087a1a64384870b101e1ffc39387770dc234540ae46e18342056c03d80150692059c17b86e09bb7056434c869d032e41e46d78dc985760cb26d2c69b080535a68198dfe97ab1c9c3a48bd480e701cc698d0d103890c760d0807b063934ae02c8dc897ab0bdc13481a100f644c218dc70b0ffe1d04383880d0dde381c8818df1061640ac08180590d3a0c6c0ec871904ba083c08f802500520a8c15281151b011d1615287448dc343a4370431d81720c6615290c882b7056c18c831d17aa347489b8e329a3b34ac03d81a105ee3472695c0a7015e34aa68ec69b17ea399c724844b04d6016404e8707101a1c2c3ff87771a3a1c2440787490f26040c3be8e5b1a6205742ca822d1cc934c6135869b0686005c2008253080a37942fd84649a3b399c724844b00b237b42d0839a97ab0c6446ad0331c050c760ad83191cce040c322863d0d3a394c18e80ad015e370472d83351c6640cc70185e505ee235405284511c922f542da8e650b2a2f125eac2411c411b766f68e670c8a18f434e8e490b7e16845e2431d8632394c18e8e33063244da18ec15b0632399c223807b00b20684138809d0e12203c3938749063a440c70185e505ee44ba18ec15b0632399c223807b03420164138809d0e12203c3a48ded2066380c2f282f703ba094a18cc15b02060c6436e8bd5063a34740ad912d00f6068c36e831917aa0c7468c826b00b2027438587ff0eee1c1c406879302061df417a8d6902061df434d8bf50d461a6434f869d21122f446988d5f80b21a6c6d285f91abd369602c839a9ad338c41978e189abf119420283950686100218ec1a300f60bdc34d8bf5063a029c0578d5f0d6a35a4057810300ca0294227869b17ea39142ca822d1cb935a6322863d0d321a745e58761845a16d218ec2690d362fd418e86b520e90c76081877d225a016404e870d0fd21d8438587ff0eee1c1c40687930dde019434d8bf51c96397c6b4831d054644942c9822103be376a5eac31902062f546d28d1d815a029c0578d1d21071df419a8dba9b4b056c896807b03461b745ea8d1904d6016404e870b0ffe1d043bb8707101a1e4c31e869b06322fd432285bf02061a8c34c869f0d3a1df4841908905ea2f2c5e885f91b4a34c671683351b6a15546984da58b421bf46f183351b49422634d8bf51ad238b41978e10a107420c722477d8d361df2841c26b0206016434c869d1bd638c40ee85a1065a0a8c10b4bd582b618f434d831917ea19142df86dd034601ec34c869d05ee420c35a8bcb17a217e45ea5083a106029c0578d5ea10737c4134863d0d362fd432285bf225a016404e87070e1620343ff87930eee1a6c5fa8e4b225a040c8418d691cbe1df6227877c9ad301646b450838d321a745e58e398b3239ac1208e289ad31a6c292839508c60d0c20284008dbb040c34c869d1ad21b748818df7065a0a8c15d83351ac2369c05c90fe8dbb40cc36e4d19a0ae38e236ecd6902b644b40d1807b00b2381c6ee8df704de346436e871b02061a6434e832d054642246b090e11be935a618c815b1ad241de8818e070d6a0bcc6f2c69b17ea41d268cc0a7015e40cc68c4d6982b61a7468b82590d6a056c31e869b06322fd432285bf0d321a746918ddd0b420bcc5e54d178d3a0964703431982b613fc72b912d034601ec08180590d321a748198dfd04d6345c6b48e2f065a0a8c730809d0e161c343ff87e90e361d043b08de5063139860568e609ad337f434c869d05ee1ad446f80a49a2f056c27f8e57206637f41358d17225a068c03d805908a235a404e80ad1b6e0cd471782f70d6a41d482d4dd5867638526b4c15b09fe395c8198dfd04d6068c08180590d321a7438587ff0e361d046b48e2f065a0a8c6ea8de51bd135a638687e90ec235a283ac6990d3a2f44322863d17aa08b42fc85b51795416e72b86450c7a1a6434e85bf217a2f2a68bc4ff1c9a02bc0ad8e57225a068c03d810300b2345c30d8dfd04d60274385870d0ffe1fa43a08761063238ae03280a49bcb0aec19a909d217236da6e8ce4d0d461a6434f869d0aaa36dc698c53d17750c6613581030d321a746f483191c5e0cb41518dd48c37016434e910304ba37a40f0826f0c35345e27f8e4d015e056c72b912d034601ec08180590d321a7422d83931a2e37f4135809d0e161c343ff87e90e821d846e88d31065a0a8c6ea8de9056238526eac0592061374627f8d699cae0c6617b81a304d60c6268bc0a102b613fc72b912d034601ec08180590d321a74881825d1bd200a40eb81e104de374404e80350e0e1c2c40687ff0dde1d04035820f023e0a8c08a832d213a0a94717415b9a2e43a434c815b0c2d356e21d80592129057602c839682b705747298e5b08b239241a48d691c66056c7018d5b1c5641da6adc69d02061a64196815d1ca60d2421d80591ab60a8c729843b015e01ec02c87770ef21ffc3f4870b0e3a02741338ded066a) (ReplayFast.packedGroup 6 0x34ac30d87088dc301ec34d869901723134629860921910c6e1c9807b0d3618f43238453098637fc6bc8e5d0172313412790c882cb0944370815d04a2440c03d805902ca0c6c6e6809d1c661c24407878102ba347418dc4531cb505960ae82512206056c03d810300b205946e6809d0e12203c3c0831b1bee38c468c877d1a5638ba18dc07b00b20274384880f0e4e056c845815b0d361a6434e8d250635059603d84531c6205946ff4d6d8d361a747248e031cce2fd417b90df1ca53476128910302b601ec7338e031a3a34ac729415d82ba0944370c06520a50576128910302061a6434e815d06160cd4196832f1bb60a8c15d86e11ada36ac82b4db59ae242e46da4dab80f601646fa826b013a1c2c3ff871b1aca44240938daa9adb116470846e182ba094408186990d3a0cb415d830b066a376c8818d6d20ae1b8489b4d2b86923902370c39302b601ec02c863d0c8e1b84261826b013a1c2c3ff87770d361a646954d6d82ba0cbc710864702ba094408186990d3a0cb415d863d0726130c19a830b1bb6440c0ad807b00b21a6c3708d6d013a39741278c4c9cbb1a6c34e8b9c9adb115c0ae825102061a6434e832d05760c2c19a8ddb00b21c2c3ff871b1ada36dc6ba8127017204026b6c70b0ffe1ddc34c90788dc3191c31e83930986117434f86a30aaa1a6c6d3853d188d05761cb86e104a2440c0ae815b0d361a746b68df71c5a34645fa8df9a16a38ba6b6c251220605746e6807b00b202740ad869b0d321a7484c8df91c060bdc5d68d6d176537e634d86990d3a3492370c2510dc206846fc46e184a2440c0ae8dcd0dc238cc128910302ba373403d8059013a1c2440787270e0e203437786e102b6421c17b8167000a01ba370c15d04a21b846fcc2291c1534ae626839b0c0a314a370c07b00b20274384880f0e4e11741c9845b02b6422c83b825082bb0944881815b00f6016422c839702ba38b46fd816585ee09a404e8709101e1c9c0b243978342068c719415d80f601640ae809d072e1b841348e0a8dc3094488183971be9057622b86991a2a05721cbc22904a1057638587ff0eee1c2440787271ab605743708e2e84a3040c12883970fea34ac82b912d088e396c3be8e528feb10f46fc4397872e0944081832f0fea02921cbc251066a39741cb8251065e422470884511c310e5e12883351cba09441cb9057065e3784846845d02061a6434e832d05460cd4351869f0aaa41f489b508d865e0cd46d5507d80f60164137815b0d361a6429e8c8518fe181483e5089872e094482b832f1bc2040c34c82510d3a0cb4151807b00b209bc2d0907da0fa02721cbc251066a397422c832f072e384272ec1a3032e37021cbc251065e0e5c6f04d1b84ce40c21cbc25100f60e5c133832f206637d21cbc1030d321a7419682a300b2027438587ff0eee1d043a4815d002e085a128c15b02061a6c1cb8251087244f487d8e5d1a3509461cb8e33072e056c08181a304a244f472e8e2d20bf019c0524e5d9a32378c700c69b0c8a18f41c985a10b7e244c052425184a20e5c7188de300f60164227845108a638bc716902b1a320d242d090a4872f056c1cb869b1a5644b4733844b088e447471d4d2b887244f21cbc15b02061a6c34c8397227a34ac6f68df10d6a246c0524d2b834201ec02c8397227a40ac04e8d2b00ce414a695c15b0d36191431e86990b7e38ec84c85a11922325c2fd8c92872f09440ad869b0d321a741cb902b1a5641d42288e5b1cbe1ad45d982f71ad134ae0d0807b00b2027438687e90f72056c322863d072616fc6958ded0a6a37c2695c1a100f6016404e870b0ffe1d040ad869b0d321a7469585a11756325c17b830f0d6a380c84d82169a57068403d8059013a1c24407872702b6423a1cbc1a104a201ec02c845708a611647268deb1c8a0d24136809d0e161ffc3bb83970e931a6468a461b901e1e02128c15b00f6016434d8e5d04a237e430d8e331c5a068c5fa8e2f227a40ac68c809d0e0e1c24406880f0dde1e0469587489bf31a6c21f843b2119186e1288e5d02b644f48158e3b00f6068402c809d0d362fd4384880f0f02056c03d86990d3a422430d82f7176637e472090bc9bf3417c46ac33b1c51186e34d8bf50e1a1fa43dc8709101e1e040d0815b00f61a6418d88d50d6a14c429c8df90c360fb422f8ca09bf3437470083ed0766101c6fc50bf80f609b4732c059013a1c1c40686ef00de001c81b42519cba056c03d80590d3610e41288e331c5a068c5fa84591c5e40ac68c809d0e12203c39387811cca1d26720911e84a310e472e815b00f601640d08749205602741289074a17b1ad47294d258d6a42fa128c69b17ea1c24407878102b61a64844909904a21ad464e83a71a4909460d0843902b601ec12850998e12203c39381a102b601ec847c31b21170bdc0b2425184a2394c7208e028a6b1ad429a50898e0e20343778d2aa0eb056c71dc69b0c8a18f434c8e491c9616fc35a8c9d1a4b325c2fc8ca08e93068421c807b0d3a115c22c8e431bce09b404e8709101e1c9c3a487811a4a0fb489582591bf534962028407081238ec8568d249cbb01ec02c843d1cba44f481590891c66068c83a50899cba44f4815843d00f601640d09075813a1c2c3ff877720e9417e22e869f0d4615540ad869b0d3a399c6e2831b0a7a)) (q (ReplayFast.packedGroup 6 0x11741d3845a8e37056c12886e702ba40ac05784390206016434d869d063240d40bb8029016602f412e860b07ca2fd486e8de71ae2350c03e82a5024641ea305c43902b62edc02c877700fa027438587ff0e361fd42f28de91aea182c6a247f580b236046a7860b1be11dde21c805900d22ea46ee8d6100fe0a9404e907f21a90c660ad8bb70d361a746c88d9d17ea096487242518c7a057412890350632028434d869d020605dc014864507261d845d847078bca3582305c2a521a50c6681a86490c7a0b2c1c9869d0d36040c0bb802904ba02f405980af08ba10e40ad86e708b60c6430546e3a07e3712305c15b0dce0e4c31e86450b7e36c402c86991cce380c6f68d7d1a9201f42d081dd054a048c3058b8c863336c4057815b176e0164371871d00fa0274383870b101a1ffc3c987771abe360418c8df08e3b381c2d08ddc8dc70e4c31e86450b7e36c40578059062201f485343118d32381c6ee8d610d6a0a945c6425182b62edc6ce82512206361c8728d970d6a0bc46f2425182b636746c285a1072618f432285bf04e202bc21c80590d321b9c6cb86b51292429a0aec15b02061a6c34e90e91a2e05746c68177004602940ad8d9b1b1a1a6c34e810302ee02f46a0812321e2016421c845708b238bc71683491a49057634c86170fea43a468b815b02061a6c31e86990d3a191c21c845708b21b9c371815d1b2a393481a817700fe35e426180b318a62e7418882508dc7056c3738459087243a468b8059192e01f4134809d0e0e20343778dce82bb056c373845908ae10e43fa90e91a2e040c34d863d0d321a74323815d1752364c03e8269206a05dc6ba84c30166314c5ce8251861e43220aec2512206056c3738439014243a468b810300b21a6c34e86e3206a05dc01480b3017a2ec42c98d5b02ba1de413487e91ac234e438e91469763192431e822104520b12371c2512206056c373843921d2345c6c382690dc509460ad86e708ae10e48748d1702061a6c34e82511bd22ea46c9826d00fa2ec2128c15b0dce10e4081869b0d3a09440bb802904ba35a41348dbb84da37726b4d0e91a2e1b8a128c15b0dce10e48748d170d32361413682508feb43a468b815b02061a6c34e87f51b1a05dc01180a502b6366c6c6869b0d3a040c0bb80bd1a82048c8788bb700b210e422b84591c5e35a47164d4782ee34a601180a48feb1a648748d170fea185a68bc15b015a029c0578dbb1a5205ec6ca47f582b61b9c22c845708721fd4134807d21d2040c02c869b0d3a0274383870b101a1ffc377871b1b9e345c6ca903502ee35e405980bd228e351a6e7c15b0206016434d869d1b2240d40bb8d71017a350c01991489a2f056c08180590d361a743718d93206a05dc6ba80b3017a451c6a24bb1a06a05dc6ba80b306311fd687481031a2e2ec48818dff0fea38ac0ad8d87206a358434d869d020605dc05e8d39024600cc5db805908ae11645d48c971ad30fac692c06d072a345683086ee9193056c081869b0d3a36344648df6976344f468b815b08ae11645d88c9717521b9c1368d149a2f02bc6b44d1580fe10e402c809d0e161ffc3bb87492129325e0ad81030d361a746c888c91bf52ec60ad81030d361a746c288c91bb92ea60ad81030d361a746c98dfd119342440bb46e7834a06a46be90351b2d1b8e34c82519a2a057602c807f0dc6356a0adc15b02ba02b4846415b84a2040c0ad815d015e384470c869b0c8a18f437380650efa232468c80a51c5e114469285e5045a38dc2da859519212326081815b02ba02bc7088e190efa094434d869d05ee2eb44648d1d20d12326081815b02ba02bc7088e190dce1a7434d8e2b08a218d4322863d0d3e1a841118229045a162c73585b50d222ea45d585c517611b9e128815b02ba029c0578e111c321a6c34e88c91a4234643738df89767378c68c869b0c8a18f42df8e2d0b423242464c69b0206057434e815b04a20bdc46480af1c22386412480a50d321a7434d8bb3175a191431e8451063616fc5d586051c7237c2128c10302b605740578e111c32191431e8d17223e094403291031c061df40528451063608b470285b50b2a425a128cdcf1c22345c081815b04a2380482f8e3a84a3056c0ae80af1c223864322863d08a216fc83a85a10d361a646488c970bf6094270cce311cbe35a468e8e5a9c2343a40ae80af02b6040c34d869d1c6235a417b88c9014a38441148e189c23116434d86450c7a1a743a48bab0b76090470c4ddb85b20b0a6e6c2f7054a2d3a6dac5d90b7536ae35a85a1192d094634d8699194232643028c9282bb040c128806502ba059621c80a482bb0944081815d0342376c19a839682bb0574128910300ca040c34c869d02ca36ac19a832d05460aec829807b00b21b84384826b013a1c2c3ff871b1b9a11446da4dcd80b236ec85c8d789b5705940ae8251220601940ad8103014a0c6e18d86e10e12349468e8d6c9a4b38c42288e2c9a3b1a6c34c869d05ee1ad45d947098636397c2288e4a8dc337fc2288dfa8637114c22c8e4482cb09440ad81030d321a740b2832d05460aec18d913d0dc10c6e0b2825102061a6434e832d05760a8c0ae910302b60c6c370d0570e120e4c31e864709861b82384c16504a2040c34c869d065a0aec0ae910302b601ec02c8d791ac21df41358d75013a) (q (ReplayFast.packedGroup 6 0x57634e815d036e44fc12c90ae836f093c0db810319fa08fc70a424b9cbe34b4735840917e106de324863d0dba0b2c158824b0726057434e81b704b20bcc17b86e30e350bce7038ddd1ac20a9417946dd8562092c36e83bd0e111c6e34d869d16aa2d3c2f28d8e8e13040c6868fd51a0e3474373d03319dd1b760ae81ad05621a7c1cb869f0d461554081869b0d3234347ea8d0719fe339c35a853d1909182e27a8558856344fc0ae424b8496093e081831a8497057412580a3227a395c72986b520b60bdc8198dfc8497092c0ae80a3227a1a741588259049d092e0ae80a3227a1a7c0d6824b072f08fc1a0424f849e380a128c69904a22e3c30285f917290bc622880a484a31a6c5bb8b8907ce2d6a125c63d0c8a16fc081869b0d3233b46868cfb1faa36ac683415da06605741cb86e71b190576081815d049642bc178831b0c9218f416586990d3a0bdc1288de91aea395c15290bd16b1094617b86490c7a0b2c34d869d0c161b745d682510bca0a946f846dd8dba182a371c6dd1ada347446a46dd89fe42741528dec8c170bdc34d869d169e2d5427f85e51ccd0c6e3718cf685630ac430542f1849642bc324863d02ba0b2c6fb8ddd1ac2381c15282f107260bce34d86991c06348c35a8b7c85e3191431e869d1bf616fc38e82f316a5092e324863d02ba0b2c081824b1b1a338c6c38061063636146a982a50c7a1a7432384c305e22d32125c15d04961b74383c06706351b76324863d0596182c36e86e3847e382a36ec6470c7a130c34e82f71cba427437186dd1bd11b8e323863d09861a7484e84ff1bda1b761528b4c8c17192431e82cb02061a6c34e8ced19c233dc7ea8dcc8497192431e82cb020633bc6fb8dfd1bba358403082a504960c6e22c80a484971a6c31e86470986380c27f8b6682bb0574857824b0633018c05242b185ee1a6434e82b10bca2f4435a86dc856318f432285bf1c96399c27f82430c15092e0ae82b10632092c37183a50e0e0c62125c2b102ba0c648398707072611441258e2f1ca6395c17b86b51ba1092e34f86a30aaa10e4125831b1c6637b47338dc11cb60174058911b17a90c6e34d84ff06361c246d78d190a7a179463f47098d361a7417b8d1d174e14f46e2470788b6117412187071c5e394c72b82f70d6a416a383c7071c66399c17b85e50db91c1e31e86450b7e13fc18d860b1766179468c460b8d361a7417b8d1d175637c42cc8e6a8633040c34d869d19ee33f468682f70bca3f545d6415d80c6029408186450c7a1a6422c815d19c6090c383415d82ba375418c833b1c410c6622c815d056241cc322863d0d32191c18c880f0eea182c37184b907ae1c1e2dd86128dc7050403186490c7a046c11f82c28c17116484f8439020633ec1a48394863313fc22c843921d21e0430583191c6238b41a483ed080a102469086e1808a022a305c72709fe040c8458cf686331c9c27f908a8623040c67380b119fd0ac60818cef047e37d2127ce070c8a18f46fd85bf0e3a425a125c24b04d2099c6f1424b9b7637da0aec69f06821a64120815ba21e184a081c6e102ba040c34c869d065a0a8c19a869b0d3a040c0bb80b3206a056c12590ff034e3702125cd57033a35f20adc15d02b6092c18c81030d321a7419682bb0546440c34d83350dc205dc384860b0166115c371826b20ad092e0ae8103015a02bc841415b82ba056c5db81030d361a6434e831922060cb415182bb0496345c730870702ee02cc19a90e90dc6179482b424b82ba0c6408186990d3a0cb415d82b122061c6c34d869d0622040c0bb80b302ba1a6419682a302b62edc034833521da4404371824f0496255a188c15d0d32056c5db83111b0e093c19a90e90c2e36546c186a30c7a1a7c34e864708b2365c261855521951c6e18c86e10e131a6c34e810302ee02cc0ae90c70d320cb415d82a32206019402c83350c1643b4371843900fa415404e8d35006640b2383c0ad02ba056c19a8d828dc305740ad90fc863305740ad81030c9218f434c869d065a0cbc6c582c684a31c1c6c0415d82b62edc08180590d361a740ae82511b1a366c68c817721e200ac05e8d4102460c6403e826b0bca38bc2018439089e345c71981a720d90c66464825182060944715825102b6040c34d869d0dc20c645fa84031b2200ac0bb431982ba0944081860b06311b860ae82510206182c31e8645072616fc0ad81030d3236746c28d970d6a16844a380a48c171a6c34e8d468623056c857425182b62edc081869b04a20c44881860b0e121b842f2871b1c861144726460b81420574881860b206a1a6c34e810302ee00a45d886450c7a0e4c3b046e39ac243fc6d3460b82b62edc0818d951b3a1df4872431182b60944373815d176e040c34d869d20560c4438486e3206a05dc01480b3017a097437085e50c161c6e5fa877d1c89182e3058d1708a2390a371cd9508a23642188c63d02ba19141c985bf04a2056c08186990c8e0c443be8e5f1b2a37ac72d85a1206a1ad42618c6e8623056c373815d20562edc081869b0c9218f434e8319206a05dc1658029016602f412e860b015a029c18886e30bca36dc0bd8d26862318f432283930b7e380c38e83108633056c5db8d9d20664392128c0a102ba040c34d86450c7a1a74128871b063240d40bb802917621ddc5fa87608eef) (ReplayFast.packedGroup 6 0x74c1a04de58a2e37726f1c7c10a8137760b8850a9b83370447880f311260c2442e4dd58a4a14126e8c07b00fe35846e7c475200e1eba6e6cd7d201625226e0cd7d1292131c32e8dc11b8b200c3424dc1819e01fc03e879d0fbe127431685ef127935f63668d7c9b770d8c2bd4db781e212ba6d8c56f0ada00ba6d7c07f00fa17b26d5c6330d61369e0e580a49b430c1c0b888d29b3b03a42554d9b84060a6a6cbc40f0c3a17b26cac4570c29364e1d884a89b2301ec03f85110a3224546b088f09b1f17dc35f4d8d84fe0bf26bcc07f00f235e26c5cd851279361e16e870c9b0b01fc03e8d689afb35f442e830711a6360e19186c29b0320143f04d7d8ce6241a6bcc45f081d35d66b687ae9ae3145c3584d6d900a1a126b4c55f0bdd359636986b09ac311d428346c78ce61b1a6afc05d0ef6428c81e90a9001e0842399c07f088e1dfa0dfc1bf0e66020a6abd0bb0ee9354e1a48d4f873a352668a806e8fab016c3ea8fe70209351e28e81929a8b34540364d4388a618526a0c4870a11155e27a85518aae1aa42a84d39834a0a9407f4087815600f420680868b4f00ac05f80c10622169c2d6865086b71484358435986b60d643284d35884a349a696c07d04d2445a695d04504210c6e152831b2096083a693c33f0d610cf619e86b09a4b076438c8d23a08a083a676cced0425348613e829a9a3b19cc68dc6cb0d853466018840d1a2f01b4686d10b0109342e37c877108cd1b7603186dc9a0f029c018806c9a0713ec0b34cff866e1ac267ec2f70342058267dc321014933de26d847f202d33ce1a2839499df02ec08e4733a1761cca676d0a10735339e01b806a99c710340424ce181ae0c240414c978a7e0702642c53b038243bc0804bf181be07ec0174bd5893203625e8c34f06212ede8228726976700d40374bb18052045a5d6c59917570d141ce4ba988a20c425d3c42901152e3e0da8b89817604525bbc55d1f812d6e01480c5053a08225a9c3810be63fcc2c44b4f8dde24025a6d0cf12012356093806a9193065c096803300d52056823806c90230d541a98650901f0134406c42b0115201e0d1877e8fff1b2c33986be86730ce435847fd8f7215023fcc2c9022d1fde09387248feb40f437b806e859319ec16142c18582190c16447ed842a1fae850839c80e7016403947e980ba40da3f1c47b1fdd1b5e02f86d68fbb066483747db80fa441a3ecc0af08c51bf621f86fc8faf01fc6954535889a14d218ec26d06391f5622290948fa301e488642f180ce0bc23e7c1991c791f263298fda80df0164037407180b201c2036c05900d9058603d8160841f0174107408780f2021a0b1c07b02c5059e03d81668733017c1cc408380f2020a1f7c07f07dd0e5602f8394873b017c1ce439b80be0e6a109c05d0425085e02e8216842b017410a410580b60412080c05b020103fe02d80fe87db01fc1f6408580f20212129c07d04a50fc603f83f0875f194c1d747c7900e1ff23aec8070eb91ef640387ce8f1720443c5475390221d4a36dc7ff0db51eee3ff87d88f4f1ffc3d3473b8ffe1cea38bc7ff0e2d1dfe40690928dab203436a4767901a1dfa3abc7670ead1ee63e487c68f671f243d947a38f921e8a3c8c7c90f211ea63fb87e28f331fdc3eb478f8fee1e3a3c3c7f70fa118c640a86308f0320543ee477d902a1f523b2c7650fd91dde3b287bc8ee31d943cc476b8eca1dc23b0c7bb0fd51d7e3dd87da8e931fa43dc47418fd21ea239bc7e90e6d1b6640786d88dcb203c3b546318ff218c200cc6e500311b7e36f80188db71b6c00c46d98db2006236ac6d5003101ae056805900d51c9e02e8d1a8e4b02e402d90668bab19ac2ea471d8ca63fa238dc6531fbd1a5e32986968b1719542c5429f8cb20a7a110c06504411b1e34c86c68d8b1a6436246c18d321b0217fc69d05fd1afe34c86be8d871a64361468f8ca61a3a255c6570955142e34d850a8a1b1a6c286450f8d36143a284c69b0a11045603181148237018c08d411d80c6047208cc0630231045e03181168b1319542c445918caa16422c6c6550b19163e32a858e8963195c25844ad8cae12b2254c657095112be32b84ae853b196414e42a18cb20a8214dc65905351a4632986908d2b194c34a46938ca61a4a180c69d06010bf634e82fc8e1b19647f1410382063432385c1031a051c260818d0a8dcf1b2c35846e38be61ac234fc1330381050e03181ad02860452035d11100d518d60d6806302764132039c53f00e510ce03181ad028204521d7c4e50cda1a3a18dc1a100ba0a94884431180ce0eba128c26d00ba06846d090310e821ffc3af424b8eca1e1a0aec80d0e490276081809d045208ac679409d82ba40d408186490c7a0b2c04e831b0c6a1a7c81a81ab02f61a6c34e8177067618f41cb82430d22191411a86a10b160c4401180a502b6443c70a824b08d20944714424b8d461a84219825104950c461888d64872f040c679409d82060c6c0ae869f072e02720adc69902b50c461528de0813b05645db9035020633b467e8ce719c209b40cd82a5013a34342f286e6813b01fc02e81030d3a43a467f83110876027438587ff0e821d2410b81d703ba097467742f382063f520aec15d04560bca36ec1ad01490bce081822919e5084602e8210856313842a9424f8e1a02720dbc4e10ab1))))) (q (q (q (ReplayFast.packedGroup 6 0x452e0ee87e8a163099c858514990263f628a3c19903894516011801b0cb2195c07b511782e2445a8a1c30511b51c666988718a28315ac2c5513f8cb23f1a2dec26d0e8916e62de863f0b7144f677081271e0d241e23f851f120d40fe32e86b69cf70d241f6486b90d622840f989349c87390c0364d4f802e001c6a7471d8cd21c72346c2eb1cf61b4434685e10d2219ac89e913500ca40fc79f513d89ee20c289dc03700da44de1b786e50de13b0e03180611d85416607e80fb20b144c637790610729412e6ab80849cf71784368868d09ca13bc17586910cd644d473d8905207f16647c44fa98cde0b5c8484f9b81a6127a346c68d08ba019c03085e107c13e66033806308fe12fa346c2eb0d193d36372836c8d1b1a340318067097601947b98f3f207e19ac48285990bc23e227a5ce87025239c2761cec31e9639bc0318061024239c27a5c0631d86018473a4ec39d86049c0968ec09d873b0c0918ed49e8b085c82581049dbb049c788468da26213943468f45226e241273dc11f00ca018c0308023003639ec76e81231e7e3b1c17080f69e8b028403380650b2618647cc8f4b1e8a16547a64f999f523e642cb8f9a9f5316642d08fa88d1b1a341e88f7ea27318047d151378142019c032866b0c2e16f289ac0671ee51ff63fe881ca26319a4845868d21493c561528f14a25f019c0318061225b3b8c74181271e1144ae032806304fa0b1a893c06300c2448e7728e85024e3c32890c06700ca447e2b585baa23b019403183270581445637a8779222a0e5236bc6d70421446e06480bf0319445e14282fe828f06c425a8147022d444e28b8192a21f0764886c26f04210fee1a883faa21719d436051099f8e022a883c4ff02cd440e19882fca20312241af8650a1fb04ec08b50fb80a60e4425383e0a1eb14541fa8d40a1bf147486f82b19a3a1b2c15881af21e313842a78e5f1f6d43be0c78d4721db02f40bb50e988ae0d7c1fe4d938d9613642a7847f1b2612e286fc66121bd43966d390b4a1c31ea43d850dfa15e2dc286ec2d30681262e4c585c51311436e40187cd0af5436634e86b0a1ab19c435f50d38cbe1a02865c47f218719ec3284ba987be2ea41f150bd89de405a85cc55f0af542d628e855485a30b4480750af8cea0c9c82a5011a0220a5a70cc5251c3218b431485e920721ada82bc6990c26415a70cc5251c324262853c65d0d0142961759090a1431abc84fc18f213b40b40c6508f8ad6423a84dc67b097142662928500a12f17e42b285e8a12b0ddc1c3802e8f7b1ef43f950938cd6424636886909a5734ac037508f8ba21622846c0cf09391a4e2728692a1171b443349086a1131b44843c5e10d21420e03b8154a0ff17dc362507d8f46126a83dc5f70d8141e627584a8a0ef146426c8dec8ec3183c3b0870ea0eb0c3c7da50738abe15f2837c64d053d41a63309014a0cf132482fc4750939416e357818ea0ab1b343614d538886354a829c80b1f5941462928502a09b073c1a046938cda1a4a822c7c7103113a633684e9207f1b4434940ffa092411c07f503783d207ac32850358ca207ac181503387fa100c28a8944a06309b40d490a881d70b7c07582a0a05b012c04545338a7214ca78cd02d0a7214fc78c502d9f2214f478b502b8cc61ae280dc1af0149401e0f082549027204c4004ff388ea140a7f7c5c90b023fa67df86829fc70e840174e5f80c6397a6eec4871bb93f7e2af857e9fb736042f54fd58c4239ae37488089ccf200c3ce849c9a8b35141ca4e619d5204ac7484e5f80ce12ea315c4590d7d0abe21e8d4907350a9e153862b055d397601884090109396e2d0839a9caf13fc1f64e5380a203da726c5e507dd2f560208bd49c971264268471589321c540364e49816a02e474947158e2a0362722c0c902ed342e685806c9c871b643784e41806601b271ec05b20a138ee02a802e9c731b2c35f4e378cf21942719c44b0b2a0e72718c1b101860472717c2fb04a938b62f58e298616092417e4e198f6620743d887a90bf617a470ac6270d6d38461a081850d61181e18f828505f914ae29586070d6d382e27a85529c0f101c2a04e0595ba0c245224e038aba15f2700c2eb0d2d37fe07382df053937f6170829c9bf714642544945890e142a49ec5fb0d71234e1c08588912712a442ec64b0b1120ce24090168fcf1ea46f447579066251403c807d127a21743f3875704ca0c2418381ef1126234c170870c9beb12042544dcd97f61c326c5c6d10d6135f60e98552929315ec3de87e09283144c24084aa925f075436985589067362c4018d7d12923f64419892f0b9225026c5c833125e1f7c6c54d918f3a1f342bd862d093524863ce849a922b120425748339066200c3ef893c920f0e2425748f18cf6130a419cd7d1292197480c8833124224546be89490cba1a1426388f1120e12b61c1847f095920ce48a8d911bf637f44788dcd1bea132c4194dfd870612c26fac91503a237d26fdcd7d203625226fcc203054137de369854e9beb0ba46f8c07702ad36466c887b10f5224f66be894900fe01f449e89409bdb11fc2554dd18712163a6d0c67b021a0b1248ac85d0612224c6d08915019e03cc07388f11066132c6e84deb8da6370632c86b09b4337ac6e089210a22142c6d0885c9bd7121c483493d927a37a62fd85ec9bcf) (ReplayFast.packedGroup 6 0x32748fa8c90a45f2d045a18b4523ea2ce2916c9851f962b1a915c403089e10da7fdcffb0a0d36de28f838b1b6d48a632e8d6ca44f0b4c160522582f2154a274c66d09d22fd480684b90976122424584032447028c08a50ef83a643ba910c6d3243f074c23790b4a43b00ac01080f6a437434c59f521982b2063a90bc275052d482e013920a8d9f194c3675215891200ba909c0d320294846086919aa41f2d1c8f78b2aa41b1e043f741c7838e0292905c0a10805482636590d4a40f117430f52058d9a1afa901c66d0971474e2b2866323a548063d187d298772bd461d8afca3ff197c8cc9096a3fb19742638d7523bd47068e08818a3f7171c86951f98702423a8fbc681093617041b18588a3eb18042e390268c5f18bc24e51f38b9218828dbc5c9236d47c622b8616987730ec58151ef963e38645a551af8d9a46ba8f6c8030d0d46be19191aea3d70c2c0ac82fea3cf173c2b591e69b9f373c8ef51a58b9e46928f4c6630c021ada61dcaff1c322bda619cc331875479e33585b49867180461951e58bf6181461a51e38a4a324a8f0c5fb0c0a2cea84cc7ad2131477e23a9098a3bb00bc14691db891619427fec4751ac23ff424d48f18916044447851d98dd6127a8ebc4c7093d463e8c78154a3ab17247e04d8b8ca6362a8e9d1bd0be147462fc8c38a39f204c34245f18aca18142f851cd8bf617247d951cb83c2163a8e4d0a71625471e1c0858ea38b174c2c551c38bf6409a8e0c8051fb146fe14a8fc0a37b1f1c3f051bb8c0240aa8dcc1ab014946de4018fd8a36b0b5416051b390061a026c0cd811bd146c62ec85b8a35f1b1436186711b2946b632e8661158d46ae2638b10a347429c7d68ac6a33f131c2648982a1df147487751098d3a44225f8c20117e132160ce8c849a5b06846964073815e01ca5adc0bb16b545fe22b9032a1b7171486d51518cc6454288ac0af222940c602e90308d3f02b434f4533887e14ca157c0af055d1f560d387d4863709b418d45a788b2169a06cc0b701b1457e02e915e9c3317ec70c51078346441a865c6572195396e2258e5a99c702ac671510b8d96154a68cc0ab1a311f6e13487da8dfb02c437e47d788861f5a29ac1a90a6941e628c90788f23145c3c8484b8a26212a87ec43b22fd37e60d690fc9b2719cc6c94dc9836a37220a3c0c3028d37762e18e029b2f145c6ee4d7985ba37e2492c6cd22150b4607382d089d30bb42744909907e022a46bc04d041120fe00f82568bdb168436b4411882217b4434479182e214323c6c1710a161e2632783028bdb10442f6883f0d4e1e444928d790f1a1e2440287ab11ae24248cf83230d860c246cb49098d5e3774484519f861201ec03f88711baa214246bc30511ad40ee36285f70c451e4620886af0d4e35f42f684e1121117b641f83090bda1e42700c5e121491e4635786a700fe01e403e88711bd21f943c88d79081e215c22e903a8bdb0c1418486a710820c8c2f64d978cb619c4334875710da171c34145ed80fe01f436286c30bee196c33886690bda1d5c43687e10b8e2014341488f83a642d2425c171230920fe41f85f3109520fe41f830910b120fe41f8869861221a2425c309108920fe18486a710c636143f08805109621b42e483050d063f64420865b0cc2197c438883f0eae0c8c169821d11170a14161484b8bc20ebc425487b8bc2380243cd09b0c691f26237854e8eab136c254475185d61c72208c89f0d4e01fc03e88990ea21d5c20885ed1bd217dc3aa44118ea21d5c20888990d4e1f7c3f886210bee17ec3aad0d511511d46208889900fe17e48cf909688232264353807f00f201f42e091ab111e17cc41e887b0ea2099418381ef10f210443ab90970b8e1f94451879105d635e43e4888a882317cc43d86a700fe01e403e856b0b1a0d8c20887890f0217b46f485f7234622a23a8c07f00f201f43a887550f021e446cb51ab8b82170c2e48757234a228a8d4c4a90c821a3a8d3c5d7234b19ac85245ef8c4e17ba8d1c67123430c8c360510b864e442a8cfc7df233b1fc4310519b89ce12ea8cccd810d09353e6a78212a32f19342dd51958c4a39ac34351938c9e0b1a8c8c27f05fd463e08d8cef02ad1b5e6a786d6a31b19cc24384b8977b17242e38bbca3170d9c7ef47d180621f428c4c83b204e20e28c3c1d904da083a8c2c4810a15460e3288811230315cc0174fb38cba3ecc35b517f868e101c1f641e783ce095a8bed03704b945ee021857906dd45e60e786cd068145de206803d015610f41a28cf30eea428c372879706da13242315175a1460e5286dc65f0aba436c341517391ca131c47f51718142019c03080270036177c1c8847107b545be0338063097620aa886c5a1221945b605086148d9f1b3c358516b8a46064a8b4c5f30caa146c373c6990dcd459e23a849a924311d449051658dda1ada0dfc0a9037d3d562f98fc68a973e2c7bd85e51ea9151e2a585470d61458e0d38100a2c304b4019819900d545660cc80ad22b1457e03e81dd0db1036601c80d8a2bb102c042501d8b12192c257464780ce019433b85ba85e7028404f806700c6018401380230c8e18f434d8da5203a130c17988fca2b7148c2575159824e34c403651578cee130a8aac56b0b11454e4048686a2a318042d1514f80ce018c325863f0985453632786430985)) (q (ReplayFast.packedGroup 6 0x1a1408a88030fbe425c53c91571549241e2f983891922163c2c481ef0b821a0c4018759052e033c4838a78a4730c24951884b241614840ef9239150a498c200802d004248d426d8a6aa4c70f942f98389192216242e08fd910061f7c484908f14fd48e6425920b17ea14841f285251c322ab432e91af14564a9c550856b24720ffc20080a3005a00ac010835d06a248d425784c501d21a1408a8805255e190c2618a74a47309d42f983890b1e16240f785c11fb2200c4028759255e0a5c32792b28d17148432a869d0be60e2464886b10b121a2c91c84a9096210dc0bf9262a547212c5fa81df06122a3c54992a31522409453652a397ea49842e085c715160e0c2b5908f0b1a17cc1ff844f08ae49fe1ee927d844e16e2930c5fb23bf3f547ec51af8c0e46bc93e84009923192c64851af871217cc7d1d29f0c0d3e3e2fd85e90c4e1ae23c6c31f0c0e19ec93045d78bae424a0efd1af03bd166e0dc818c89d30a1419582fe83bf166c0ef929d24aa13a43c6835d06a237941ff9203089e0c2454b8a5315562a0422f83670a4a3e3a274c1df253a148c184886109d205c41fa850b0c9e33ec17f44e986120f9496c84e915511e362008517107e1e322cdd1af03be166c7cbc5170f1a20fc2f9926c8b37077c1f28bf5253a4b6c93f83ff0802113c22b802d04ae181c901929724aa4a8c22f830915022aa451484750a4a477c8f382750cca3e5c7d187af153e166c3e3527fa53a195434e85f30a461ac41f286d1187a326c93f8cd8a5b7077c94e83e525b30c245318a8123fa2aaa931c64b0c9e0d745fd84010be6163a0efc84b03bd46963389182a17b1a74017828b23050d7e303831f24c5077e34e835f03be42f42fa92750a42362a85ec35f234a42f493a51a588fe44e61848a7283bf077c1c483510801077e94e81df07fe113c22b91af2212480c1848a5315522aac8d2845f0a4a44e454f520386122a9a0efd1af03be44261848a80a04b11fc90141df8a3e077c254830909de2aa20efc51f0be6482c5fa865707ca11cc320864b0c9e120c2c785890806113c22b929f086e01347d5910903be078c17e85bf02b205fc185850709621ecc345881d19ae33648dd8cce86bf4a741af920b0cae4b642fa8401005a008412b860706122a5c5298a81154e28a42e4845f0a4248d4330868321b2131440586cd0f7240945554b938cba19845c952d986120e2e67b8a7286bf4a745fa838b07fe1004051802d00560d741af835104ae181c96386af095e12a4262830914a62a045538a2908be03a433081150d0a202c3dc854114e61494261867315554b1e2ef8588871717cc32b851f21b21b341c483e5071612bc25480cf098a32442c7858903de1704184868715022aac40188050eb24abc13982969923147c1c484af0be6482c326856f06be4b1420180bd089e4b1a1c5c5f30cae147c86c86cd0712482c5fa83e508e61904325864f090611fc2c7858908062fec2e0844f08ae056494f8437071605fc17e8fab09620c2c0ef84c50b7e1a1c638880319224b5e3d68506a5ab045426152bf8d3a4afa969c30914d54b462928c48a407137490152cf845616e2966c6790ae61942965c52518b94b260f382fc9293157c48485c512910e2e28f8089071610da963c51f1b6e00bc1a8843702fe12ba962c25706054b0e32192aea58308d479552bf850a432a80cc80520314af632682fca5773efc34052b98ade07f42c552b786c63f7a95ac6770ca14ace06784aea56313c425552af8a4a1ebc40c8dd523d747ac80952ad8c0a242481c902aa5570c24534529fa53e095a954c5e9207240fa7f4cfe921714a9e4849039252541f685c87d3a0fa1f4a952c30914d94a8e1848a52a543034c24e529f8ade472a94ec30915194a6e540830916354a665a2929786122aaa93fd1fd24eb0c245544fc78d3a3f1a2f8c4750aca181433189090be21f8440b87c724fe1ae22f8c56508ea1eb43ef87fb1ac249d42f85295903a4a4e30286630d6d4a461848a84a51f09d4946c7fb1b894a2e1848a7aa5130d9c6c84a7d861229f2926c21d249938a623a855f0cba477c29287af0f621ecc3e387a9103a09cc6b48e2920254a1e12f8d68a50b0c24558528386122a4a940c309150d49fe185827305f913a62748a72a4fb00b412b44e989ca13a293ac24924e949ee0ac8300a4f3095c17e52778c6618dc2da527582b209cc1815273849235a224fc49f0fa50b5e1428607063e19bc16b81e7058549c627b887aa1e7157432f90f2a4df09d43338630a4db14541fa81710f1a142c325864f17f60bfc2c7841f04ae063c012901aa4d719e416352698ad6499e33c9248a4cb0c245a1526383ce222a930c1e705a6222a92fcb4b0c0a2cf292ec67724b70ea425c42db85b61a4292cc5f70bd1495e531830915f91e3628b878ca497131c62a49098aca18142f4483fa49620fc4848171031e06440e780f6a4ab0c245315253898a1a5a928cff50b75493e142831f05fd493633c888aa49700a412b50d38b8a434a924c21d0b75127e3d1849ea48f0d7c2ba524586161d6c1545243889e0ff2920c32b0cea1b0a91fc6770b6948f61ab845507f948ee1ae80cb1fc2100a91cc51f082a113c25484830902100a43cc879097548de34c86730ca148d67d584a909560d44919c0e1005d48c68f090269923) (q (ReplayFast.packedGroup 6 0x2c6a364c52101d207fe856819083bf07fc0ef86c90a421f926fec6691b05077e0ef827f01e6080c14f41df8a423f246fe81df245e486c5838b110a4212bc0ff91cb03be2c3c19192ed0b824bac977c6431b054bb67d2868110121ba4570927f88be189291ac159256548be29084c5096203a491d8b10a43748e40ff51ef8aca17e42f54fa58cc22ae26fed23503ff212c0ff44dd8c2e16d20ffc1ff09ba09fc0798dfc89bb07fc29084dd098a12a432585db0fca1a9c2c444dd83fe148426e85c109de1f9425486a710b913760ef852103fe137458391c909de176c7d251c9962640462928b0483ff14847e481df243607fc07480f101e6483c91d90110c9a177c96b85890b1a1a9c8e48b0f0b8e1934321864f16164bc491551c9960e483c91791c90616202c3dc8b0f25d206e42a2845f15c1404690d81ff01e203848f785df25ae4bac18f90110caa1a74328858d0cfa07f401783a306c20ffc8f8844f24fd4bae07880e105fe05e497792eaa3df077c0ff80e901e6486c907923b23de4bb40ac85c105fe0c2c91752d780c2019c05092d6a5e30e8c2da91f106c14bbe2b7856d0ad640447f0831100c24b5a976c64b23de16340ac8bfaa4774b94583522fa41e2c3458791c3162547be0ff864b0c8211cc0ef80f301d2486c58391ef25ca48ec8e485c1245e1632975c5890b1a1a9c974c23306814b962668974a2073eb456141ffa4361484257864f25d20564972829f053a07fc103808b04ae440c0c952e9a58a0644973c01f01154b960ef8521096212bc3258473098a486c2ef858d25ca2c1c8f78641098a48be58791fb245e448444852e59006202c3d687b925c62c3c918845f235e15140dc8192a5c72c545728fb9164d48c6575923115c54b5e23883dca45f07f4917523b90061eb45868b0524633ee457051ef968e2d0c58f8aef07ce47ba917c2051f55483e5a18b1f15de0f9c907521b8a4217cc90d85df0b121644326856d17f605fc21a521b8be6077c29084b1095e1314239864b0c9e120c242868b1ba216245fd84350b820f440ac8089085a0f94905923b1f9a078417e830b245e483c90d923110064b5c59052e18bf63eca96fc08b0325486e853921a83bf0e0c0ef52dda4560bfa96dc521247212aa96cd22b005e49ee0b692c489d313a40b684e924f605a408b522b85160a3401741df83be48ac959522397ea0ffc91184c2a4c70c8c1a0522b8a42498c257817903be48ac31f86cd06460d0411982410b1948ae6c181de938b27141f389a0886b48ac21a51cb8caa1a74142832b0cea0bf412b91cb206d4b0e83d85e8a57b08142c652b386463fe2954c66116d14a9e1b0802ea54719cc6c1527b850a0cac33a92c905953fd617e8ff50ca1498e0ef92398c82360e3668d82a397193c325924106561a9c8e582fca46b1b341ae41df9096077a919c35107f947e632e929d0d0a20041848fb1151e46a62fd903e9fe30f9c70c830915593dee32a869d051615bc328490788fe14843aa47fd87ce38623f9c30915211f9627785db2351077e0ef83830a420c247e48a7883bf0e0c0ef47c58cee42f23dfc7fd0d6d17562b286051c5a40aa0efc7f30a42077c1848a8509ba29aa0efc7f30fca077c2908525061247e43df85d51c320f9c52b84dd1491175652a8aad07ce1b442ea89068f7f148434e85f31fe23dec22e87c10f8a1efc3ef86e91f6248cc2fd86b70d7a187c313830b0b8217ac2c48249257948ce6c58aaca3f30c24554915789de21ea84cc629061617ac281824924f53dee29085f31fe210d422e8541098a12a4258864b0c9e05fc5fd8dd08fe7077c3f285210fe63dec1848a6b1f9311fc3aa4f7b8cba149418491f91ef617ec70c903f07ce20648f388051f9225627bdc3090a4a29541f389070ad6455c7bd92330bee40fc95488170c5a4262919ca2b0ad6479c2e889690b1a3f2c1128805258616da8fcc3090a4a2a9c529845f1fda2a7c2b591571452479c4b384cd1fd63f2a8f3c52101d213c425851af809a022a8abd24f0c0e19e495f816902da079c8124fed8cba18042e38fec912719e410e856b0ba616da3f9c1df0fca14842f98ff1086a1174044889322121fcc8aac30915051fce32e85210bf61fcc648861f0b8216242b589132021224e2f9865d0a4214948aa8309112620047d89293207e17ec3458aa0a2ab149404485f30cba0c244308aa720221a2c2c48a9f0b8218047f647e5a5061f949455025863e0a14165888b05aa045a808c5210c9615bc2b69233095d1f961c1929d0fca14841848a9109ba29b27e3c5fb07ce3f0c7c785e904920c2c316830102b23ee23f2c38303be14841848a8f0bf63f1c52685fb10aa19743f28a2504ea49842e085c7151615ac2c681ef040a07f47d584a9095e131406790110d091f96927860702b209247e187e10fca20143d986851f72131423984a89f8f197429085f31fe211747e387f38fe620144494fc79922187c54585c122a9137623f84dd0951324630085c70c3d224e3428683098a170444941df8522077a345c5f323f10d7632a85f31f8d077e0ef83e510962fd4951830906ba409434583ff08ae479c53c8a6b120f149470c92a715410d76184884b24162fd429081df07ca48e45588aaf235e28bc13a8661120e0ffc20080a3005a00ac010835d06a248d425784c501d2) (ReplayFast.packedGroup 6 0x117c7f5420b82e2145c7cb850c81ab0e340ef80d504162b8c57a8b15163e131c13186cd064642bc55d8fad163a202422f86e92075098e2638b21163a117c5828263163215ac2e88677075216ec91f81e70c2e181c20780a306061e24327828d08ed103e1d4867702d205b423c86770ad617441d485bb110a195434e82f90ca2122410d8fe1212a4af2131cc911cd647ea105c41303be03541058b0108ea2d0c1c68aef07ce285c59586cd064648d43d88b470f1e1ea422f9097081e2cf4131867120f63f0a209c0d504160e34907420b871a03540ef8413041642bc2b3856908ea131c2cd83e7246a1ebc3d887ad100a1e7c3c787c1093a033c881845f081e151404081b903261abc6c1863f0cb647da2cdc4c708ea2ad4959866102b21a1440187ad254648c22b4d2a315e5159e9518b0c860315ac3f3420b871a03540ef84130ace15a4263859b07ce4a7c5a4845f162647fc59f83a90cee082c2b585d10b7648fc3d781e70c2e47c4402860708a648b42738f9e8417131c8ff8b3f0cee0ea497b815924da493c56386610bde1e242dd84e70416079c91683030602200413992448bdf17042e891a3167e200c3ef90968b37131c23a8af115da197429285fb25c240fc2e3881710322074574879d0f5a20143dc856b093a47dc97b8543019e1abc0ac859a8ad3077c56f83e71875159e57e8aeb168a1f9423a84c70cba2d0422f85411fda1f043e18b390f3a1eb4402856b0ba212748b391f725ee033c1b186af02b216348d781908827077c5728af7164e0f9c23a8413246a1ec43d48b29212e2c9424bc6711b05104e0ef8af708ea2c9c57283e7165a2c1c59485fb0826125c7fc830b0cba2c9c95686b9164a206480c8788892f2c9c0ac816902da4b8c3d887b30f5220744848f8f1bd22c9418582490cee0ea423cc2fd0c9e12e423bc4c309ce0452209cb27249e181c0ac824925c643846f4436981a6419a149c677261503561c680d525220c245488a5705260da455843eb87520f821b4d2a314ed0a4e7f88aa8837f086c2dd40d583be0e341f5928b061229745408293144609d433080d5254629aa06ac4c70d0a20047d888030fbe1e743c58759109a214452582ef150e159c316847708f203548eb829706d206fc2fd8a82837f17ac35c826903b61b6c3a5910481ab29ac3168473150e213c06980d5092e257c0e784e7037e497453f41bf8c0a4a4c2f586b90a520924185830105fa05b414590951e2e3c640df84128acf1e743fd849d0936156c2b280cf01a60d8c53f895f0ba2423c0e7858d0d5e46bc0c9429383be0c2452e84c715021a7414290af0c0e2a1c12481e70cba0a4c239862d1c6e29fc30291990bd50a4e32e84c70d0a0c2418f880310021e7424e80d30526257c31882d50aca222c33c8a7e8a03089c1ef43eb871a15dc92a875d098e0c2428090af07d6159c3d787b11ada1ea4313865b0cc228a41f386cd06464b0a2b3c4750ace0f9c91a45678612360c3398a7287d70c2423a8a1d1086294c42282750cc235b434287af100648d43ce87fb07d6126c24e856901a2035436a876906dd140618484c708ea0bbc2f792ff12420f9c8fe886f145e09d43308d6d0d0a200c3ce87fb093612742b3856910e21ebc1b480d10dbe4144280872b0a4e0582490c309098e2e4c5558d6d0d0a1f0c4018e0712414146184847520a23ee455545ef8612131c23a924f0c0e05641249051155629641f38fb90f5e1ec46b687a90bdd474e2b5858c9c0f131c2928e0723f91d763ae8309064642bc512866124264c044b047e7875248fa3aec475253a0c245268a9307ce197490989610fce289413a85f1151615ac2e891d30f5e1d7453683a90cee16ec10582ad01f2466a8e9cfb902b229b427387888be311d42f8824923a51e2693685d1075219dc2dd84b903ce1e223f3d24f0c0e05641248d610f621f9c54752598cf24c2a92ac1df26064c1498490af24aa0f9c1848323143e49644018fcb2602256a92cc3230f5a1f7c91a8a5b0d8e18b492c530d86464c02985c3a90b754c26982930303be49541f392ab1c324c1e1848a64a60b077c1848a46a607077c9635235a46a141a980c2e922f14bfe23a84c70612287452c8a5304ea19848fe85251ada1a1440c88030d6e178c3fd52fd82c24bee39586de9fd73fac34252f9a4da2fec962858f003e1abc97a52f79fb6358457883e716894bd60458190a0a3131c82852f388ea3ee2976c45f0bf6187a828c65d20a14bae9368bfb0b1538de32a856b1c6d4a7e1f391fca0a335d47edc47520a12ea6102859091a715bc2b692d8886b3f6c341438d8be60e349368434871b17cc5d48171071a4a7c21ac5df11a50e3629185f3004202241c68434a58f0c2452f4fb58bf63ed2154c2750cc20aa294fc56f0ada453c96c4fd38c6a3f4a936c64d0ade4b125d4d1cb1751482e1fa842ca39717cc936879097530e045d44491805212447bd4fa3861229da5d4c35d0d9a17cc0ef868b258e4a7c7d1860709f219f497580610bbe2ea27d1c5f3258e148c21a91cb0d16073c7d1867d25d63dec0308063241610b41748155029e0f440bf85890c9a4b12963c56d258d4bae29185f3086a472c0448f7b25b12e3632e86610cbe2e3290dd24f063e05a408b82c0a397192c32784910b1e05b45fd41df8706077a3f2cb450a4a)))) (q (q (ReplayFast.packedGroup 6 0x4942808c6210fe21f343ef907304be2f5a6fecdfd0d0d37169518dc49ffb0c245804dc59b8a3e5c3df4fc395223e3e1848b2a9b8b3efc95981711f1e3f0c2638f971b8a44e42af92d308ea3fb41848a209fdb19849474dc5898e3efc959817106461b347d28b0d160a157c23a8dc51f8f1f7c3fd827305fa1b1412485f70bd53f0e0c08f971f473e8c5884f8f9f2e3e3c5794fbf864619d427482d516d13e5e191827f1b1a103c0f08bf29f1f0c2452d4e2d8d0237f67df90729bc7132c4df4c598b921a0440187cd0f3a41cc6f1849c981b1f3460785c920e630325b3c4c70992263a16bd2011fbd060616b818101aa2a2454682d7030203545b38c54951b0c2459142d783020b5c5468c5906122c9a62cc2d703022d9c62c42d79ffe0b5a62fc30916512da614292c911150b5e0c082d70f7f4a945834791a5162c5216bc7911bfa0b5c368818104fe0b843df829b053a07bc06780f302f20d041858c5f188e2da462d8c070cca17ec23a86b9102e1f343ce9073093a17049294c75805249ea609c08922d51e4628b81710ca6035436890d91bca17d432782ff258a0c84012879096df05640c641819ffe06025b3c66d04fe0b8414d82372121060606a818116ce2dae5848b17861229ba53eca7d162d2a7654e8309166d2d9e16b86d11bfa035413f82e10f7e0a740ac817101e605e41a0830b189231a49688b6b0d76205c3d68ff318110b9e718811900520a34962418196ce0604173913916190b9e5b381811bfa0b9c2928b6f061229d42fd82eb234e184c7c54b6f8a4a0bac8d3861323c23e2a173cb67030237f453c8309162506066fe82d70da2194c06a827f05ce0b843df829b053a05640f780cf030203cc0bc817f21b20d041858b6f182617d25b7cc750a4a2dbc40b87ad1fe630325b7d00516dd304e36883410616304c29284791c5a205c3d68ff3181d38b68028b7088f3149470c85fb07ca1af423c8623102e11743e692b7085d304e6098c791396419c3d087871bba41cc63785c121252d9e7168b671899314e8aa8b1c989b4b4c5824be997d20c248084b679bfa38b416b86d10ca6035413f82e10f7e0a6c14e816902fe07bc0c0817921b20d041858c53189a17d462785fb0abe23f45b386650d72211440b87cd0fbe3f7c2f48f1986c63c5e1f2842e9c5b05c46f287bf0c9e120441fc30305fe4b14012883f06421e4605283f50f2138565eb90390d79199e70a8667253138565a48309155d199e2af8e1506122a9451786670bf209d48de8bd69c2b2cfc2e185f90c4248345eb4e079c2a17aa6f1c0cf03de0a7a6e6c4c90fcd366e9018b408d1f48643474c918a4a157c2fd86bd21321ada61dc4e50d29306e2928c4e96d719945b54be98a4a29aa5efc52513792f5e2af85ea8e7b181439e4b398d3a40d4962483f8a2e20fa571c421031d251e1848a98924315c496c48d385ca422a428c37f23cd213600f802901ed211623480a49087358487085e88d1f1a3c7f947e787ce0d9c8b38ffd0f4205643d4927306051f0e2f083ae8f7f09fc1708dcc8be306340c78491809603da209c02d09210cce34e8ff481ab0ccc20980d4866717c406a827f02e22fec8c8870d0caa0cca2f8c0d502e209fc5fd926d0be10cce28b817106660cc485090d88be317cc8e345ef82fe0a72207c32304ae363206ac0d50be237f4207456789123f321bdd01513b90d764058fca85db031c08c420b87ca40820efc65f128d035606a867f0fcd035617680d51966176c36883af18b1035617681df06ba1b4406a894b06f5077e176820b01aa09fc64d8cd90a4a077c61e8bff19ae117c6ff89f70992159c6f1420b8bb6082c3e186d1075e2c32176c20b0bde0bb458a87c319050bb62f782ed06ba1b4406a891906f50bb62f787e703be082c2ed87c315ea2b8c5908b1d0bf6117c36882d705da0ebc55d89772022199426487be86f7177c1bd45ef8bde1f9c10585db0f861b441d78b068bdf17bc1ae86d10fcd17be2f787e781aa17c613f901e8bdf082c0ef85db0da20ebc2f78b13161e38641f38ae08bdf1b4413f82e10d220a6c14e86970cb619ac5fd80cf02f213140ac834106161f9c2f887af0f621e7c3d4905f0bdd1f9e29286bb102e1eb42b38dd507ce2f5a3e1c27f05ca366a3e0c2030b191e3e73590a68f171224328475d889e0ffa2a2c75d1fb50dee13f85f325d605b42a288d30b12162c1bd8fcc8f13149432e84c71ada1ebc40c8fdb20261d760ac830b23211b7e1f283630859166e82187748acf11d43ce87ad093612747ed8363019e056497c454581de081c14f44f78b363f6a105c1df0522082c148840f0a8a1d44148840f0da2151418484f7075e29ca27bc30909ee0a4420786d10a8a159c1d78a6b07ce29e470c8a748d1f1ebc3cf916689ef0a4420785450da20d741d7830914910bb627b82ed0d2d17c65f492f3182517be5ef8c1b1872310c1f390968b371ecc94a4567881e159c33485dd214915a61c3858c8acf4a0c20786d106ba0b5c0ef8545253a0c245268a5f151e289413a8567041629ea2b3c6d108ea0f9c2f88a8b0cd61a4434782ed098a2584069849d0f421e6c3d48fb10f563f1a2a2c5dd081d11e63f887ef0fbe3ec435b86bd0c4e38b223bc65d0dda46a2209c1df0415103e0ef820b01a90e362fd86650d6d098e5c98aa714a6) (ReplayFast.packedGroup 6 0x19942f7824905fa0c2c35d88170f5a37541f38cf714ad17be29285ef15591b6617f830316720c2c124865b0cee1aec40b83090fbe2aa4551860517ad1b5632b847f066618342928b43158a199436c81590daa092417e830b0d76205c3d68dd507ce33dc57746d58a4a1b5236ccb4305fe0c0c59c830b049219dc92f8e148dab2d0c562855f17d918b60c081eb1f4518369428b4a86670c8c33983328bff11e40c081eb10960cae8108a84862b0cac33a8b6883d717f42078479027207ac32e84c70f1209ec5c88dff062a27445bc8fcb10061e745f982dd03de0a74067849d193218b48ea45fd81e61e822a2cfdf07ce1f2c3d5850488c3136c6f64365840207ec1ae8fab06ea12ba1aec1fb040200ba18ac4c704f61e2432e87a9172237fc26385c10b8a17245f982dd03de0a740678b63122e2dec4e98c9317d62fc47e583730ae2200c3ce849d08e6313c33b92f0854f19e410e8571074616ea13dc65d02e22fec14f80cf0d0a200c3ce8b7f093907ae09c8479189237fc5c881eb182e23cc47a89b516be14942668fcb1006200440588050f5a3ec43dc92af202640fc2a1854106160c4c18a84410162464488c871102b2186c3b2850308f609e61f7845f080e436c30641eb989211e409c81eb04f6133413c427b972237fc4d689870a4a2fcc0f790730f963ec41c689b684f319743d441eb972237fc32c869d0b8a17245f981ef03f6080447b8c3516c226dc96c8fcb0ae2200c60686770f1504e623c840f0a8a0d740f5813904f21e3453c427982720c243c68b1282734a64263855f0cce20741848b21114a22a456391a308ea198440188091002202c83e86311c5a1e743ef86e90eb61c8c1b2836b04f209ec12f849d0db21b545eb8b490de21cfc38985fd0bfe17e4312846100de084406b9059223204e40cd82a6903b157c33385c906122d22333ca8708ea1f1a0f5c35d02e20bfc18192c5004a07ac2078de50c8211cc0f38249064205c49278667014a17643f0c3a70b751f1e50c8fed145d0d76207854508f231245c88dff06ba32745c989f90f67373480a435d9722131c2af835d1bfa1ec65be86610f0e3f021aecb911bfe131c2e487b108ea0b7414e80cf093a1e8c5ca835d13f91ec62e48ca08a8b11e4207854525562c0a2a2cc3f1bfe2e444dd8b65099a19842a287a99c5a1e1e0f78bf28a8b172462144798302035423c8a9b0a8a09fc845454581aa060423c8c2f153632a42078ccd0f0e32348458525198a37fc5c889e9170a15143cd9067019e0a7c5fd81591fb61ecc40e838d19911e1e23c818101aa2a6c834908a88f3060423c8a910f0e3e3a23cc787030211e420788431562285c554855f0f52193c1428a2d1bca2a1423a87c70f5e1f8440c8c9115591ea60c08aa915622c7c54284750a4a320c0ac8fdb0f5e1ec43d9879f0f5220741b485d512d62a8c3e38a2d063e0b5492647c784ea19943e34c83a49e0bfc516830b04ea19948229004963f06046cb8a76908711e43c3840f19060a14139864f0302210c184818116862b142af86651bca2c7c23a87c70f5e1f8440c8c91168d320e23c87870302103c41f92650302210c2af8c830612493c0ac860704922c7c7ed87b10f5217ac2fd8b4699070604421830903022b1458f8525190605647ed87b3103a0e345a34c838a4a157c181824917db17bc5a3483f82e220fa421c30916951e1e23c8181081e1e1c6c38cb704fe2fec0ac818120d2320c659855f152224a465d85fb108640441f283e70b82170c16e81fb04022fb4657829d25b2148c0bf857107460dcc217836108d2190426e478784fe060423c840f1bfe41a45c88787156228b44b58ca315092e4613f8dff18ea40e23c3c47920d209fc6ff840f03021e1c64f8c9b172227dc651c5450f363c622a2c5251f621eac2a29004993f0604207847920d21e1c13f8dff193e14946c38bfb02b23f6c3d787b30f3e20746518f19a0ce373606787a09947263c1c689fa993f0604207847920d21e1c13f87a104fe361c34e8c9f18a2246432c85fb2022170c5f88c95180712242b892b496c70d9c24f918a8f0f09fc66c8ca317e62fec0b481ef04fe37fc4ff8dcd1806254442287870f430b7414e478782b2148c0bf8b630f421e6c3c387ab1fbe3c646b04c45837a057a5b1c0cf01ce419c4ff44798302299c7fe8181184a103c622827f18ea37fc8348c1908f22d8c81cc607063e0b340f38b690cf6486a23cc525187a157c533907b08f20c2c6c68249188217be2fd838d207217aa23cc1590a4a09fc80288170f5a37541f38bdd0a4631042fd8e1504be11e416e85eea0f7149413f8c3d23220c0c18582491c2a17ec620506984fe31260b88bfb17e52dfe2398de4881f03546e2907b18922a2460e8a8d01aa09fc95983231bfe05c46c689d718fa103c0f0870d053e0b34067906916fd312683d8dc501aa4acc0b89093189242949518a6ea14b4a8c1848b089893131c191865904fe363420781e103d60a7c0678c490f46202c342865b1b05312624e847308ea48dc624509986122be2849c0d51b8a4a8c604507b9b8a41ea845c309166941ee06a81812546319a828c74f08c540ee2e49010a06b01dc1ef502186122c7a733c7670df537f623a8e6703de37f27f9c78722a535d66ba8ff29ccf131c13f829f019e399c34350198752)) (q (ReplayFast.packedGroup 6 0x222459684270ce611fc6f684a901e20d8c8c184e9a1b62c92213c521030248bc213923a86cb14842af84c5027203cc14f89411bda12ac25881ef17f611cc1b181590afe1f2c3d58c471f720d941bf8bee86cb37fc079829f03de148409c8c7509d24aa41b28fef124d17ae2a2815f0272103c6138b2d099637fc4f04545827231d42a281eb964e248c65a8dc50a4207aa2a2c1390bd6151432b847f0bfa0ccc59645eb827215142fe8b068a8b157c0af8139081e2cb45f981ef1972172440e41eb81e60d9414f415f827206045958139030211e4079829f0a4224a463a8364827317bc0af81eb099a131c09c830914e6259c8018a62827317bc0f584c7099a13140af860d0272149418482a90a8a400c53285c9238246a22a2cc750d3a20844ad86570a4211fc6f684a901e20d8c86d896507df19dc8c142a98a4a133427d85ff12ba479c074885106c61b241ba8a49080205641f38545052a3b4209cc5ef03d61334262815f18ea1a7409c86570a420c241548ded08fe400c07884a912da20848d2836321b62592154c52112ba109c8f341eb82be18342f781eb0552149489c830907de400c531847510fe429c2e48aa687df0c2442f88630a4a197435989670d0a2004405880510fe3ec43dc92af08f6404c35b85410a86110413880b103761c443c6824b07de101413142a983d6057c09c8657227211fc199929683d7057c30685ef03d614948e682a904d70c24292865d04d611cc23a8a650d0a195c292869d1006200440287df1f624abc43385d520260f9c550830b14aa19dc17e8db7206e248432842a98a4a473413cc30914e909ae32e887f0d0907ae0af860d0bde07ac09c865704f211fc8018333061225b43c6865708fe0ccc438886f0abe28bc3e38fcb08f611f440188010f9a1f7c3ad81f707ce33dc52c41f78abe0bbc2f48d69049209ac17e830b05520774882874b21ae1b6c85881f70b8a380a13cc15f04f20c249868a7884f304e42af815f0bde0c2453c86570d3a0c8c7df82fd12ba28841248fed1f96095c2398803206e1f7c33885eb14e217e453a415f8bde07ac0af84cd098e09e4586897f20062bf213cc60d04f217bc0f5815f099a131c47984c518ea060436a86d92006261e57f87c58bf640ea36cc9731046195c290847f1bda33dc25480f112e20d8c1ba83e712921f144be46d58daa4b949178521084f073c0748851070a4b7a13cc5ef02be13340f581390cae09e423f90030666261213cc4c525ca1b64589415f8c1a17bc0f5815f161a109c292827912fe400c3478afd214e25de23a887e84f3149432e88951132257c400880b100a21fc7d887b9255e11ec80986b70a86150421d8271037a06ec388824b0eca09e24afcfcb0f1a2b0243fc80310021eb47d891eb0a05109e0f5815f161a04e42138b448d1f17245a0415f8c1a17bc0f5815f14121a3c1f4c52507d11a3e0f581391432109e32b847f06650fa68e68a1482bf18342f781eb02be0fa4801895f039e400c58986cd06460ba41a043e982be18342f781eb07d214948e68b0f0f1a14948e68ac30a4a4734587847f0a4a195c34e89811f96200c40087df1f6217548098b3b061619dc7fa43e983d60fa43c68fbf16250fa60af86570c1a17bc0f583e908fe0ccc563922d0cc2200c40487df0dd22d2423f85210cae157c2e4903b0bf220747f48b3f04be0d8c33b8d690c4a12bc59c83e507ce11740bf842f15e10fa60f58ab903d617bc7d28b1303d617bc306815f0a42195c2af80d50d9a0c8c86c82fd10fe220c4ba8b0f0bea3f2c2e4840504ae200c40e8fe903ae3f1c0fa87e282bf18342f781eb081e04e429291cd12ee1e3456189ad039e14948e68aff113e226c4c38e290fce0fa421388031002202c3d68fb10f723f6c80985430a82065c18980b102bd109e29191a321a6170459d84e7075201dc1ef83e106c6109c34749ad8a4a47345618525239a2bfc44f889b130238a43f38fcb07d2200c400880b0f5a3ec43dc8fdb2026150c2a08197062631124c3caff0fce2bb24bbc60d027217bc0f5895f8a4a23d68e68b0e91e72824503900312a5210e332830b05fe05646ba46658cba473a306c60d1b2e07ac94d860d0f1a199240ecff30af9199640e860d1b2e199432b847f0666400c2f78c7525020c24511895f1f96200c40087df1f6217543d08a7e903b18343c681eb0c1a365c58d86650cae11fc1998b21200625dc2f78c7515763f2c40188010fbe3ec42ea8b190f4319dc59c8169022a136c25e466583d618346cb929b0bde04e40f5860d0cca365c1848a830ddb17ec2e491de8ccb365c57a84c71b2e2c6c2af866505fa09240f386ed214e200c3ef85eb0bf62c72376c5c10b8a2c6433b90188ccb0c2c33291c318a518360f5860d1096313236cc0e925b519962e48b1c8c1b17bc0f5840f02721994969860d18ea472458d86d90c0e493c0f38169204a19e458c86050b8a3eca36ccb1b0c1a197455d86ed071a2c72332c5ef027207ac0b883030cca1b6418485fe8db33794239830914e6145c1248171249e157c2868fed214e1724515466582e209240c086650dab46ac57946658a2e1974586862d8d0a143640187df1ad20f94286460d898e30122ffc4c714b517be0f5818108f217fc316878d0cae11fc199860d0a4a1b5436c8159061214945548a2d0abe) (q (ReplayFast.packedGroup 6 0x103c1468d971bfe30c464787b313d50a362078c7501a2035414682e71722181c0f38a9d25a2493c0b490250cf2056453e8b1715f213dc59742e781a203545b5840f051a0354068813903e206046ff81eb09f20b9c63492d11dde0c4c8028819100a057c7e5878913610c4e18582a51b1a079c7a4428d81aa03446248b6a851713344b1830912f5098e26381f7a13229820fac4cd138107c69258c0883d72d745ba8789170d057e5ba8fcb139d04e606a80d103022a6c845827f0bfa11e2068c13904fe03440af929d164d057e0af81f703d603441848a930dda2a3a0afc1f702be07ae0c080d1027209fc7e1415f81a204e413f8a0d165a1f1462f40d182720a34145864f0302057c068852103d6131425584a901d203c40f884cd06ea20d491541f192960dea0f5c13902be03440f881f503d60a140fb830915022aac292838b04c507d60f8815f030249d20f8c0d102be04e413f8181168607dc0f887e503ea400c4bf895f10161ee45a0854119ee117c57541f584fe2c32068c15f027209fc23c80d1098e495a068c139050a11e40af840f17260bbc18981f106122a04555886310be298c51484750a4a3fb434285610ac6200c400879d0f5a3ec48b3849d1fb6404c1b580d103e90c4e09c828508f2057c2078b9304fe09cc1778899112a2d1457e81f116361f9423a868f2346200c400879d0f5a1fec6c88fb1093a3f6c2b0856306d6404c05b81f583424bf20f8c13903d7193c6f2415f82720a14146828b0c9a190c327815f03d618340f881f50a4214346c1830906260de451185250bd50de62af865d05de3fb434286ed1006200440587ad0fbe3ec43dc8d85071a149423e852b207e404c2a185410c121cf40cd80b110ce219488c906302c214141f283e706f229521c6c521109e11ea189c521145e198455785c91fd20d8c3aa41f583e218340af8139050a103c0fa84c7061229a452e8a1f0a4a29942e491c1071907d620781f10c1a057c2af8139050a09fc18483ef03ea288c29285ee8553288c50f921312a907d62af8fed0dda2a0c23a8a6483e307ac09c828d0516190c32782a90a8a04e413f828502be07ac30682a903ee0a34145864d04e6193c0f88a0b1432280429291cd03e907c60fb81eb055218340af8139050a09fc146828b0c9a09cc32784fd03e22d2456181f58cba400c2af82ef163a07d4401880110161eb43fd8fb10f7222744c0889f113611f480992930a56150c189819b167606f4127872b02c214141f283e715da0de66db802f06f240020fad00309263f2c26d86d883e3157c2e487c5234622a459088a5158e200c40586610ff61ee47168fe90a8207c40fa845f0fc513f629084fd0a4a221423dc4db08f513f65a4855f0b921f148d18b21158e200c33087df0ff638b427e92868553057c09c827f081e0aa42638a0707d3261c58142a9881e18340af8139050a09fc13982a914160fa450c42a98abe18b415446b7816e1cb2154c55f16422b1c58184750cc21fec40182a9234518b632e87c50d0a197440187fb15fe11d458e460d9b2e07aa2f7ca2f0bd7473451545458a4214362628f9908f712ac25480f106f70dd401741eb82be04e4321864f1bca360c1bd830914d607ac53c8525239a29d21f7c66714d10dee09c827f0c9e37943218d832392057c0c086d511ea2c4a1b2c47525190aa62e48b4883d70aa453c415f86ca07ac0af847903020c2454281f7156233dc7f88a5686cb04e413f818103d6057c23c81f719ee483a0fbd2ef027107ae425847882bf060453b8181027209fc1848b10827304e40af929d06f61e340f5865706f611fc19983650abe04e4425852102be31d4184885310ae29ec5128a930cc209d41f78fd91fd2200c40083630f9a1f7c3fd875b095211ec23e84c503ee13f48fc43ef90aa11fc29086570d3a1714545867709b619446f684a90ae203c485e437b827229b4184815e86cb057c09c81810fe50c0e33b8651052315c48c041eb82be04e494e829103d6157c23c840f02be04e4941865d06064b1c945847506121e345128275151e1fec8db43039f5e1f14536429183d6131423c813918ea05c46cb82ff249e0dec190811d039e0ba484141eb83d6157c23c815f02724a94963829106121e4423a878d1fda28920f5c40f1bca11cc23c813902e2493c18182490a2e157c0af8fed1706143485385c9170106fe2b981be82bf04e41b2815f0bfa2c9a0afc3650a42195c0f5815f027231d434e85451112212c58a85eb098a2c1c23f8ded095203c41b183ef164a33dc4a483e715c917ae1b281390a8a195c0af81eb0cba31d4583847f20061e34342880310021f7c7d885d50f422c922a2c5fd06cb057c0f5865d02720d945938c211bfe276c62487b318fd0d961b285448aff05c417f45458272057c50681eb0f8a2ca21b2c15f03d604e463a869d06ca37fc1bd85eb05ba0a6c0f7854520e61f2c7d887810baa15fc26587c513b917ae52f84cb12c115161bd84c50cb217142bf84cb22de15144ec457f8cb223ac60f854598060d721bdcde3180d0d960af81eb0cba04e46ff836505ba0a6c14e81ef019e38b42e4837b18450d960af81eb06ca197409c8bf303de38b42e48c80884f0ea42b885ba86cb19740b885170606092431641eb827231d40f58545098a057c09c8c750d3a17ac32b852106ca) (ReplayFast.packedGroup 6 0x1af616382c30d6f06d408b45678caa18c432a85e30acd1a3e13482f70d6d199e168827d0c5918c613e90c28c5b1fe4160460d891e182e28b846d0a160ff40b78fe08c1305ac28545ef9f9a158c2f745fd8cf214ac32845ef81be0a722f5c48108d917a616385e7818e19422f1c67b23b5167606f802e8ac70a04141802e8a570a1c2954561809e43aa259c4b7096619422a2c48708d914ae144802e8a1b19748b24073826601ca283c115097514162908fab005e038425544fd8d7a40ac64a8525195d13de07382a0893b193c161447d97be26fa23dc28f0ca111e605f80c10ca111b628b8508886f02f40c743ef891e142a1f4c65f18dd0e362ce863086d714746b243658036009c030806707220f7a199c0d50a3a04e426286d30f910b9e52d84cb12b904e609c80d509d6035416bc51d0da635f2154c65d18f10a2e718818c84f717142e48b3a83ef14741bf846f096207dc3538437030615420fbc51d0a9d07ae2af85e8836f0f9c5f34139871604e40db81eb03ee2e4c6cd85c90d02200c92b827b1b220d9c529830915d507de97781f683d70354369851d0d3a370491085f483032e3434041398d3a035428e86d3027218ec358828504fe190c139864f0abe074c0db85f50516060419982a907de07ac32e836485530b5c1848475080a157c1c6865d251906062af86d3051a0c8c36085f706d6200c40486e923e6437c3fd8c0f08ea313a09cc139107e157c06a86d303a606dc28e82e707160ccc1f4866703d619743f3847508da3fb450e8181055111b6369921f14090fa641f838b066603541f482d6881f0c2456143e98fce0c241c687c524422bb21c6c6d3243e2bc216bc309163a0b5c59043338abe0ccc53286ed07dd0e2e06a837b8da6074c18f90dc86670c241f442e781aa1b4c0db828d06463efc17e824906d6200c3ef907f17ad04e66248b911bfe035428e869d0da637040e981b70bea0e3409c8f9703d60b9c1bd8a2a85cf11d432c866118b20b9c4b441eb95060b5c5434139871a2e4406a86d303a614740f58f97081e11d419988bd07161ebc09c43338f8a0ccc5b9440f96f62df416bc5c906f107ae1c68dff0cb2035436981d30a3a19847cb81eb08ea31646b687af05ce20dc09ccbf305ba07bc5fd829d05ae05640b4817f06c604e428342e78cc21a7480a80cf05ce45aa0f5cb910abe07ac2e483790f6107ae06a86d3122e07aa1c6cb9101aa1b4c1c68a65143e17247d688090dd2103c53485fb0c3e1174447440f851a296a1c6cb911f2e0e345b087c516c90e3606a86d30cc20e3447b81eb97e62fec0b481ea871b17243d4438ba4522e521bdca23145e197423a8c5886f317ec7ea90a686d71a1434386610b922dc20dbc1b70c76035428e869d04f617d46b2433389c21dca173c51d0d6210a485a428b82e22b8c28741b781aa147434e82e7051606dc3698aa90bea3704932428d864634720dbc0d5051a0b9c1458d97036e1b4c28e869d0bea370419587e714ae0c2457741b7851a0b9c14580d51b2e147434e8c3d17ba30641f381b70da6138423685f507fe393c35843138d96153a173c28d01aa11bc0dbc6d303a614740db42d785ae459a146c27b05160b9c1468c7317ce1f9c628428d81aa09ec0e9851d02e20a32173c27b05163042146d2c525ce063a145c0d50a3a1a742fa86ce84f7488406a426b85c20d02131c61b0f2904e609c8f1683ef0354365851d0d3a07dc6c186330bea1ac20fbc0d50d964acc191816905fa095c01281eb8272223a0c0c46f0c15057e23a8a5a827311ac05240d581a2035409c8a8903d6057c06880d502722a240c08a8d0a4213140798ded18a906060af80d101aa04e454481811952307426589d71bfe2a320afc0d101aa04e454481eb01a2035409c8a89151a17f406880d502722a240af81eb84fe2a320afc0d1027203545448a8d01a204e406a8c1d02be31f40c08ca9081e32ac32e8dff0f66275a0afc0d501a2060409c8ca9081e32ac60e8a8903ee2a3209cc0d10302035409c8cc502be131c2668c2b18c6400c4f2415f81aa034409c8a9702be07ac13f85fc83d703540c080d1027233142078cc718562a5c0f580d50302034409c8cc5081e331c6158a9702be07de13f827a83d732243c4815f86122cc209cc15f0c86193c13581eb0a4204e42628ded09523e640788375245504e614580d502be09fc09c80d114fa098c54e852503ed098e977815e83ef2a7432e868510023ec48d48947166507ae06a815f04fe09cc09c80d1081e2a74145826314fa07dc292847503d50a2e6cb826b81a203540af827f16d507ae32e868523fa200c40087df0ff63ec42f385e31c0d057e0f580d502be04e4068828d20060a2c06a80d10272057c42581eb14fa0a3432b847f06662a74292865d0d0a20047d891a904d62cca146c1eb01aa03445b541eb8bfa057e146878d051a365c207813901a203540af8a9d04c629f4292865d108607da0afc28d1b2e103c09c80d101aa07ac1738313182a131c0af43139bfe1e2429289b11f9620047d891a91859057e63a8dff01aa0a346cb80d1182a04e40af88030f3a103c0f582e70fbe20047d885d5190e19dc1898169022a0dac23990c086d737fc06a828d1b2e034460a813902be200c3ce8dcd09390c4e32c8bfb16720a7c239908c85cf04e433080d501a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f44e545659e823bac1528f62886b15942fc85c708690d6e32b835a962b11e40174b139b2246ca57ec5d9247d2bd62fb892495df1764123466f8a3e0e2425445e38bc600ba16dc66f05b52bae33986c2838714f40e1410d88fe19ec08684be91fb148447e4ae3a0ee146426c805309512b0e2f98590958302f4060850a957714842574ab98d5a0632554cf5f0b323cca548c8f713fd1276320849c950b16640084a7f8b3209b43f64a7d8cee06fc213802e8bdb112c2f64a7b806e0d1c205913714f3029c0374a738d86184a535c6cd109e1b0a3f5c44b03b20d143f549ad935a1892533cf4b0266049c7734a618172040252dc1970385295e39a90a3116523560cc88d490af146442b4a25889e48ca510ca15143b0c1452049e1805a00ac4f049fd832e3b4a4f0c28f1021276e0908e9c93a73cdc1528f5e93a31dac38249cf8162325a4ddc56b0b9e162a3c6c0c30f1925de02380f692c311541ab83108023357c1ce80110fd3005c3f4495b8ad647124a4c0bb023124ae0da811a925304340aa49278cbe2dda490c3051461247e23f84db0971015602a8208923b19b461d42e585ca080c14d86430c9a1a44353858a90cb01dc432491b81e6403a489c91312c2131c4ad491794ce2a44264896a922713342658a5e8f6f14bc0b190630f6d244630085c720e923e630088f891ff187c3de857a91fb3eac254481b8f32206a47dc20312bd23e66ee87cd233923de8dd90b71bb923be166900e91d7106c23848e98b42165c7ba48e388a212e200cc76300311f9601980b7015a058c3f2806c91bf101c8bd46d5834e1b5246cc44919e522ce22188ab86920e52444c40b1a2d220629d819d0d3d1c560198714820b069c082484989320db240fc51323091ee619a86c28d1b0dfc85646698bc21d42332cf3d054a3d822a1cb5325ad1506033806523610e36440830910910c5e1828160837b3ba476e8e8883770e34455890f1166237c1c688ab11121a3432386690cfe196c02b881f10561a14332850d101617dc13887b90a8615040dd81bd0882093c89488d905460c1418b48d980ce01948d8867c9167237c1c688ab111219a446c88b305d201940318ee91e7e0a9447148d991b20c2c471c665121d237e1c686690c8e19042629173099a20ac2908d9c91b3019403191b491571a341c688aa918f0664462d11112012226346838d11562222457c52101d24ac2455c6cd0ce20c14463832322da1b12444c68d071a22241c688850c823792444c305118d21de45e845f115d1a361c688808d1321dc4a64669871a24341c6864105e6009c00d80250d1a19a443d8689110a145c2368d8b11121074305488980ce01841ee841925ad2216323890f0a4a23f243bc45f11c50e361c684db1cbd0e361c68e5e8f370ba40aa438d8ce619dc33d866d0cb621dc4a188a1117e09d4323895111f2019c03280230036139c41c80f722860e346cb8918871b034c292836908ea3b1c767838d0f3521de26286730cee19ec32d86430c8e222443e88a711221a1443b8d97110a14944bb48778d0a20047d888a710e621dc18791bb1139222633d865b111222c42738825242622d41828d971155222632d84c50c8e1a1433b88c51112236448b84e710061e7447b8369106d23666cb830511b1231647784e71062484c48983051b2e2342444c65b098a191c34288011f6219cc2e3888911f618048f490750a4a23146cb88e89113196c339830509ce20b446f883b1b2e484c48d482d8b8e2482323c949125223fc323891f124e171c4168673124224aa416c949125223fc4dd847f11d6191c48f865f123a22242438911242620b4031806105d2139c0e78154923b2474321891d0c9e26ee47f806700c6130a48ec9491252249c323891f0b8e197c34188030f9a407c5f9891d03de37724dac67300ce018c24384c2930f19ec4c3464791fe17648a78646935b39ac3414987859e44aa4bfc06500c6193431f82c692bf09f45f94955879612ba4a5c5e11f51252647f894789ca397a165c06700ca018c33c87c90c9a0b2a491c6792255248630091de91eb0e0c84748f3887a4452452c6cd24c50a9e2ec82a6911f1b4c447489b8be6374244cc51112890fbe28b83ee912b144c6fa487f817637e238cc5191b2510c60568718885f10c4357842e8fd716843f5910c8e871d0c37a806d000e0842437c127222a3f943e78015000a3512432c3a909ce0f8242fc6cb0a22155242bc4eb0aa521566a186c490a7162495c909490a30a0c14e484f86520292421c289050e19e4890856b054e425495e852a907f3b2c74381231dcd204e40990a6906b028c30b481d82220b1a40cc44509fe39ea2f1c52b0bc5041e08382c6900b190432180cc8ff315b41be85888fe7062c718814e8fcf193431f82c48fcb418c37845af8b5e19423f1c1d31a8d1f2633c85ba8f8f120424281768f6706ac0bb47b18326063c05e8e528f57014c07b47a9a59631423c5c48906c117be33d878a840f081c2f747a1899a2f6a3c8c67723b50fbe0b783ee8f1b06c408b4781807a338a3b9c27f05391d560d880c302291d2e1a086c9836605da0dbcc51036e31ca04ec2f3031e064c36480bd218e014c04e872d86a200ba376c309060a28e236cc307060a286236ac0b502011b3e26389908d9300b4014869b02ee413c0518da50139) (ReplayFast.packedGroup 6 0x3a540d681ab035e3a447498e9f054a004c392831b1fca001c37a80708027183c74c801302e602b474a81ad1d2206bc74f899d0d723a8a4cec2a50b3229fc00b8cec82e7004c3078e99032a05cc751859900221d7e1368e9f0b96313c37bd0471201172e0d781b51d2a049c74844178c1e3a6420b8eaa82e705cc752807f0c1e3a647558013077230ac20bc9010dde433c8389031189e3a7a0b9c60f1d32004c0ca83b9076230ac7508901006e1bbc37886f702ba1b943af81e11d5e08541338e9b02e6350a10acc2b0c1e3a6402e819520da01ec74981b1036608520f0c26f169505ce1d4859307623a841dc8ea9247a2fd4202846f082e1a2c0b981e1133a172c925837082e713ec0ca825d05de05cc749850b02ce193c05c82ff036a3a42009c0911d56112475180130dde240435cc3b91855085635c8e9e802741940ae90710136183c74c8c590b2642c410882151d36075c0098c5f1d220a9474f81af0f9e3a5262fc195014606c47498eab088a3a941ab825d08060bbc6814c59a0e2316474f8c511d5531660d781b503663a547488e490f9d3146048809b0c1e3a640ca80a3088a3a941ab896107721ae40d89032989f06540da81b31d2239240804725835a06ac74887251d251fde0d781b503663a543fb8e90989302bc21f9028988f1c843b1839a988b30ac61dcbdb1cd930ae7548e61026606b474a4c27806a1134814423184623ab23fbc7f71d25183e1148e9c8a5309bc21c845108aa183c7558ea71d4a02bc3a2852908cd30960579028984311641884c1f836a047260ec5991a9d30661178e9c982f0f047514c1584823a7246fc34711bd085e1e08ea8801f069402d82a5001e42a486490d70026085a007c00d001e3d122f3c0c50bcd303674e832f1d3d302608f8127022a3a42602c0610149300e03e826921512fbe21f8eaa97db204471d4beb873a16647564be788923aaa5efc33b1d392f76057806e97b708fc74e42b5856a3a723c1c3490fae1e0c8518e32972b01f48a54a25802e44322f6c26f0bd9105620a8a24972311347554b4b8b2e2e445a54b9383463aaa5c8c003001e34aa3a2c07f0876399235cce911cc21d12118c2311d39050e35c8e950286030c74981a106623a7a35cc1971d260ba43aa44fd8d72197427e4b878996133460e4b839e1e39d40958ed497032ac454984c714d12dfe05690cc922f244c48b498b9316263a25ec67b0979182628b860896ef148c2164b67a27a3a025afc3451c652d2e1378e64968b02bc685474f8e9e1192595c01507292c9676b8f151e052c461c18fc896030ea493443af8da20eba57dc0311a2a29e257cc6430c9a16d24ffc64d0b1926ce3219196933b3a5c2bc8ea085b7178416d48b18be61622450d2bb217121ce2738df08f97115c30c47998c6e18cc1d49248892b17144f7439384f62cbc2e38b32848b195c32c88b1104a034c439421383b2084a11dd0610f4908e60b8924e82a3054426286ad0caa18cc3528639168a08e424c84950476034c12284c7072627044eb84b916be153a1c9c23902a22d1424c84950476034c12284c7098a1ab43528393137e20ac3bec5530a9e072c7db4393898a1ab431986a50c7212e45928b5f0a9e2ddc4ec42458476131432989c9048a2c944f889fb060a2674329865513d215742bd87cb0efa131431986a50c7212e41c9915124de27fc9208b668b4701c4189cd151165091632984c513922dd44ef423b898a195431986530cb218e48cf823b11422c4459a8b2b164a0c4c5a38b3d1696157433186010af61f2c3be8b830b4508ee32c84c50caa132c4ba8b8112f508e65a28151098a195432986570cb22e4411c897315e62c0457c84cd15ee0c4c5928b0315fe1e6457d4239968a054426286550ca6195c11c89ab136226e45928b77136508e63298b870cae13140a886330c7204c42668c1116fe054411d8d0904720a546eb423b848a08ec14a8ce8970f13145c38657180e2c9460f81510cae195460e855d0ca6309432f91be9723195c59388e48f3315743cc8fd896ef0a5449343138d5a1ffc189910b16ee438a5c3c4c50d5a1a946be479990121e64319863922a22e0e1c984b8970319643298983164a436c4be4b7f9c4633c41e184b896fb34540384b7b8a6e11c25bccfd711652d7e1d883bb1c7d2d7605588b30812412a58dc0af209124368b9890c82a313140a886550ca619645a28b2516ba2de45af8b1a96f31954329865716c12dde3198639035a12f25bac6ad0d4a2dd40e590f096eb1ab4352855296bb195459c84cb16ba278c5b8c5c713cd2da660f84cd13652d7e5af8b350b862d1a5b2c98303e627a25b1c4c7099627625aecb390b9217145ae49dd898e132c4ee4b61985e31042e18c3696bf19543298b1b01a627ec2e189e896bb132c4f74b4580ee033c2628b4385d2073c0ab4b4183a2154a59cc6550cae2ce42e385c918512ce632a8657166330b42e28c34964f18cc31c806300ce12fa592c6330c72496a0a8c4c5019e194c32b865902a22c4460880d3139201dc0e78b2682a3033c59284cb098a1ab432a8b3100ee2ce40ab815105b20a2a59cc655164a132c59884c7167217240e8924a9673074462d4b31938217244e34b279572055c0a882d91c612c9632a8657181217246074b1f874a12e258dc6530cb227c40698b3c88fb)) (q (ReplayFast.packedGroup 6 0x168402e8e91020a033610780cc820b0174748809b1d323a740d08ea30896067c049807b00b61c3c81e85a10466443c74b40cd83423a8c02e8e910166008c001820d014a3a9c2278eab0faa3a9204dc1a11d46017474880b3004600a400180cd013608347538e2b21c608842278eaf1d560a8c1168ea51d5a16543ea409b80f60174748819f0126016c066809b049e3f94059802904420a8c08240cd8462008c001816500ba06840ac85c1019a0ad42c9805d1d22067c03d81a11d46024c74e822f224a39b2066c80515f216d432580cc8343059c02e8e910342083e1528c0c813710e404d41a180ba3a4404980b3013610e422a84511d563a9475381a700fe083486441678c1e3a620a1c2a5041d0176011800300ba029204ac16709f6100a02ec0951d3208540a18e9b0872068474f805d01863a4c03d8093042e3a8c22a84591d563a9475781a309fe1ccc2f287110dde092c1084217812a3a6410a81431d3610e402e80c31d2601ec04980b3042e3abc22b8eab1d4a068c127872b05ea441a10bc43901863a4c04985a117262e5210ac1a11d3e2f6c73680ad03c1050e0d08e9f042a3a741598142842b10e404a8e9900ba030c749807b0126093c38790a90e5640f485182171d5e085422a8ea30b42289421c839c842b030c749807b012610e404a8e9900ba093c39580b300520852108c43907e20d241a38ea31d420edc1d98e6d0422240210bc0b30052115c10aceab042e3a920d0c0c31d26031405980290616094c0d0872b0636115c10a8eaa8637030c749802b018a031c0d0872b061602cc0148eab06360856752910705ee085218dc40307fa145428541a184a60ad40618e930342025474c805d00f6024c011800302ca093a15ac0230006083405284531d4d094e0618e9303420c2c06280b3004600a40018eaf04a608340528ea708a2113c7518eab1d4a13fc15a87850fae085610a8e9a856b08347538eab089e3a9427f872b02c5094e75780c31d26068404a8e9900ba01ec04982b51722093c85487492146094c18d8ea30b421fa41ce431b81863a4c0d08023000612d47558ea90d6a14d429984fb09fe3a9c75288450981094e0618e9300f6024c0d080951d3201745c8871104963aac12985a10b2e3a8c756896107763a941da8ea709fe43f475042b59d5e164c129c0c31d26068418580951d32017406280930052085474d81dd05ee0ad412985e51d4a2e540158023000610e422083fd108a3a9a15ac07b012602cc3a690b30e5644640b3844b088e13ec7518bf51d49085617f825c812b0ad406380c5005234446878221012a3a8c2d585b30ca102566878d11018e03140148221012a3abc2c980c31d26024c04d831b1726085218dc44b016600a41068ea7089e08b47528eab1d5a0d2427f839d0f061dd474d9063042f441c177825c842b343c6888095183239b4757844b0b2601ec8924105820a3aaa049c60f0125026e0118003014902562d485ae8127000c6948e9904ce3a6c014825d04de3abc22b8ea508b23a8c1a48eab0046099c74d826d1d3e026c04a8093016600ac00e82ef24560bec74991070e52428c5fd8e9703b21b6c01a8e6d04862faa108cea90266078674e83311d2907162cb826f04221d1c3b887650a5105ce0938199000a01aa009c0ad026601b2007c74720ca1d8c377839d001201c2006c243259d000e0098ea717de004c753820d042a3a540018e6d001a3a7c0da81b31d223924755800f02e632147544173800639b40b98c16801f05cc7518129042d00360098ea7041a07840018e6d001a085474a81731d46183c74c805d032a09b412787371d5614f40e283c1188900360098ea7041a183c74c807b01263a4c0d881b31d22003c74f4003842a3a540098ea7041a183c74c831b00f6000c0068e93036206cc7488e9f024e205469c431b80263a9c10681e10c1e3a640ca875f1cc908560098ea7041a07843078e99032a2f6c0d581af1cda3a4c85f8e9e841b02bc61d41e1987607843078e9904da083474f85cb0dee1fda0f0c59303c230ac20b8003042907860b98ea30c1e3a640ca83bf07663ab475081e1006e3abc814807f1b2a3a920b9c60f1d3205cc74881b51d3e09b40098ea7035a3a54058831b1cda10f436b85a11d5e004c75381731d2206b474a80b1087a06c4749807b032a183c74c805d036a3a7c136877f0f263aac29e831b1cda118c202824f0e92028c2c986190d6614c427d84ff1d4a40a41fd80371d410c6e0098ea7087a05cc74881b11d2601ec0ca860f1d3201740d68e95016206d474f826d049e1d2485490a31d56028c18d8ea90a660e6c72d86b30b261864757431b87ae0f347568bad1d4105ce0098ea702e63a5421e80b110de30ea0b9c0131d4e10f43078e9917b606ac0d78e6d1d263a7c057831c802730ec0098ead02e63a7c0d781b50366172c74a8e911c923aac05683c71d4200dc40a916282e70c6c0b98e91035a3a540568eab00263ab40ca86b9038a14ec1e88ea88d730c6c0b98e91035a3a5405681b11d2601ec755860f1d3209b402e81950e621cdc3bf87430892164c6288ea28637004c18d8eac82e7004c756817306370f4461541738c1e3a64152826d00263ab418d87251d2a02b4692817286371c7c81e860f1d320a940098ead230e05ce11b8e968027183c74c8173015a) (q (ReplayFast.packedGroup 6 0x2c1a5b7c30514652da6646852519512d8e28b818b01aa05da5add20506592d2e62381008bdf3eac25745e38bde178a106c21504192c966548ccd1992331470c8c8c962b126411d474d8d361944247c48f091a00ba2a9c6cb1a36154c3a6854e9627197c2fc8792886b197c21a44958c3a279c24a89fa961b115c1fe4087912e355c043480780f6201a17ec32305f92ac60308047162923a67c688e91e812a6e54d8aad156223dc5514b0999aa336c2e18ccc95c72a8c55685c315351fa63f4818a95af062c0c985170d9129fe7f387f494f300cc056812d00d91fa6889881a8e8b3e1c7948f710fd23cf23a1c7450e85127e679803716f90c6e1b3849f063516de321864d0b6d226e337864b1135298610c82469487139c494494f898e417a49bc3450a61230603280631182253c4a889370b922c922d5c3450b55289623f8dfa9427136444c90768f43132c3d049ff84da09a479849db9e0e3c2473a8eff1e1a0d14021853093a306ec7cc49afa1d2142244cd22511312676321863b0c92193c8be48ff818a307a475cb09060a2e82076c6610cba2dca06ec0dd01da00ba198c2030661172e0cb85ca915700dc02e414384da050a3ccc5d90f311836014860c813b1a7404e43338aee0cca09cc577027107de27581f6912f10f4679428b8cee0a2a008c1ad0021137e0188a78821b137c08644278cee109a437c44f11d5214e09286d4895b136c25645bd8d9616f241fc47f15c5206e0d8902e85cb177417245e9851217a2306c01d0c192056262916e900b00745ad46318cb218c21f4c65d07d11fee14392cc8fef014480447f5833e29823f6c445080e14f487e82630fb11fa60ec910d0e8e1d8c72d47e588960e6a3b0c12919091cbe137872e8d6b19048c9451b83521ad43b0429181e20384148442d8a3617cc237838108591f5e1b384c716251f562fb88928f7f1b346c783f08f071e0c340475f8d3635c23a4c75f0e910ebe2ee83ae8f4b087c0f644f389e621ea1d5c5df07551e4e7ea86828a0711d482f85030f0b033c5b7475f8da61d7a223c5df088d1e0e40486e90c491dfe8d787b08efb11fc25c476583a242d23afc75f09c22c323afc8970a3a1df23a6c45320351ca63948dfa8e93284c18380d515ad1d163a28cd10c0a335a3a2c5fb0c02333a3a1ccd519b617e466c47338c5a0452397c44b0b421fb20eec60103b91cae28f84a88e53153c7e985528b4b18048dd881b0b491c962ee8fa88e3f3c0476d81271cf11c56370814e849f0c9c127456784fa159a388c2d5064e45e2387c0e710e51c0607381568def0c14521427784ee1fea379c43d08c91b6e01e836d13a2021236bcf1d1e420a9476c46b981e2129c953460f887a21ba2f2c12f17a9172e09687e484d71b4413545bd8ce212f630886be888f0e045614111897a426c0888fe2828b111c0a245b58da643622d9c2d52099026626887a50f4e418439a8395013202440e0423b889214ec1ca823b09a116be33886c28b5701ec0ed92fb19f9017602e88808b5302dc38a456984da309229ac4451cad14ce05184708a632f7421e91308a53063c025818c89ef014402681908993352445944518182485220bc2e309ed100e6d8858c87e3117c30f43ed89ce40d21d5c853257236c484a8ba88663407c2ef89fe863b41bc2c6431b86ce15ea17ac56b0ba215a2178c31f03c10b2e1d482b5843a46c209ac687026a1c8c405428b8ae20eac2da42538752447a127c27d12be092e1668bce842b085426584cd180d08c603286f2845f2d8c5b44215842a317210bc46f1fb908562648c1084273b9476481231d0908465d18305161d083610689c8841f20fc1078ec1026239c2107c12b024a39ba106c20d1bc626ba106c4c7135507863698de683bb170c2ae88fe838b299c5c140d181a219dc62a8643203e1efa068c0d10cee29b2068c677060e03445cf41a1860e2b420b3c28b029d002621f80ab081213fc0b1872f0e56092c38083ed001202120a2c3471c990416056886e819b107c856409b83322dfa049c03717b900460a28116800704140b380110006165c2cc8eaf0e0e3a8a008c0cd00c601947488e990022024c10788b8812703345ed8e6d00ca3a6404d82a301263a5c1198e9c8127084c01a87f480233a74066832f17b639b40328e9900c6026c74885c10022000c74f82cb034a16f46048092819b059c0d08eaf000602941378bdb1cda000c21c80cd0dae3a8c17884551d4e3aac752861d0e8a07140d181a903ba3a4c74f8e9b05f6401c0ec8e96819b2f6c06641a197b639b400190e31d4e0294106843908b2115c7518ea51d56356c03f877b21461d8c81e86f91aa600d474b82231d322f6c7368011000640c460e89011d3e0a8c60481e082eb115c6024165887a2eaa082cc151d590336736809b815a024e5ef8e9480bb1cd48678012802306847518be71d56059c0d08ea301363abc2d0805d1d2203340d08ea301363abc2d0805d1d22069c04980108137017474881a7012602cc15a809b219205941528e95066a3a7a04dc09b1d2600ac014807d00fe3a6c0828ea482cb0ad402e8e91034e024c0598e3d024e276c11f8e6c820b115c12e81750805026e04d8eaf0046000c15a80a501363abc02e8e91033e01ec0d08ea300b6024c21c84570e223a943b188aa81370684751809b1d32) (ReplayFast.packedGroup 6 0x5860128ec3127e009402b806f078e0bcc013801b05ba23bc6bc82a11d860e4411b852322d61f242158cfe804b015c1e388e500ce0194031833b066a074c16080251af20a8414e877303de08dc4d9836522da131427c86c701fb03ec41d892d171a22dc71688ba81f722fc46d88f7061e2542012c1d30c8e018c19a806506760b0403780a100ce01841c681bb004a177c1c0847107c2131449f821310ee130c239868900de0d8c1e38fad10061e7424d8847061221f2012c33b00de0194030801b004a082412383cb10c1015e037806500c2006c01286590caa082402b833b048e0e341e58b2680af006c32c80250caa082403783c7004e0e44472806500c2015c1978ec3048e20e4410882f1046176419981f31199015e03786ad0326033432c88e500ca018c030922700ae03ec07e8915106103f66998dad054a091207dc01b0cb2009432a820900ca01840b0406f878e2394179806700ca0184011801b00de0b74120833b065e0b4c11980f707ba0f7c22e84c501f64b5c2918ac322d61b5c5d3841b067a015c07e82a502c3368c6758dc7006a235207ec06f06760cbc00d88e5078e008c16e80f700c2019c12083dd01f64b5c8b5841b0a460bcc5d3833d00ae36b469f916119e9015e033806500c6018402b8d731aaa34bc6b78cdf1ace01fc22180ad006604b40cd906d04da357207dc06100ce01bc12083dd003623941e3802305ba03dc237892680df019c032806300c200942a184bf0b7e1ad411b80fb1dc63b6c7388eeb1dc20d142cc803704ae3b7c858874720ca1d8c377839d012201ba07dc06700c2150c25f85bf0d6a08dc1ef84c507ba117419880a100ca10647458e811d0639e42cc834501f61b5c39788d11246186474640fb80c2019473c80671d06009415280fb01fa0e6473f87750ef6418c81e90b11cfa095471782ef02c239ca20cc06700c2150c25f85bf0d6a08dc1ee865905e6019403181230aca1c7c79b8f351d8a0cd419f81d3030600dc70892d71d6a106405384c91e7115962df85430662018403384bf0d6a08dc1ee845d07be131409387830dae03ec0328063004a0a9441281e10aca274c7ae8aa9068a00dc06a839904aa1dd48af8f4e904b150c25f85bf0d6a08dc012833516ce44bc7898037068a16641cc877522be095c7824783846e0194031922711a2248c185833511ee24b478946d7917e22dc45e85c923291ad6032806300c20094150870d1db23c7473b8255024e3c7c77f833502f23c8436b82511de516fe2a188e500ce018441c883712661ef42df8661046e0f741ef845d098a1e0a2dfc3c711ca20e441288d112fe261c41585be897f150c0f78bf3078e12fc472885b0d6a13e242dc06500c207bc12384bf07a2223a25fc54303de2fcc32786430f7a209c0328061048e17641508659078e0bcc033806307b612fc0e28335067e074c0c281791c2245c48b684190d82143c44291351e923e443f58fa6904f0f1c033806300c2131425f81c503a624323dec70d11ca208418388268a8724fc3de85430bbe176411b85c1098a006c47283c7004603dc03280631d860cd40e982c10376219c43588b90d022024374885b113a223444891f30c021ee4453486780c6019400d88e5078e008c07b8ec3066a0b0436b8867117d150e00d88e5078e008c07b806500c200941238209127e3b0c19f81d30a8524fe472883190420c2441147bd803623941e3802301ee019c031806107b60f7c107845d0b8217642ef8837104220bc41188310c4a07cc3de8ddc878f14841e38fc9127e2f3c1c6493f878e019c03082dd04822f6c1ef43c7878e0b745ed82d713a10f1e1bf83830a420194030801b004a24fc5ed8209048e0f1c6fb89d0927f006c04585210142019c032806300c203cc47782a1053a064c3f1823713660cd432384710f92084c43b8689107708dc0328063125a15923e4c8e5107224cc5cf88248b7f0194031922706162394033883b0cf216fc3e485f70b82462247bc94d126a254447b89429267239441b82dd00ca01842e085c9048e080c4174423868a0db21b2c2f300ce01841f083df06ca108c69a48e591ca2faa496c203127e24cc496893f8b8a172449f4933840624ca0efc65d03bd1ee636687b8924f022c3f148e585be239245cc6610cbe176445c48cd860a2332433c8bd116e249c45c48619cbe0e3242dc30910ce216c5898860859b25fc166483b907220dc41d91f510612f7e77f8f2b0a7a3c9a35ac06700c64532166c2f300ca018c16686b50c61140e2928502922b049c0908cdc91cb018c03081cf17bd2346166911c9057239441542fd84fe0bf2289c5131229233646690f311a1301e21e839497f7171c58949d193a20e32496c5c712592fbe325864100ce01946da4beb80ce018c8cd838c97cf411c3fa4bdf81ce053a5eec19d03812f6e26d838c8ccb1994773457f84fe15fa472c4cb11c92f3e0798abb0c9e0a725b3c06300c22d9a5d6c4e507192eae22e89ac924f171c4934ba98cc21e4a5cfc06500c615925cac5f90c3d2e4e2ae85c30af524ee34088030f9a38b4701893a8e2b38c438a451f8be60e2428f901c8197032c97a44b18a4212c25c8c6550d3a3dec8ee4b838cae11e425187f68bff17fc5364b7f8056008c4778bf112bd04167c48f7508923dd47898f811dd604147454b73a392)))) (q (q (ReplayFast.packedGroup 6 0x9b6136856d0831213e1848b3e908f302c26589c2908b275c26389b087330dd41cc483b803a022a41ccaa5060e2f2a41bc1c90a2e05ac84f4831890e1822417c1c9068103d607a82c686331eac4bb83e2821f19e4162810f063120ae32b82450aa50ace28486ad0ca103d613e82b3022e02ec14e40e381ea038a148c5210c960a442554213850a084c17f48258cba14947f547d38b7e12ba167caf3099625d2165c3a70b7109ee3e9878905961f4c16785c90b8a32b4169882b13de20942668b39186a136c23f867b0b921714290891b1f9209ec1ba8385060a0e6470e8bc7206e181a412c2cb059e17142e48cad098e2a8409c88248473324c11c8bc690570b4c27380771252073405283a52421209e1ba802e85971f4c16990af059520961838bc68fa70b3c2e285c90fa631b2411c96107b91f4e16785c905a619e410e82a70fa61f6c108482198b613344e3478989c20b5a071c0e3005d155e16981d509ea01dc0aa8109049e155a083c289020d0b3e3c482ce8f3313d416b478985a61e0e0f0857f864a0b66127888e859f0b6465385c7194a0b3c59187db060a2ed216cc79905b223bc0798c2d215e332c35b8bc1063e1e242bf8c8a8d6f0c1c54c42cf8cf20b4413e85c111de2dfc167895f043a0b3416182c7084e1ada16cc79916661e0c65f865f05b2279c26688210cf60b4c4118c2d1672148423f84db1f9238741c2837507320c1481b86071781208e1829213178208e464548218f32319216cc07705b21e640e78a4318c9205603b80e909e22d0a3c1c79916661f6c3c147f78c2202923ccc7990b8e23bc4af82cd054e2a5418387a381aa2ef23ccc7f70b8e1e8c85782d3102a0b2e2e0821d084e19e43cc87b307520b2c322864d0ae6185c22988f11fc201d4123856507b920563fb88ea901f2b4c1838a0e8a1b1974292850c8fef0c7c88b85c705a642bc3ed8cc1190e197429287f713c61334286c50d0c3a3faa3fbc2851b4231823edc31f05a649323e9c27d11de0cf405d82c68f930e9c30b47bd8bd21af23d9c21d24b10cf619e895e8f472cbc1828bbc8f070c145e0477b875204323a6c6af09510c0e24483028e5311fc28c87288e8f0d8c397c4d914491ca683b84d90e511cb653986c08e0702bc6a946d78dae1c0c20484071d6d1c0e7b2840d1d711b5e75d8f7908163d9a363c1270332339a35cc6c902ee1ad605186938c2a1b1225ec6730979018603081908d131b245754647980a091a314c52109da2d0200dc01b170517be00d85ee8c4f006c8dc45fd80361d32247c01b091d178e00d85e28bcf006c5c845bf80361fda06ec01b01b90a4600d82908b7b006c35c44038036100a228c01b08a1167600d90e48607006c1814111803604422b3c01b2109159600d8bec8ac7006c8714553803617f22a1c01b1b61150600d8a6a8a57006c47e4505803629f225fc01b109d0eae00d83aa838f006c0e3449b80361cb2103c01b040d106600d8566878f006c67d4399803614121c6c01b0ac50d9600d852a86bb006c422433d80360d72179c01b25b90bbe00d909485cb006c80d42e18036369a166c01b17e109b600d8fcc814b006c052424f80363eda017c01b005d091600d8faa84271e34162409f8b92027a0efc01b0ce216f453541db86ce1f5c31386290fa615ea0ddd28923650586265809e81fb17dc80840fb8cea093a050c01b0d9648242de85f7240e439204fd28923d901be22e888e80cf006c2a98e3880cb00dc0568e4280c71a9c86a40618f66064a01dc03b04c2076c04187030fb5009e00d80ef0b39009605d81168047179c08b401b8036008c013801a8047251c01280230da20a6c32190868047006c175801b0da21a4c0f78023175a0184469890e80c3006c36886930bae2414172890b1206015e2e188f8804f2eb443d402580360b841c6402390f6006e03180610046006c47283c7004a03dc16e80fd004e13140e28814804f02842a080fd02c207bc00d83c700ae2394011802501ee0b740328063004e489c97481e10d9a06ec033857f01f6077c496893a80cf006c47283c70046009407b82dd02c208dc0328063244e1f2407e806f00c207141e2912703c2191c97486cd0142150402b81bd0a7a23042928919107622d2013c06f00360f1c01380570722148c17988e5004a451467f8425111e01840338161046e01bc00d83c7004e015c1c8852305e62394012914519fe10941f0880f01fa416c01180f705ba027c06a84f902ee0b344da832c814303f40b0806f00360f1c01380570722148c4728025228a0bcc04f80230426028467f80d5101e107482d916d02ee2fbc23640a181fa058405092e90d9a185a109c06f00360f1c013805724420e420ddc063003623941e38023004a03dc16e80fd00c2015c41781c511da24d4067806f06c6191c27c91d7059a1e8c82988b681fb058411b83c700ae23940129145066a0cfc0e9836509f22bac0b08237078e2394012914500ae0d94262801b03a6035401180f705ba01940318335244e07bc05086170a8203f20b0c06f00360f1c4728023004a03dc16e806700ca01845f982470f7a193c32185d90796209c8b6874480af006c47283c70046009407b82dd00ca018410185df048d009604f80230036009402b808b0fc62d8c0c9405782c2009402b806f05e6148c8b5842b0679) (ReplayFast.packedGroup 6 0x193c32180c9017e03140ff86af228207bc860820d08e90a56010837706621a2c306836303e203541f780e3117219842b586550b82093418091410d421e442398309060a0a54154430180420cc42b5868b03e20ddc306824d06c603541f780e3117219840f7830108eb11cc184830505530aa44ab447381aa0fbc07188b90cc21bac8b38b0487df0fbc5038417860e2b2a1f7c30916dd0c062e0822304a5093606a80210caa19fc106891709160c1c1848905246e2b720f8c021126a15ac198865501c617041c188a70a4223d4476848323a6223406a86a1098a07bc0fe88b9048a17bc33080cf01c21a141478803100219443ac8fb10ce2485c36c8749127a0c3c566402183e21e640f8824d00421e2413b893307de3192171c24f216909362e481f10f1209345b5427789d60b5a126c02103e307c412680e301aa22f2126c1f101c6172406a8b51060e289a0f8c0e303e20934446807701ce0b8c20b8201039e1c3c12dc1670a461b9a126c25b03e2093435c888c849b093435c81f183e209dc18085c508e603545e344738b8a0c1c550430184ee1adc06a8bc084ef07c412dc7a30b8e17241838a9483e307c412d827710420c041f7c139042109de18081f104b60ea433b88ed10ee04e43308277060a2e6c45a899a84ef1984342880301c61d2456c8aff0abe09dc23a83ef16390c060f8825b194e279c5998fcb060a200c3ce8c65178213344768c2d25420da42398de51915096e0f8824d8b92089606a851a83e3038c33f88fb05ba089427c80d503e20c042e4880f005a096c7a98c711746093453a430181c6089416e880f005a096c7a98c6314de09345d0422585ba203c1d1802b0cee08942448301106b20d496a4821904217240fa47f38ce248141f6d0550c2212fa0fac1f518a9059e17481cf02cd0c0682a832925a90086369921f0041071e03b84e710ca094c1d4830108a6086c1f681c702ae0bba373c1cf01161fca35cc4170b8237fc171880f0746088c4d94529917e2992010c51d05ba074c0f0880f005600842fa808b1bd6413c0c745018dce14740e98b53003a08141c385290b1a18fc280872d06461ae2373c51d0caa1b9c0e98b53124e03dc05e90a09277022c3d847c18c9a0a0414182ef0f810cc66bc901f066203bc49d494d911e0f1416b4947823624ac0d68340928731942e28c6c927f463c0da879a92770ddc1c640eb840203aa497c4f5125d24d610282f49267303c26589c6883317cc20c492d957a131c55b4929898e2c1a491c45316b5247e30a87fe923717ec660415782ae02ec0aa41f19f5e17240f84919a5a2315248ac3bd24f9243e5468a88921b17144e0490b8cbe2392482c309060e1d245648acb159e4a7c56849039896149462b48fd92ca133454548fb85ba23c247cc995060e258a47bcc39098e32c2422cb87108923c60798bcf053a0e141ba838c8db31b6470248b991720c1c1828a0091db19dc1d4891e901f0a2c10081fb11d50fbe418848707de4b52380c07705c61c02387c2e30e1d0a7e32784b885170a6c15080ef071908962e08677075206fc40785b9044a17041458af9004e0a7a475c027071a0a72407c5c105162be4013829c8a37219c407444d889a146a129c67704a523963308b6c8a3f0e2428f45018c7e140246dc305061228f241fc89d116d1c5617487148bcf15ac33b847f09b220fc512837d0bcd103e2078a2a91a321f41848a1c919b2a3c1838bb88e2b148480180e9039e064c38a818c90fb21f450a48c1861228ba45fc307173522f6515830716ad22ee41a832c852b0a548ec48b995660c2450d48b581a6132c342862f100615e43ce8f9a91232a641838bc090cf0c141848a3a8fa7074c06a45018c9626bc71c40e3a15e038a1c7c501223d01360268051032509ee1be838e84730e2445840e384f608e43e9838301c6224443385c71169229e1c1851909d6120a433c27b04720e0c07187d30ba9038e10180e28fa708e413d87d30b8e0e0c4488521090613ac44e44838b820c7424184a88fa7219c13c451f8a4217042f9851f158603843e94867847209ec23f838320f2219a242c4eb20f20c74241c483090a1fe2415c521162108e613d88fb1056171c11c88a7116b22dc508830705a60bc456a482b84f623ec11c85d5942a0c1c1c58ad8847308e42e3882b114e155e1848a708553034c265862e847320ac154827b0b82155c45388b509960c2418292130baa08e245ac82b181d229e13d88918b8219e410e8893179a447a2abc30910ce155c4b44885898a0b5a415c7891055175632f868510023ec440187df0f3a034c7cd862f06c607bc2c6864d155e2a9c2ea8a40905709ec41588910406229c44285c7116d229e13d882b114e219a448c27b105622442e388b512be22de508830701aa2b5245ac27b10562244453c5c7113b0c2418280d5147922464af888d90ce221650a80d510fb0c1c56c487793ba308c26689b690d72bb43a483e71639219e184830501aa2902430ccad23c6334a415c5c116011fe610281fd005d18be34288030f3a1d6431782968e9b03043d5431d8b1a1644325874c81c717042c6831d0ada15bc071438f8ad60e3c41547d38b821fe432a85890c96191431f87d282130b5419281090581217623e8f8290b70edc113911e8cdf3a1c765812d1e1d10661c4885d0cdd)) (q (ReplayFast.packedGroup 6 0x2ac54240c986a20fcc06441eb91f60b7414d80ef0cb20a8432486430c9a0a0455882ab048642240f584f9041a3e14010859c83d723ec16e829b01de196415086490c861934140895f15620aac115824300ea01a484485690506193c067870d074215b426283d3079a0d841f285bd0c8e072441887c10a4614cc0f5802116120ab459285c3195e325470c8cce83d70fb40f545338d4e10843a5905a87db0fb407c84c287db0604405872310061e74351813707da0de48ff883887db259c18389988193258406442ab87461c0214fc3a109850a2e5e48307154503be16e829b0c8642244af82830c9e0a8438688fb05160fb43f985c101de0a3c27c820d053e25841da83bb073e150405281c9038a0aac2918b77085e1a9c3d9817f0682143c185847d10261e8c183899e855707240e2883710b90a7e47d82dd0536190c84480ef041a13e44af828f05420a0c386828105160fb43f985c10ad2193432780cf053e415419487b9038a0aac1b0836306e62724485868111f2200c6c888a1108e0c1c4c842ab86a2159c1ed429f8c86422410684f907da0884309874484e714cc2b340ef85ba257c150829b05061c34140825511f60a2c07783ed0fe6170432190890ad21934139864f019e0a7c1d0856d098a0f2c1559055171e2152155c3610b7a02940e482aa8b7b0fcc1fc87c0855702940ca883107fe130c29183e501f21d540c7842103d6060440486e910061e7415586a30c4216f4183896d06f2259a2dec9990bf2265a0f5c743164a0ab431087f10f3a07ac61e905f19350ab636f8aac85572e340c0880310122004405879d0dd21d6c39185bd0556276c09b82ad015a1a8c31086250bda11047928f5100fa104a351c865119a14a4183894f175d16f62de88bd060e18845aa86a316b10fb632190890c9e17641d18af907da13e41ef83e106e62226229847087db0fb441a4865955e2a3c5328dcf150521562a083a509850a7e32183d107760a7a428c3071785211e54f8a630636294a421c525037920863a18f8c901f116c05247ff865a09aa25cc4b909851fce14d82470502088225cc13f09711f06911802b08011ede3ff8453123d1e8e3d1896a8f67060c0e289c885bf116490240e7839e039c16f44bf897e21523d1c96712d2470c4b64791a49e0c7c3c3c78d05811d761fc80a481eb087407a474d88fa3e22380c243045626ca375cf3d02563b6a373c6e70b2e16647bb46e79e6e16547a14473815e240216fc2df08e60d02130cf1d1d6a0984798405793ea015c4f642c3927e0d0207ac27d0cf20b0c192827d0cf203d2239c29d08e6053a001c0330062000a365c6cb18b51b7e1838bd28d97306c63c405793ca015c4fc459d8e86167235cc5c30637157418d44858bbe0e0c24241eb8f9a1f7c85c86df03d51ade32f865d11ed0a4614892be8d4717ec3028b8a8d0b2adc55e81db156919f64948af2861f0c3c8e146518a322c42315c973098e25e2307c3f70a1d174e2e98e1c8c1b03c407085428bfb2bdc0dd8ae48ba70e5c1eb8e248b7b287c82f8a228b533fdc91b459d8c263e1a158c51d056115be2fc83f08adb190c14f83a10719100e05384028ad3177c3e045598d961552286c5d90f65019e339806683b7131c0ed45018a22284a0e1c0b103851326056860e84a71744129448389461d3223bc6730c5511d6015860c813b1a8c04e4473857223fa21bc4a10b79104e01a8568880700f4444438f83461eda198c03709910c0e09885a88013068c004430189c22dd20e1c19d03850be62ec8842840f081c14542a9839e1c0214ac0e704b50a3e4a48851023109362e991d283ff08347c241f180a60e420f6c07702cd071e2628559041903462ad864d0f0e15f2064c75d07b102fe183830915b1008605f8799017e0ba40108331039e01dc07185c101aa22342e3883f0d1624d40e386e701b60eac3538341214206cc3f9832c817f1704010833103da229c05f878901c61b4c064851d03a625340688b5303e21634326856f03fe08420f8c1d30a3a07c20f6c0d100420cc444640d1817e19fc2e08021066203443c480e3114e1b4c280867d03a6147406483ab0be225340f68171052a07f4147824c852b1b4c5a9858d0c9615b4447924308d9093632a81fd040a160c2fe41ed8b82008419880d1114e02fc3c480e30da6140433f867d019214740e985f1129a2d4c0f6841303fe193417c92e90b1907fe11081f1080601d4123832f24f107c6102893a83db008419880d10a3a229c0e985c101c602fc06485f10da61e2428085c7108e239436c81770146167422e868510121ba431185fb18d503263698b53003a0322068c5c7017e0084198883e817f008419881f101a202fc44640d1926a1a2c19880c901ee249a064c08b03a6147421b87e2817f07c401089350662195407185c10cfe03540f691d3211e07f435080bf005e0a3c1d1830309f20e3c1ef83d90ce2439c48a40bf8d5e008434580d1019202fc97a40d180560084345860d0d4203542b58655049a1e4406580d10ce21b645f481ff06120c142868a3683ff11dc3a440cb8d5e1a843288479019507b6010833101aa07c449a868b0ad617041bb81ff075603dc01787f90d5e086c12c81ed13660edc123833b25bd07fe010837706c60cc40f880d507de038c45c86610d16170433f860d052a) (q (ReplayFast.packedGroup 6 0x4de340880b0e4604da088cc4323a230fa081cb31188103ee110824681d727ec4f88a9113d103262e189fa804f009c07d802705ba03240f0832905b1039e2e18aa28193009c36680c900ee073c38780e681930b7406481fb040223ac16e80eb0c860a7401386730d9a032410188d30d32196447884f902060444194824a8223009c46980eb0ce60b7447884f9041a0a3c321829d0d9a032410186990cb217d43588185046a08dc0e28f8500422722075c2dd019207ec10088eb01d6009c16e9055065203240fd825705fa234c34c8659005623c427c8541073e248c11e83730aca42b414c833515ad03ae16e80c903f60804475802720aa0ca40754103868208d411b81b681d700ac1d0848925a9009e01382d101d503d63a18f8a81d7009c07582a881e7131c61840eb804e139c075807705ba0a5202bc1eb0d95009e16e80570cb2009c477829d0ee603d2013c2dd00ae1b4c01381e103a60c9417140278222080c0fd82dd00ae19640f0851d004e08dc11a80f302060f1c1f685b481e70e5c079416b834e3bea088c05705ba19645f9895f0e1a03d632480f38da607840e9851d06d60cb40d9818f214210a42aa405785ba015c14e8643211203244778201071a1dcc079828f01ea431447884f9041a05aa07ac2dd00ae23bc079828f053a190c84480c904020e3410188f109f2083408880f5073e05ae11a80a5041e05ac42e40f589f2088c07a41118c9a190c1d185d915f2037c26e8453044e0f8207ac237046a0f7c1078375041a19944c58f8481e70b7406481fb0406080402b88ef053a1dcc1c682830ada190c326864f01e6184c84484db098a0e8411082ab01ea0084373828a81eb08dc30988210302202437488030f9a2e341d081ef046e08d407a80610a460c6c3e086210f160d8c2c083f881eb0e8404583730f1621bc1ee40f3874220d457e40df8c9a190c6da40d19b92130a02bc05701920b7406f80d1063e040c111866681a303cc02b894b01a213e4106811101c60b7407a894b0b390446064805701e603444a584f9041a0442125c37306ba08f41cf80a482230b7411b8f8481a3015c064820103f603442288110847b0f6411e83da81a3131406481fb0402015c06f824b091a0c2c33d80f312960a64067820303de196406880e316120cf454d826b22021d0c2a284fd102e1f343ce82cd0dbd09ae3a1905681a303240fd820100ae037c125848d064a19ec079894b0532033c10181ef096e0344135864b053e15d2135c6590bc50346262830b0cb212d425992470c261514068835d101d0346068829b0e862a6c15683f281a3109c3408803101220043e6879d0dd23ec4068836104d512de11b82350e1112361d4850d043a17642dc85711fc2185a125c0570cf6032414c824a884f197432f8838855b4044428426b855a09ac70188610d750fce1f98bfe86c30d841fcc3f907ff17e448d43f9977e0c1c54b43618c3e409c5fb845f19550c6e01088cd0a5222443eb8e2d17f90b3629982cd1bba27a2166c5331bba32346549067185d0ab6616905f19150a6e6008cc919a20c6c620426b99a6380c665405781aa015a081c1690535015e06482cd11f6088c11b823504060b7432c8103051e015c43d820d0e163e140db81c510ba05ac1968665131e26342e4898882d7123428b816b0c1e20da0dbc1c9030a349c1f680a480af040c06482cd11f608dc16e84f92122190402b85170c121ffc052817907f2143a02bc2dd019208dc47d810309f2424431e8203200e1b4414782cd046a1964156842705ba032447d84f90406175c11a81ef0146072430c826b036606dc0f581bd00ae0d841ab854a86c30b7411b90910c7e18f432086d107fe148c1b9913f031e10841b043ff87fe152a156c2dd019208dc47d810309f2424431e86d1051e0b3411a82030cb20ab4213c32d014a38441f6c39f06630cc42fa42ad85ba0724150874c8207032416680df046e08d41d082ab02060f7c1f0837308e2028c28342ab90621d742a241038192080410180df04460b3411b842707420b7448e88fb046a0a64067865905560ab405190c502ee0cc404583ed0c2600842fa874302063842156c4c5123a109c1d080a50c32072401082ad0e862c2408184b706aa0f7422e86230fe21fbc3ce8fb10a66170c5b491e88a67325482f8c36896f12cc3738c9513e2210c65742ab81920b3411b820103f611441d082dd01be08d414c82030cb21c2415580a3218a05dc198808b07da17d470843ed8d520cfc0c7433186e60d741ee42ab898a032411b82dd123a088c21383a1046a080c0f78659014a18640e482ab0542130c32d8331055a1d0c4b589e9202227da198c18110061f3447c8e2d1c0627b2155c709098a0e8425b84b3102244042ad83dd08ba0aac0c087431e363e4c7478fa11f3a02b419842ab900620243e686e90afa189444842a19d163c4c0938eea85370c848c841eb83d60a042e192d118d10a064818c6e83d707ac2e18c5483d7240c65841b78d9606f44e340ef8f5231ea064c65905ba0a8414d86490c861934140895f01de2ac484482830c9e1c34121822b04aa0aac47d81eb20aa15045c7885509f208347c280c907f211b2064c021073e10e436480c906c20dcc1e490ad036e0fb21f9cc3d199e1ae466243ed9e8e3d6477e8ebf1f2a3bb47cf8267033e) (ReplayFast.packedGroup 6 0xd8c86d8a8a85772c1c483825f91da0d8c27441f1a47623b44be41db9fb2202437481a103b60c241828a3124fe29020edcfd911720e340ed8a031412285448888ed1421076e40486e924fe02fa04ec27b01aa0272065c65d0cfe245c184825e813b09ec2bb809d05d2073c1a086a903e20aec0ed80ca83e301dc273887302aa0394085808b031e029440d83a51a820aac22781f107b5076e32e82bb06120c145108a3906e626b204ec27b013a0b2c23a83ed0911027604e830903b50fb6182829486e715dc156845f14620c24564427b83a61474369888f1c160b5c22e84c5232a215c27083ed04f62f9210dc21b06e605da1f6c3ed07e1123656884c71595122e33088c1235912269308a4088eb0c243a4926110f91136266896e886f1bc4038426b8e5e09ac8654427861248ea20bc9531302103e3e2874887ef08741fb41db965a2c0c0ed8af084bf18ac3d084cd04bd0fde03b8aee87e7075417486d300ee13d416143f1930a2c0c0b08af087db0c2404e43df8e8e436a173c2e706120b3a0d0c6ed0341071628b81c482b31a640ac41678ae6059a12dc2e904b5043e144810e80cb016403243c781c210da1d5c0270ba909c6138844c863b0f3c42d42b38d360aca18dc51111310c4691c8de485b3035445c8ba911190b5627c8e1a85773e9434188090dd2080414a830715a249fc564420184022bb214aca0d140a076c503427b8cba131427081bb181d097e57b831112f1080659481db15fd032e18480ca8223133422f882481972a4c52c81db14d102764b68a2f14b229a4265820080cf195434d8481112a1fec13d406380c6019c2b5824d05ea256c33c809d01aa09640b383770caa0d9406582ee813b2534126406782220e0c031802700420c7414a85df098a16442c686a700ce0272117c64b0c1a2aea088c5df0576018c01380210cfe0b5418f8327064a096430982d9013a08bc43b891702223d6c12f8f2e85ab018c18d806305a6078401382bb0042027435b822f10ee04443c942bb80c6009c010879905aa1c440e7807706c2131415d81570b661a9c1d5431b8cea1b343964111822218042fc831a847b19ec11e42bb866a0cbc2ef80770f360aec1234253843a094a1b9c83b21dd0d8606a842711190b2e1f68748813b035404e421b83a6147484f409d8db21e3c04e41e7850a0c7c30381e70479059e14387a482bf2024374809d81aa086c44640678c7e0c9c396406380c6009c04e831d00cd0566366835a80cf018c0338027013b035445c406780c6009c03388b903a61b4c246816680cf018c0138021081e019c184874924c22b1a033ca2924c228ba031c06701aa0274330802700421a0c40486e900c6223418283090dda086c1e38a371462164c3fe83f30db1018e06a8027004206841c6887d043605641f8895b0db217dc031409d80ce0354330802700420274126888d0d062024374821a813b0084013866100ce035441b84750bbe0bbc446868310121ba40af809d0437086c18283090dda09e693f8a3084371d240d0838d0ade22da0afc0d50db2056418283090dda28fc976892082b31d240d092ed0719027610d82cb0149019e442831d004e00843308681100602741b0827910121ba40e9848b07be0dcc36987ad0f3a019c067848d060a0c2451b905f1465019e0e9851d0fc60634370815900ce059c18483f702be3ee4523895901a6417a1fbca4b07ee29721b9c3df0cc20d84184831d06e50fb618483c687bf0c74013874906c20084330868103a6027436988030f5a1e7428e83df0912033c24683ed082e417c56f448da5662294191816d05d209043d591d30b1a18fc396448b8a3a156405087b6891314740e9874907be059c1f6838d082f0dac20b43ed860e2b3a033c51d00cd0f7e5038a0506d6282a13cc361013a0084330868110061eb43ce802707be0fb438c827887db074c28e830907d9059e0e9851d031a1b4c1918169014a0bfc447406780ce059a1efc1d30f5a1e7428e83df08a31c645874361813a074c41b824f10bd027618e81d30042198434088030f5a1e7428e8027013a11441b0830903a614741b99261150e29641b58a6886e72a0453192130f32259a1b0c74906e60d84930836b15e111461f6830907bf2c745768aff06d61d2204ec09d0042009c1ef88d1084f109c18283090db20de451f44278e92498436c43f9897a15021fbc36b060a28da1f9c9210dda227433887be87db2a9c52a8a6506d62a0a1efc0d503a614740b8909d20b50f1e1828a3e871b28141838ac886e72bfc9308b0286d74bcc3c2905e86c32c749308b20813b074c32a836b0c8a163c856809c83430684506431d8bbe0e0c275831c867b042c3cd431b899627e2188c4cb03750aa61548a7685ff114c36242cb8c220b2a17ec42f07ea0292171c307153d0b7626686ce85a31ba493f42cd8996264a156cbb9172e2f040ed8b9a855329b4266895c853f1b3414f428b92560a2a14fc0a306521a4a14ec4ef20190a6e24783f708d90a561c185df06390a3e24585a885171ad408d42838a260f2c4a0426b8ab636ea125c31107bd08f63c382fe844f0a8423e41ff89f207fa105c3cf0951080e5ca820b23fd019e2718066840319840dd41fb86c62e4a0f5c7550319007e00f80fa838b123c28541118222479461941b7806a1c0a0c0d0e707b9))))) (q (q (q (ReplayFast.packedGroup 6 0x45a0ccc199032e3b9c3c68ef8852b3a247b58f11037a339a147c5cf0d2105ce26282d7041904360b990fe81bb04341d080dc849719ec125428b8cc616920adc5df0caa056a13cc94b04f1056e33c82f9043a15ac449815b0f79079e0f381808513180466341558cf20552141c2c110fe0d0213dcfbb0f8d09e6178818084bf0d7c33d81e681cf039c556424b85122072108c4ab079a12ba0f6c5210cae0cd40f687c70d9202f40f592de83db0cd48508cfe83d703c41c28aba834b0dfc24081a504320b04192835d0a1605fc17e41db864a20ba0dfc64b0c9e1ef20ddc78d103d069628984811b6e038414d802e83372d1c2e18b3c8303060450b830715b5060618486f682d701dc0138679043a0fdc2ec816b021202941d381bf056a01540c0416b843a04243fb892482c325042898283070a0dd41e68a61005d0146028820882ab49ac05d86bc828b184c22d4139863e222a085c029050e086435e4105873214aa072c82316ed027601380438042010c04e81f7013a0ccc0ed809d0376010c04e86cd01ca041482a864103920dfc05282ff02aa10bc0c1915a820b0cd4072c6cd020a039433881610d810396021809d0d9a0ccc08286b50d9a0d040ac80a5048208fc17f814501ca10ac1ee41058086027467b81050ce2041419480a50c224812082c09d066604141658bfb0421041646d8b0a81cb148c8b5818f01c21f1c0bb83f508d9010e08580430392073c09c80e501aa0cec082415587ea2e94362414588b21b12082c6cd0cfe41543388673014a096414584f905ce10e417f8f611dce3d4c7c28f7d034a01f41168243046e3cf474384131e51039619a8042811302240b58ed28113067c0d18ee88087042c044832306521b3409c809d0a4610142bb832f014a097c35581eb01ca04142158ba7084205540c6819b19de010c03b82c28087047c262814d0d0e200c404888d0dd246548f980431e263a2c77586c71ed9010e3e68259045a0efc2ec80430abe15741718bc4808715f42bd804303da024c3778767028a23544fe806a828b3c2c0a28f0483db39e43f58e8283371a6433984770972192c327919b027a12cc1ed41558d9a05fc14781ec820b0c8c194852322d6063c06d8177033643d41fa842508da307c320920500ee11640aa83cb020907ae12f86ab0652029419783230d9a148c33f81eb04f610ac21082950be200a488d8279049613e41738f851ed23be47878f290486065c533804300d63a1a14ac67f02fe0a3c27c82e71d963e147b48f0f1dce010412188d51d0d0a3e2a284bd0d123914147427b86460ca4291916b031e02f43d5819b02ed097e19480a508720cbc19186cd0d32148c3588e231b5209641168243046e37cc6ef8cf11b9601f413380350fba358c0f5811f00d6067470f41eb971e07aa125c4bd051d066e1fa842f08da19044914089821604e404e86cd0682148c33f824105d208fc06a819b0112092c2158ba707ba0f8c27c867307521cb2125c27b0d85066e3668341047e0ba4120852322d6063c90e80bd0f56066c0518aeb09f216bc125419b8d9a02940bb82ff07ea10ba085c19b0215076e0ed82ca833704e406a81cf0336097c36c888d08ea122418788b883370354165410b82720354165888d02160c2c7da86d8821704e4446810b01aa0b2c14a825f0bb20ba403b8f131ec63a2c0cd807324c2122c4d6429582720d82085c139052a0c2c0854295971a1a0c4008fb101aa0b2c36c893d1119076e36c92611119042e09c82ad05d20d0435381db06c2131403b810b0f35076e09c80d505d22e3434188030f9a0b2c85c8363013a148c052829503b6131403b835d231e0e941ed42ad8272097c1b04295814a0d74905427b8c7a36aa072c0e5182509e646b87b084bf19fc48b8309040318ac26584cd15ed042e08581fb8bfe0c2433e41db83b607ec50c8a151402280c4888a1083b71eb43ce830903b507ee3d6879d060e1b640d08acb0a062b3a0f8c0bb0be1076e1828a37147229142818a3283771b4c44781df08d612fa09cd2210139032e16e82cd17310276065809d0272131416b867f061206ec2908715055211fc254836321b623b447e41bb898a0b5c2ff8673240a05862fb82d8819704e426282d702c2198434188030272131416b87cd0376148438a80cb2476133423f898103e207ec25441bb898a0b5c14a830701aa12320b0c92d157a1c542264139813a0584184813903760c2418280d5146106ee1828a31051a292209cc577013a058409c85f502b104e6343880325120c2418281391465058604e816102b215dc2fa41618d0e20243748161052a1a1410083070cc217f493f80d51591058604e8161140a0c1c564828d15c1058604e868710064a24503830715960a3457940cb902a097a04fc2d11011027613d8373013a0c2c13d8fd92292202440086e91f62027c0ed884b057614940658309150649fc52540cb8a4a2c745b991bb11da2c6204fc09d04f6032c17481cf01aa027c0b084c500ee05540da832c82c30c247ec88090dd219742bb8161060a09e4156416194be06ec526409f852a0c1c246809e8197032c06a809f06120c144ab8a3102c228ca04fc29504020e34183809f1595027613d809d06e7035436c409d813a09ec06a81da84bf1314290923b08fe097c25442bb85760c24536890711da) (ReplayFast.packedGroup 6 0x13fc3f68f3a807701a40dc81331e7a0ad479b812d1d8a1c7c05d80ad023e009c0ee8f35006e3524679402380d206e40998f3d1e7e04b4762871f017602b408f8ddf1bc2193c32180231d6a00c40da82b9050a0a1c13e8f3303ba3cd401d8f37056a044c77a881b03621e342a282ab0ace09542df8f3b04c2021a089c0ad022500ee05d8ddf1bc212d43c68ef503da3ce41ab85bf1e3a097401d8f30836b008c75a8069037204cc79e812d1d8a1c7c05d80ad023e2e3c3aa81451e6e0ad40da41e9804e03da0dacef502273ccc0898f3500a6129c07b829904fe3c7401d899d1e61044e1a28afb0729008e03481b902663cf479f819d025a3b1438f80bb015a016408f8023036a06c477a8113028a0ad4799822703d2095a113cf371e6234b4601801522e9044e0d88ef500f606d4799804b1e7e0674142828706ca044c1a181c504aa3cc44ff82f7173a13fc79c83571e6e0ad482e402380961934321871f023e377c6f0822700460ae41428287041612d479983431e6e0ad41ca90a31806097479841c38e6e070a062c0c5096a004215bc40d20a21e02156c05f1e6d0a9e1e08f368537172c77a42959a6e39e2147c3b71e6d079e22081e685072c347a1428187963cf213dcd311a0d09e61db8e7884d30ecc79e425f876a3d02128c13f004908f60ce8f3e844f3c0473c871f025a2e2476242199a9a352c358421385a6388a108c6d10bb62d4a105c365059108265518309004e2cf20ffc0270e9107b61a3840b0a6a399c04241dd894e1eaa0cdc97b130a07744c0400f83362cd2003c44b0b42003c8868017000e2df41ce41eb815a23120f3c61d08c9076e2a188b0837b158c2aa4139863e0a1411e81388377195434c86cd1ea9069636681d325d10666335828e82ef0084930416f9fa2153a001c00300d9058602f807f088642a20adc5c306dd051625a8118826f035412c413581de027448c8c68821707cc085410d8da6195406f410b804e2b1207ac0210d0503c6336869481d710ec20387d881cb41c483084491656458a06fc5f31f7901d6229861880d70b4c01780750f22177c06f86d300d6038c072823501cf111c03140e585a63d0432a82a3048e3a2c8038f570e4e419437784df1d7a3d548d7406b85a6056c242806a81bf42bc06f82d30e4a177c0ff80e309f208340ad859c81bf177c16987910aee0a8c249838304b2039c07180df1e823db47ab87270e7e419437286ef046a3a2c01b84df06e23af420291ae80eb00bc39282d30bbe03ac03a82d304f21c940b990af09f20392075c5df01ce088c06f40e78e4a0b4c0f340e585a60874392859c81bf018c1c48ac280eb038c3c181fe80d70b4c13c872505a6083427c90af0b3900be017857f05a60784017c2d3129601ac27c820d005e08ac12187911f0a038c0c0406ba15e00bc03a82d301be0a9c10e836502aa148403540df8cae00bc4a582d30a4201ac1158791037e037c160832519fe038407a80a50cae33fc19a81ed0d92405c1ae818f0782184c210845a81bf08d4067806901f21e3443f80250376063c05186e10c320dfc80b84c50782037c077847d00ae0fa409b40df9e7e3cac7c58f730fd63daa044c3d7041501ae32b807500d608640df821080d709142f783cd095500be85782d3005e19e410e85d90216091c104801d0d7a037c3e485b6805f252c16982a3005e022410684f91d0e01ac0728325066a0094787810d1dcd039616082830f1a21fc05d86a90be101ae10684f91d0e1e44765803301ca0cd4787866f033201aa072cf3d05460b047b0878d1df209444648f531e1e09540d68bb081130b4c01787910cae06fc07380e5064a0cdc01280e10a420d6c07881ef046e03d419a83250616252c169817703da03ac044837f037903c601782d30cae06fc3c880e701ca0cdc192835b0a420384012824701e203d60d285f481e30cdc1ad8521014a0cd40bb81ed031e405c1ae8421077e0512072c0cf05a61e444a582c101f21e3443f80250376028c30c80f10a42076c0c786a701160dfc80b84c5026a039422e83b902c203d43658057232904d626285c1077e0584077847d05022dcc36583e9026a0c148ca87930a7a18045dd41619d123c4479f8f8b1ee602b42f640e785a614840b782cb066a0724156402f92960b4c1168223005e083427c8f851e52038c63380e703e6066a017c02f05a6097a017c65702c2088c11682191f8a03c40708521005e07ac19282b7057a33fc1ac833083d703c4070802f12960b4c0f580a3032a072430c8213053620da109c0f501c63d8c7898e8b1eae3cb47c48f8d04d202b403e8c2683d703c408284a701c200bc16980a5004a0e7c3f383c70ace0f720b0c223045a252c16982a302c2083427c8e1b1f0a3ca476580e302da19bc107833503921e3415f81171ec23be4063868f249e45f47a9416d96ca25aa0b0c21905a60584927831f042619040b68abb03d6209a0b0c2d302c20cd40b741619f8a088c116894b05a605bc0e480a502c210e4113416f8a4206340c9827b0d1a12ba0b0c81f02de0582113c18101c63d8c7458f891eae3cb476681a908fa1b2c03e8269007e3094098919482bf057c34141bf8c8206fa0dec0e3044e0a52075c0ef037a03aa07ac61301de03d2165c95509550aee014801d04110ad679b84491e7d0ab61608247100a)) (q (ReplayFast.packedGroup 6 0x3ce40608061112a006400b89c51379030679a83470926005c7e481891d6a00f4205836d0ed21dac83086f91166341c79b83bd1cf1018602f801909e20f442778f411e72005c01089a913ee0f9c2f589d480bf0064139405b882a0f2473c83b11e6e129c79e84931e723cfc1a48017047600fc78081831d69013e3fa8ef4807f0c4c683401981d2101400c8f01007e0dfc00b8ddf1bc23cd439586410c9611fc06081bf02323b6c0278e79008e0f541de81db1e821a542dd89c3121a2722027cf3d080a124c01b80130dde1bc483886e506da00543e7403f89260f4c2538e791e6a02b401b8017077201b479b86f10dca108a00cc4050926005c1bf8cf71e6a21fc76d801907a60ee473c8f37006e108c3b4802381ca3cfa00cccf708d2005c80b88330c823cfc2a0847c802f008c78080191cf200fc3758f3d02623b1443f86350cf606b400b8f3b066a127447180a4807f008c78080171e76153401f8eb5003239e401880a7078a3cd41e883b909be3d0479b86ef0de20d1483090bb1c6602147a184051111006600b8f3b07a63cf400b8f3b07923cd400c8ec50932013c79f853707aa0ef47a08f3711b21de43a08021099d006600b8f3b00463c040278f3f0a92047c1e48f35008e05e41de846f004e3bd479b81a311b200643ba8977243a418c0598ac11f9e016c0b1404f802e3cec08f83c9009e3b1402383d5077a009c79b801912ee02ec79e84bb0d2e085200cc0231e0205e477a8f35068a017c01f8eb5007a01e4082890703ae21fc79f8edb11b202e400c404f9e7a005c79d83c91e6a008c78080cf024a126476d81ad0962013c291851702fa3bd403085671e71018601f8eb508162f6427f8f3e809f005c79d811f019e3cf40928edb007e064406187550f1a04e40308487077a426a01fc0171e7600fc21480231e02061c6ef8de11a4d00fe0118f0103063b143708e7902623cf400b8f3b07a200ae8d78246802f00ac79b801700463c040c181871d8a00fc73c804f1e6a0d1408b413788ae3ce208bc0330a61043e0d18f3e809f377c6f08d27009e203201fc017008a008c78081831d8a05ec77a80b7030e00ac79b805f1bbe37846938335046a022c7998f1d1ff210ac01f82591e6a16ac79840c582ea3cfc02dc4ff1e7100ae00b80231e02047c01583c10786060c7628f3d024a3b6c1db84b103a61a5c10683a50db900ae00b80231e0200ac0c18ec4805b27fc624402b9cf200b479a80af00463c0408f812302623b6c79e84b500221e340158ef5077e3d0402d896118423cfc79c8f4309fe101c87e826303cd016e08f80231e0239e40918edb035a04c479e84b5023600441d382e5021d00b600b80231e02060c762813104d1005e0118f01039200b476d80171e6a3ad40118f01018a3cf43758e79079e3d041db805b066a3cca02dc11700b63cfc79b80ab00f214e409b81751e7210245bc41379e861b9c30e8270818b008c780833503c2008c780802d1db6005c79a83cd1cf2048c76283351e66016c75a80ab02f23bd405c8f3f087e34b409b8f30805b00b408f80231e0206b46f080498236009c035402d80463c040d680171e6a047c0168b891d8a012425a8f3d026209e2024ceb5005a045c0558f3700be008c78081ad023e1d5477a8115016600ac00e8029066a3ccc6968f3105e60952016c0231e020cd40a38eb5002e3cd40168ec50072092c0118f01035a047c399828702aa0d3c062820b1e7a01240988e7882ab3d0479b8b5d1e72126c0248e79055e1b9c22b86dc828f005c79a802d1d8a0f3c73c81310501051673c803106a20d3c79c8b5d1e6d00b600b8f3500a6092c0118f01023e37840a2802d06a60d54318812f020a1eaa0a2c053066a082a097c0bb03b9024e055874f010900ee1db83cd10fe120c43c40179d6a005c73c809300761bc2090c0111db5005e75a801707ae0f0c79e91771e6d005e75a840d007a02ac7a082351e3a15e400b8f430c3a079c3cb90a30eda1eec5af83710b9a3cdc26583c11e79005e7a0811f1d6a08d478e81210af2009c206803d08ba377c6f0812f0e761db48bd88df06e20d0c00b83451e72124c0fc8f3701a60f048bf8ec50b4e0c62097c6ff0f0104860118f011e8215e4206803d0f021bfc39d876d02f245ec1b88ec5002e034c0fc4117887e3cfa01dd0bb0f01008e0118e7900763b6c0948f3d079a0f4c79a8f3b02423ad42068116824300ec76d81211d8a008c73c80470226045e01d8edb004639e40948f3d079a3cd41e98f3b07823cdc1a283d71e8208d478e917b0ed2418444b4113880a022a043c40d0db500ee0118e79023e021c061878d00763d041e783d71e7a04bc7628047004e241c07b403b810e008c73c803b02260f4c79d403b823e021c3aa878d0cf6030c0118e791bbe378479e812f1d8a011c01380f700761df2089c0b10362051c1e68f371e6a3cfc15a88970a7a428c3cb86fd08c618742038f4302ea3ce2043c0231cf2021c762812f1e7a0f3479a8f3f07a60f0479d8f37112e070c3bc4087823e008c73c8047004e02ec4bb85210372021c1bf808b031d021e05d811f004639e401389771bc2241c0358118807714841e083b70952241c0df82ec804706e408f8069025a04cc38f8ec51e7a02ec79f8023007612d40a281170f1a05540518ef517a2258479a8f390772) (q (ReplayFast.packedGroup 6 0x8e58d913301d500661de8f36800b00dc0094001800a14dc00b80011d6a012c0c1817f1e023bd40cb80311e6a00fc79d80b103821cd48678b1b1cf2006479e83c100463cdc76d843d011100fe002846f00020182018c0011d6a1584018403d879239e2018c0011d6a060c780817f1dea065c0028537002e3cec05881c10e6a433c14a80011d6a060c00283cd0aa100060028537000239e40188f01014e005c68386f51e7e1cdc5ee403b878a3cf2018c1d3000900060188f35000a005c01e8f3b007e3c040e88179079e3bd41db8f411e6e10f401d8edb033e02e40008b4b16ba1b9c09b82e08077009c01d403f807a00140188f35079a06e42a8403d80620f2479a4031800a00c405580a91e763c040e5824e8063001429b80191e7a00f476d803107a60f0479d8f37087a0ada018c537002e39e468c8f3b0a9a3c040189146807b006479e80050a6e005c79f80231cf2346479d854d1e02067413d40318e6a433c683402389d6011a00cc885000b005c00c800500623cd401f8053080a106c75a803d00ba39e41de80471e6e3b6c027808500461bea027c005002e014c202803f08363ad40188f35007a017473c83bd1e6e00640238edb012202a46798f010ef205e47f2804e80bb341c0538d0c80a70014139803f80623cd400c803f008e39e401b8f39002e014c75a8d07014e102c6864053807e014c79e80bb027e0064013849080a701740298eb480bb006401f8047006239e479a8f39002e100a029c0311e6a006401f80471cf2060c78088ab1e7d00fe79c8053007e3cf2029c0311e6a001400b83d3077239e479b8443093d00fe76d8f3900623cd40028017007e0ef479b88b30eea1de485d8fe50fea3bd40bc817f1e023ad401e80a922b900fe76d8f391cf200c479a8037002e100c75a818302fe3c0477a8be7002500c6002801707920ec473c8f3700623b6c20a8f39007e22cc75a87791fca05fc0274031800a105400c800500623c041d88f371e720f2473c83c51e7a3cfc52b8880806302ec029813b03d1001679f80311e7a3cec00c80051db6011c73c805f00ba3c0202fc019000a3b6c02380bb00623cf479d853900be3cd402980171bbe37840c18179030a04ec31a81ad10fe3ad477a894501ee09f4690814504da18b44e68391067213fc20e8f3880bb067403940059e7600c479e8017034e01a473c80e120e2024c0808f01000a0172034c0311e7a03e479d853900be3cd400b83b71e6e12ec03489bf02923c02070c01701c1024e00b90710fea024a070c0af169d017e0188f3d1e76006479f805f1e02038476d8047115639e2070c0b1087e14e40708ef501721d82070c17f056e3ad202fc05f012705e477a405f9e7e00c479e8f3b00be3b6c21f8539002e068c3fa80930e423cdc3bb852f09f613fc5fa8f3880bf0064023805f1cf1011e05d8047027a07a2018cf3b0062052c0a6813f1e0239e476d80e11e6e0ecc79a8f3f002e2c6c37a8737016214f48a340e18062052c780813f1db6053473c84c91e75016e73c8017169900c679d8019002e00c4780805b1cf20f0479b802712ee02ec76d80691e7d024e53f8896811302c400b9147056e1ce475a87710226118a034c0b10a7a0394398914680b7005c0448f3500d23c0468c8eb502fe3bd40cb805a81133c040448edb004e04ba044c3cd1cf202c400b88c680633cec0448f35079a0ecc1e58f3b1cf202bc79b801703063ad40188d070dde1bc485d80851cba101479c835121f6081c09780231db5022602f8e7907820f5c79b8f41068a10f40c18eb5007a10343c08093022e1bfc0b2876d02b5017e00b81831a323ad202dc01719ce39e200cc05b01123cd402f8f3d00323cec249801701c23cdc1e18e7902322c6a070c0891e6a016c79e80191e76124c00b8897020a1de2044c08900be016c79e80191e76124c00b84a3079e39e40708eb503063c04457853f137d038600b81248113017c02d8f3d00323cec249801701123cdc48383cf1cf204144794089876a241a02fc0e90112038400c8f3b002e017a092cd0702331bd4082c74101821342070c05b01e20064044810507063d0479e8f3b002e03841f083eb023248f479c84091d6a060c780853f13ae27642e289de81c3038402d80f10032022408283750706014c7a08f3d1e76124c00b83b70a0a3cdc08c81251e7210048c683fd1e82115c01087431e85049600b88b308121de475a87410306134429f8f00823326944d485c5134d041679e8f3b002e3cd444a83d909823ce420389a3018314e479f40899e82016c79e8019002e405c67b837f0832190479a83e30d2a009c082857903ea05b202dc0191e76124c00b84a70942129479a84f109b613bc02d8405018239e41e080891e6e3d0428f81170192059208bc3450eea1b948bd8105846a3c72064c0c916e227a2064c5c50191030600b8ddf1bc202bc01b8b1b0de21be4372877108460db41b88f3706860d1c1df8f391e8225840f385791e863c742d385ad0b7d017e4d089bf08be271a02dc4a71e6a006479d8493002e017c79b83450182041473c803700b62c6a082c01709de13c44d484a5094202240108f408183129c79a840d00c340b475a405f89de13c42538f35077e3d0402f840d080e3ad479c84c102fe207a02fc017004226a202dcf4d0de10066074805b00be) (ReplayFast.packedGroup 6 0x3cf40088e788027001479f8f3b033a000c79c80170692006479a80131e7a301c3bc8737139d00660018f3906923cfc0028f3b0a7a02c4222840708c61e5c8518c068027001479f8f3b0a7a02c40ce8017079a016c39a81c0800b3cfc0ce80031e720004762801700263cd40208019000a0f4c1dc8e791e6e02b403690cf02c1001679e80031e7201fc0098f351e7e11140ce8019000a39e40008ec509320d1c00b83bd04763cda00cc08f003239e40008ec500263cd402080031e723cfc222801700da1bbc37a90610e8233cc79b83b91e7a14ec725401980063ce40098f35068e3cfc0008ec5002e0ef41e98f37162a3cf2009c03b1e7e06740008ec50a7600f4008c0330026434434f400580b202b48358004801702dc77a400380223ad40018f0100023b1400a80191e6a01040058017009610141e9805d1cf10046008841b1e76000c00e8f008023000c78080111e76007605880171e7e067429e81c100323cd400580170e6a433c58d8e79054e006479a80910e6900460018f010096002a001c00b00063ad4008844f0836014a008c0191e6a002c00b8f3b007200dc73c8059015e2c6c377815d007e004479b845506ae1b7476d80a50c4e06540d78f3f1dea03fc799843f100e0c3404a4011802e006479a80371cf22c6c37c87710dde418486780af00b200e40018eb5001605940228edb002200ac0d6801d1dea01ec087843d2152029422b8f430c06044c3794045801600e401f801700323cd401b8e7916361bbc8388060807f000476280b3016a048201cc0191e6a005c01c86ef163600dc73c403980323cd4005906120e2225c79b80891e7d00de0018eb500323cd4005804507820f5c79b8f41112e044c08b40038016000c1e98014800700dc04080191e6a002c00b8e79014e000c79f80891fca1bd482440039cf2006479a8001002e3cdc00180470ddd00de000800b00323b1401b801507a639e479a8041002e0174202805e806f006479a800b00023b1400b802b1db602d479f8039007e3cdc15a8036807f0ee40054039801600ac76d8f3f00023b1405a80191e6a005c79d80391e6e11543134039887a00de8b187210ec633ca00cc0cd1d6a006400a402b8186004200cc3c5001700ac00c800b076e3cd2005c01900163bd479f81a300023b1405b8f3d002e2f54389815d02c613ec5fa40199e7e3cf479b80011d8a002c77a80b700323ad400b8037019a3cd2015cf3f00163bd400c8eb51e7a0f9401c8f3b089e106c0158f3716f600fa005cf3f01063cec00c8eb51e7a0f940008ec5002e14e40bd8f01033a013c05881c10e6a1cc439c90810f4e1dc44298edb0362002c79a841f0dfa0ff422a82ad0109002e0588539002e06740e087390ee21cd43d387170e620f940008ec50bca1bf40058085014900e673c80af0071020e00c8eb51e7e106c2278f3d02f63c041fe804f8a760004762801706860d441ab8f351e6e126404c4019809e3c0400c8f3e809f0f94041804f1e7d020e04183bd0029020e79b8f3d00023b1400b801507920f5479a8f410932020c76d81411e7e23643ba877920861d0406c84d31dea038c3aa40839e6e00047628f3f10a63f9c46c401987ca013c79e80170152067429d801503820f2439a8f352146236400c404f9cf2029c01c402b88360eec1de802a80733cf479c80011d8a39e40198059002e013c79d8539087e01b45a286ef0dea1be483087410ee2118c2028085010600e2042c7b520c210fc29c8f39002e115422b8f371e8618743f2859f0c02301c26a86030d0614b41a588071ff5020e79e804f1e7614e473c843f002e0004762803300da1be43b88463080a0fec27d80319cf23cf479d80011d8a005c019806d0dde41c44298edb01061be43b887b520c214e421f8b4500623cdc1f085c1180e0e6c297852d069a06a414540318062097a041c0011d8a06b40d8829b1e01013e0008ec51cf200cc00b804f00da1bbc83084150071013e0008ec50066005c202841b00ba3ad201ccf3511b248f479b4015812608d40008ec5009e02d476d80b71dea06c40598081012600541308077022a04e412c401581260004762804f002a021c79d80ab0072020c37f90a3076e0212049ce7900023b1402780b51db602dc77a81b1002a3cec0558039002e029403686ef0de2418485d8e5d1e721154042cc071e6d013e0008ec50072005c0428e79009e341a042c087076e3cec04980d7010e0d440428405079e03a47a080eb0c3a0a0a075cf3b1e6e10f405580011d8a00e400b84670f2e1e5438b90bb19c103a60608f3c810b3cec79b843d01263cf405580011d8a00e404287050ee20386060846281af021c00b80011d8a00e479d8f390812017473c8b5d051d024e0498e791e7602ac0008ec50072020400b8003009f013c3e84093879a021e79d8f35002e346473c80011d8a021c79e82a70f021bfc048d0a3112d021e3c086ff0e2e02ac24c8bd5002a021a044c0011d8a005c25a86d51db501a67f28061a2c63cfa02fc0011d8a3bd473c80a7002e3cd468c83031e763cf422780538a9a11c2027c6f120860c2406b404b80960f4c73c404b815a012c37a8737089e11c400b8537047a0702025c00114f23b12023d061056a33ca01fc0011d8a02dc2248017071e13ec7e88f35006f23642cd8bd48063119c30e87071e85)))) (q (q (ReplayFast.packedGroup 6 0x9c434889e807700ec02e809d10061f7c03f807d00c237a48f78daf0eae17dc033885912720c1c36686712342233a033c7df00fa47bc3ab868b00ba018c0f780270fbe36bc2fb807d23de1d5c03f8de900ce21c441e86cd0ce20c1436083231081019e3a9807900fa0992030c06710c500ee40187df007636140308067861207fa030c8030fbe00ec6c288628077009c401803b00c21d24184886280c31f7c02e807d086a36bc3ea875680771f7c498803b1b5e2bd449c403b80ba01fc03e8d810075017602e84f300d2019a02ec05d00da0184013927100de01ec43d84ef09ca239a03dc07b10f61394441407b80fe01ec6b087af0f3e0da418280d5105101be443830501aa232a036c0270071017603086d10ca60172030c027114603540304069861221b2033c0271145018618288dc80bb009c02e405f8d9a1d7a02ec4110ebd00f601386d8802b009c33f80150612103c01e401581aa005436c405b860e2b32015c305052e0fbc069802a80b334ec69e86b080a7009c585404f85ca1b0a025c027002101264428049004e07ea024c815110a19fc1548027084d0116013803c806701140678027001a034c0108033009214842308c7680930824019852108c2170c6334047808e17244a1404798c2171c4a140338066040c5b0809d0b8e30a2022c0c913de278c2e482088087073419e404181c61a0a015c027005500fe44d8062807b00445a3403b81c63f6201cc0d5034100de01381a08067038c5b04031804e0caa017c0d50301004e2ef8012802f005c516402d92d60c24013801a8057006c1848956803700dc4bd801b0376006c015897b005e19a44c1402b930200ac4c1802d0ea2006a016c02b0bba260a015c021005600b400d80310cc242bc4b7403180361a0c40486e9014100b63a48bfb12f900ae016820112e225e4010809f0d0d006e00d802b130600bc016897a8057455c00dc985003625c4015897b005e260c2798030805700ac26282d7098a25cc4bc887b233d00ae01583af12e900ae4c18021130a260c32e801b12e2260434088090dd200ac04f861f00de25e200dc033080a26044c1802f003625ea01bc02f130600ce7ff8974806326044bc845f0aee1acc4b983670336469c4be402f9302254c04e80210e9219fc017898501fa2492017c417130500b64158974805725c4015927f12f100ae0158985056225d2015c5fb0e9100769308748803725c400d868b12fa197c00e868110121ba41c085f30e92148c101401d803a48ec24282ce803b1a2c4be865f00361a0c40187df19ee080421683e5212e1d2200dc5c70b9225f4345897a800b0a8c7458ebd1eae001400040198dce23a200bc10b1709004e11c8389045d004643e8749111a147401080130022195434e86d301be005c5a4865d15da003c57f8b1d03a61a0c401879d0f5a22141b54017851a2c3a009c87d00262ca428880170022018c0b881e309ee071200bc011239621f200ad0af0139004e29b888c801f22345878015002e15ac00780630da6004c26285190e5e41dc33b837d0b0a0c6c00d816f004221ac72a40179666010c0718b0f0e5e1c641b18b490cba3fa43a440159676005459983df161d00563288b0e8027004c58e8015002e006434d806709da1364035401988a22d2480588030fbe004c58e8b3b0bd60f944848748802f1b4c3948b0e802b2ccc04e8013163a1b4c34d86290a0200ba009c4511692004c599900b013a21f407188030f9a1a74142826b161d004e2288b492016200c3ef800f09f61d2443589091676285405f85e7161d004659983ab0139003e0fb888c801b0e4c007400b89f208347314005976e137a001c65f0042057a000cf3f00163cd400683b11e76000c79c800108123ad40028f0102f63bd40088e79015e004c27f80308003005c0088e7900023b14019800d00163cd41d88f3b015e01b437c877100063ce421d801301c23cf2005c0011d8a004473c8033002e10dc0008ec500263cf424c8017002239e40018f39068e00cc0028f010dca410c1b6840b1d6a05ec0058bd48027000476280111cf200cc00680051e02000c79c807f002e0ee41df83b31e763d0479a80af1636008c203834722761bbc37c85790ece1dc478e90fd03ce3d0c5fc845905ca3cfc79985270059004600683b700263cf40088f3b001a000c79c80011d8a005c79a8041068e101c24c836d0ede1d041e18f410042030426b401387820032008c3bd001b001478080031e72000476280171e6e110c008800d002605041e48f3507a63cf4258849919e60f544d587751e8203c482189b917aa038c0598432802739e40008ec50066000c79c8f37002e168a006c0011d8a001478080151d6a05ec77a80b7030e3cec00881ad1e6e000c79c80171bbe3784459877520c6004c04680af02c639e40a090ab018a349c19f8243001a01247a1808b0f863d042f984948027000c79c8f3711661d8c37c80051e02005475a818702f6000476280171c8239e48558113000a3c040018f391e6e22cc00a8eb50eea186c0bd8ef510323cfa008cedb00063ce479b88b300023b1405a801700d21de2002cf3f000a3cec29e80b100063ce422280011d8a005c0098f3700223cd40208347080e008c2318e790f2e0f043b688491e7900460098f37000a3cfc79d853d033a000476283b3076e) (ReplayFast.packedGroup 6 0x19640164017802a1ab435286570d5619646e18d09002e04b46bf8219005b1e340f8400b847e0054016804d1b8634240058537006a45642188d7f032e1e346cc4025801a00a46d48025032a00cc67880ad118a33c46d486ad0d4a195c3558659008604b40d881f100b100ce71180150c6e18cc11580010066383c2cc85bb00a500ce35686a50ca6195c1de83c1038e386a012c6530052388c00680150066013c012822b000201e41048057014901e60108e22809f00a4016c653004200b2019c00d0ca600a46d48e23002a00cc6788025015a00b448080e30dea046c39b809b1ac500ce31b863304561f8460240259b521ab435286ab19e2010c096802500b1003631b86330676013c052800d0b260e9c70785bb24ee088c115845308ae372c6788e17036e384a006c33b0052194c0278e23004202941048057000208ac67880150d5a195435286530d561964006803300b2060c0bc887f1a3e36246b1819f0172137c377815d062d015e2cc85971c1e1164713404f802a1ab4319863b0d4a18e405181af035a06ac02782c51c3e142c0e5805e8017194c32b800a80ab074c0b982d4805301dc00a86a505d200a405281cd06820c941f9806480531ab40518029049e24ba014c2e91c4601dc08f80150caa194c01490af02d6038c02b82091c1e16543098e268053028c71180150d5a195431986a50c7201e402b80290ac6159c35f805480af1ab432a86330c72258416f80558a12015c70f402999e2385c23986ef0146383c1ee8055005204746b180e51c3d015632a865900aa03ea03cc0a3002a1ab431b86330c72164c1d385bb24ee088c2b187f70462142402f8d051c8e374c72c81b71ca10196174811f002a1ab431986a50c7202942a08195039a0d040d9850b00be36fc0f58d0480bf19543298134808701946b14017824e08fc6844015802a0ea402f8229045a00540218cf10446372c01a801700f238ac31986a50c72072402e80d1068101e62c98637075a383c91f82af21ce385a02fc0150c6e020a021c0150c6e08ac1218292802f18cc35283f8802b005c1218241046e01e40218dcb19e200d402f8e1b0602195432b8845002a244a02fc3d107960efc02f4043802e090c27380430c6618e458f80a480f3194c32c8301005d017e7078e17126e383200bc6550ca6196402f8017001a0c24571401780be1ab432a86a50ca6195c35586591c460cbc19d8e351b860b4c0268229047e0ba400b8def1a1200b4152812d1afe086405d87550be1019667881271b5101860ec8d231765017e01586550042184c734806100ca017c30285f919950186010802b0c2639a432a807900c232f203cc02100cb084c04e406187fe32fa02fc289198501366eb82331c4500ae03081bb0056017c03c804d0146086a026c06100f20134194802b00c6017c102808b21dd0136015804d0d9a1b040ef861480570224194832700560184031820500f2013402f81cf05d246bc11a80850d5e01942a180db00fa053a032c237046a073c0fe82050caa009c34c858913c20bbc03d847909ce096a015c04d00c2018c03c81fd040a0224193806503de00aa032c655004e1a640ac8521048a161c2c184af08f211ea015c021004e021c343880310121ba40158065002100ae3ac802b04ea22e2044c04d20a9021e1008305019501e66c1804d811a01840448063010e19c402f851d00f2013414f808b010902360e98086811301848b480878ce2009c41f80610376000a030c061215e02740138224810b063c876819280c342bc04e802700c2017428d4061a15e027401380610646146a030c1d30a3a1b3403040838bb20a4a040c09d0a35017e188805f215e0274034c0270a35017e0348063040a07f4247805f0d5e20dc305875d0a11017e32a805e80f70ba43fc807702ad01a632a86cd0d3201a2029c55700a5019601c87bf071901069768ae0800b0b4c002401d803a004201fc0e3007e0124343403f81c6010432f8fd900f600fc38c8065154a009c427406580f600fc38c80e30d0e13147ec802705221b6201fc07b01c63f64857803f010201942b592bf006d020601f90af00f6038c3438fd9099a02043bd896d002a27aa040c253007f42bc03d847f0cae038c34384c50082197c32d8fd9154a32c400a84cd198227cc01f9023095a079406e407ba15e01ec07186870082197c7ec867f11ee2e04129801501e6019203dc0e3110a1a1a032ccab002a2a4a01dc03b00c901b60368e1a800b15ac32a86790ba201ec00285890d4208742f4911f07461fe2002c5d10ad6499c33c807b063a0e5c1bb8005070e0d9471b80e30ba215ac32a83b30e36020c3fc407b800a038c2e8856b0caa19e403d824d12b60bd41bb86a10aa602041d983b701060bbc10f816704b20c546ec40058ba215ac93385d11c4a19e42b58655112616c42f483a30d1602141db8247235e2fe400240858ba21fe48e94083818e11e41078153005902062b585d124cd01fe5d3854680fb073c3f4407b83321a9c4dd407986460692037d281004e2c82036c1511a7501a628a86e280cf3e242cc8f7280c306f4362405d864205a47fc403b80ba00ec07a805d0cc219740308067004e42bc4544067804e21d2030c05d0cbe1d5c32e8661060a0184461849711590186182805d0cbe1d5c3ed805d0cba42bc470403b8076)) (q (ReplayFast.packedGroup 6 0x5c368909f000a428493882db128e0024000801b00164b02000c0030da20b6c2eb9271001e08840008fff09e61784700863f004e21ec0038053001a03ec15080510b3216241d9912c801b11741e682351d662f7c791840d17c1001e001871d000e00541e083b92245001e03a87cb000d002600186d105b6175c93880130316003c11080011ffe13cc2f080172142380431f8011004e003443d81ef01f6162c1e083d3079a25dc05980091ede3e042cc80528013000c000871d00121f2c00a40098dae2f8c03380090a7a31540f98a4c80133ac477880091e15004e00180130031006e0058e891e223ba405688c68033000c36880190681005e00186d1068213cc06a80170033000c2f082db0e3a43da00bc003001a009c29192710da20d0427980d50422175c7ff887b031a17c400782bb0bc20b6c110871d01f622ec1e080158032014a009c4f301a900460018011004e13cc50480d500b500467ff8002801f009c426800da2ae000a005c9cb0a4a26fa001c00b00060352003c0071ef1000e27980270006223c02e824e8017009c00140079efe13fc77b40058a2e0052001c181000e000c002848501a900160038277000e000c1c588150056212c0038013002e009c00a8005001a2afc007800b15ce006c330852508be13347f5400d800e004c0028015004e005c54e83091532258c0888a4e800b005c013890e8007005c034800d002200140038027107e004c00140118022001a006c007001a00462428028801b00a4006882b000d00360158029000e039c10281fd048a03b4003802100921a0440486e910061d6407381ef0706004c01383731576068445c888d019e485c0208748800f00840088305000e009c0128023001a00e426383791119008e0158007004e0dca006c02f000f0034016802300220c141848021000e0dec5209261147d001e369865d01ce07bc102851d03a64ba416b84c5111e18bc06787e3031a43e4003400d802200ac018800d06120e2c517400d8056008c010802d00221984073868303de200c3ac8309242e2abc069800d12d900c6015803c805b004401592ab00421b4c32e801103a642d422e89ad260d008e00880230f12005c58b4029804e005c28d40238022005c06a8866802300c428e8027002200ac01680290042008c36c8ac70d3a1f4c086866100c600343bf4031804e00ac0148372805f009c06a83ee805b00ac00b800b0053009c0148010804b1d2418480d5147d008e1c586d8802f009404e8027002e008c3ed8a208047009c00b809d007e200c011802500562abc3ef873d17ae09243038a20804700945538017804a02740158017004600c43ed8a3e802f00ac012809d01c600fc40486e90066005c30f802d0bf641043ed802e806700ac012859317f6008a00bc02d060a005a018c3050059005e04e82d3004a00ac00b82f1148a05dc51f4017804a027400b80370fb62a2a00bc027004a027422f80310026005c3ed8a308063009c071802b107e0dcc3ed8a3f1466131c1bc402f860a2912016c0270056009450c802982ee1d22012c09d00560c240128029004e1d242fd85f9167e1f6c36c40298612012a012c3090cfe011404e803f10121ba48f94007800e01fa009d15703ee0094013801301aa0204017402586fe479c67b802501c6012401382d30ba601aa012c37f23ce0a7467b81f7004e0b4c857806b0d3603bc7104023953e2a9c4168aaa803b0c2451a401794a20c245744015802a3ffc0138c4c802b009c629802700620084015806f003a4984884400d8da62eac3b2400b804e2cda003c00b045a005c006811f0016005435280350482009401482c300ca0f2c1df83d119e236a40008e0d1c1e385c0038e2708ae387c709853d004500a600a800d002e00d40058241046e00cc084802907960efc016403580ee0032019c5d9001500b608f86ad0c6e18cc31d86a50d5618e41518ddb058e041c6d4800119e2372c7068e0f04a202b40ec8061068a1fac02c82670076389c6f980b71b2a362415982fb0d9100a600a918f054636a40008cf11b96386c0568061012e09bc713856300e6385a012c6ad0d4a382a00bc00d03aa18cc3dc83350676047c00580150d5a18ec31c8e09002e33c411682371bb600046e581d9006a01c437790650286358c718850b00be387a00bc3d7029201b2006c00d002a194c32b833b00a900360058241048608dc6788dcb006a33c46d480150d5a1a94355801700b200b400640179b52005435680cf031a1e34006c8d51ac5002e014800d004a08fc00580170452005435686a50ca6195c0198ce5008e1e340214047804a08fc1148033001a3394014800b002e005435686a50ca6195c55c802d0087337c0948d0109f2155467586550c6e18cc32983b9008e33e2019c029001a009411f800b002e08cc11480150caa18dc31986530066367c6d18043005a35540958dbd009a02bc6dc83b91b66011e2dd8599008e0822026c1d917661bbc8328143065e36b2021c6ad1a660634091878d1aa900ce014800d004a002c00a86ad024e04b4019818d0f1a34ba019c029001a00940058133024e02b411f80170466005432986570d56196490e802d1af6356427c8bb30a6e1bc437a90bb0e6e00cc05e817f03ba344c10b8d6b0af21e0453d8d77248635ca019c0ad14b63542016c6ad0cae) (q (ReplayFast.packedGroup 1 0x143e98000800b000c2f08003212219b400883050039000600180170da2175c2f082db00021b848d7801f01150006001801303163ffc27985e10e3a) (ReplayFast.packedGroup 0 0x305d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35465 : (runProg 6 (evenMask 217) (s35465,get4 s35465 0) p35465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h64 h69 h78 h84 h88 h96 h100 h111 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s35465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z904 84),(R Z5193 u86 86),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5750 u120 120),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2830,Z6480,Z2830,Z2830⟩⟩,⟨⟨Z247,(R Z4278 u43 43),Z247,Z247⟩,⟨(R u121 Z1270 121),(R (R Z5288 u86 86) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),(R Z5820 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6840 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4595 u43 43),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1497 u94 94),Z5380,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6014,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,(R Z7413 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z685 78),(R Z4796 u120 120),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u100 Z1750 100),(R Z5491 u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6232,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3663,(R Z7761 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3982 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u87 87),(R (R Z5213 u43 43) u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1960,(R Z5770 u117 117),Z1960,Z1960⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R Z6560 u28 28) u111 111),(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4306,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1340 u94 94),(R (R Z5304 u86 86) u120 120),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2166,(R Z5836 u120 120),Z2166,Z2166⟩,⟨(R u126 Z3197 126),Z6893,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z547,Z4655,Z547,Z547⟩,⟨(R u96 Z1582 96),Z5396,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6068,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3430,(R Z7522 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R Z4850 u43 43),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1793 100),(R Z5553 u43 43),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2632,Z6296,Z2632,Z2632⟩,⟨Z3712,Z7842,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4199 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5232 u86 86) u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u7 Z1987 7),(R Z5786 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z6628,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4366,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R Z5323 u117 117),Z1388,Z1388⟩,⟨(R Z2240 u111 111),Z5856,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3259,(R Z7043 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z577,(R Z4699 u120 120),Z577,Z577⟩,⟨(R u96 (R Z1655 u94 94) 96),(R (R Z5412 u117 117) u120 120),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6136,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3501,(R Z7595 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z780 u14 14),(R Z4870 u43 43),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 Z1853 100),(R Z5574 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2666,(R Z6340 u111 111),Z2666,Z2666⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4238 u86 86) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z5271 u86 86),Z1082,Z1082⟩,⟨Z2050,(R Z5802 u43 43),Z2050,Z2050⟩,⟨(R u57 Z3022 57),(R Z6692 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4419,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u96 Z1433 96),(R Z5364 u43 43),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u100 Z2273 100),Z5964,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3325,(R Z7249 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z620 u14 14),(R Z4777 u86 86),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1706,(R Z5470 u120 120),Z1706,Z1706⟩,⟨(R u57 Z2515 57),Z6188,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3610,(R Z7737 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z843 65),Z4888,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1869 100),(R Z5718 u43 43),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z6412 u28 28),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u86 86),(R (R Z5199 u43 43) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1928,(R Z5755 u43 43),Z1928,Z1928⟩,⟨Z2840,(R Z6534 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z291 78),Z4286,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u121 Z1277 121),(R Z5292 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),(R Z5824 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3105,(R (R Z6845 u28 28) u111 111),Z3105,Z3105⟩⟩,⟨⟨Z525,(R (R Z4607 u43 43) u117 117),Z525,Z525⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5384 u43 43),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2342 u111 111),Z6022,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3384,(R Z7446 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z696 78),Z4807,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1755,(R Z5499 u117 117),Z1755,Z1755⟩,⟨Z2607,(R Z6254 u28 28),Z2607,Z2607⟩,⟨Z3671,(R (R Z7766 u28 28) u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5218 u86 86) u117 117),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1966,Z5774,Z1966,Z1966⟩,⟨(R u57 Z2940 57),(R Z6568 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4311,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R (R Z5308 u86 86) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2183,Z5841,Z2183,Z2183⟩,⟨(R u126 Z3202 126),Z6897,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z553,Z4666,Z553,Z553⟩,⟨(R u96 Z1589 96),(R Z5400 u120 120),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2411,Z6084,Z2411,Z2411⟩,⟨Z3445,(R Z7527 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),Z4857,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1799 100),Z5560,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2652,(R Z6310 u28 28),Z2652,Z2652⟩,⟨Z3729,(R Z7852 u111 111),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4218 u43 43) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5259 u43 43) u86 86),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5790 u43 43),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),(R Z6644 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4390,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z5329,Z1392,Z1392⟩,⟨Z2255,(R Z5860 u120 120),Z2255,Z2255⟩,⟨(R u126 Z3291 126),(R Z7132 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z583,Z4707,Z583,Z583⟩,⟨(R u1 Z1672 1),(R Z5416 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,(R Z6160 u111 111),Z2495,Z2495⟩,⟨Z3519,(R Z7627 u111 111),Z3519,Z3519⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z4874 u43 43),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u100 Z1857 100),Z5579,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2677,Z6356,Z2677,Z2677⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R (R Z4243 u86 86) u120 120),Z141,Z141⟩,⟨(R u7 Z1143 7),(R Z5276 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2057 100),(R Z5806 u43 43),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z3045 121),Z6710,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4558,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5368,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2278,Z5974,Z2278,Z2278⟩,⟨Z3335,(R (R Z7254 u28 28) u111 111),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4781 u86 86) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1730,(R Z5474 u43 43),Z1730,Z1730⟩,⟨(R u57 Z2525 57),Z6200,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3632,(R Z7744 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z854 65),Z4892,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,(R Z5724 u43 43),Z1885,Z1885⟩,⟨(R (R Z2740 u54 54) u61 61),Z6428,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u20 20),(R Z5203 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5759 u43 43),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2868,(R Z6544 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z306 7),Z4294,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1288,(R Z5296 u86 86),Z1288,Z1288⟩,⟨Z2131,(R Z5828 u117 117),Z2131,Z2131⟩,⟨Z3119,Z6884,Z3119,Z3119⟩⟩,⟨⟨Z535,Z4622,Z535,Z535⟩,⟨Z1568,(R Z5388 u43 43),Z1568,Z1568⟩,⟨(R u126 Z2377 126),Z6032,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,(R (R Z7450 u28 28) u111 111),Z3390,Z3390⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4816,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1763,(R Z5504 u117 117),Z1763,Z1763⟩,⟨Z2612,Z6268,Z2612,Z2612⟩,⟨Z3677,(R Z7812 u111 111),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4030,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1005 84),(R Z5224 u86 86),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1973,Z5778,Z1973,Z1973⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6584,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4330,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,(R Z5312 u86 86),Z1372,Z1372⟩,⟨Z2188,Z5846,Z2188,Z2188⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6936 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z561,(R Z4679 u117 117),Z561,Z561⟩,⟨(R u96 Z1638 96),(R Z5404 u117 117),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2425,Z6104,Z2425,Z2425⟩,⟨Z3469,(R Z7568 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),Z4862,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1845 100),Z5564,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2658,Z6320,Z2658,Z2658⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4223 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R Z5263 u86 86),Z1044,Z1044⟩,⟨(R u71 Z2010 71),(R Z5794 u43 43),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2964 121),(R Z6662 u111 111),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z450,Z4402,Z450,Z450⟩,⟨Z1423,Z5333,Z1423,Z1423⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z5866 u120 120),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7160 u111 111),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z594,Z4730,Z594,Z594⟩,⟨(R u65 Z1692 65),Z5425,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2502 u111 111),Z6170,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3527,(R Z7645 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u78 Z797 78),(R Z4879 u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u100 Z1861 100),(R Z5583 u117 117),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u100 Z2695 100),Z6380,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4251 u86 86),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1149 7),(R (R Z5280 u43 43) u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R (R Z5811 u43 43) u117 117) u120 120),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u121 Z3055 121),(R Z6754 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4571,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u30 Z1449 30),Z5372,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u100 Z2283 100),(R Z5990 u28 28),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3352,(R Z7297 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z635 78),Z4788,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1738 u36 36),(R (R Z5478 u43 43) u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2547 121),Z6208,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,(R Z7750 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z871,Z4896,Z871,Z871⟩,⟨Z1897,Z5738,Z1897,Z1897⟩,⟨(R Z2745 u61 61),Z6448,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z945 84),(R Z5207 u86 86),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1953,Z5766,Z1953,Z1953⟩,⟨(R (R Z2876 u87 87) u120 120),(R Z6552 u28 28),(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4299 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1322,(R (R Z5300 u86 86) u120 120),Z1322,Z1322⟩,⟨Z2151,(R (R Z5832 u117 117) u120 120),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6888,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z543,Z4642,Z543,Z543⟩,⟨(R Z1577 u32 32),Z5392,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u126 Z2386 126),Z6044,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z7465 u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),(R Z4822 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1789 u36 36) u43 43),Z5544,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2623,Z6286,Z2623,Z2623⟩,⟨Z3696,(R Z7830 u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4042,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),(R Z5228 u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1977,Z5782,Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z6600,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4350,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R Z5318 u43 43),Z1379,Z1379⟩,⟨(R Z2236 u111 111),(R Z5851 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6995 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),Z4691,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u96 Z1642 96),(R Z5408 u117 117),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2459,Z6124,Z2459,Z2459⟩,⟨Z3475,(R Z7591 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z758,Z4866,Z758,Z758⟩,⟨(R u100 Z1849 100),(R Z5569 u120 120),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2662,Z6330,Z2662,Z2662⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4231 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117),(R Z5267 u86 86),(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117),(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117)⟩,⟨(R u71 Z2022 71),(R (R Z5798 u43 43) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6678 u111 111),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4410 u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1428 84),(R Z5337 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2269,(R Z5871 u117 117),Z2269,Z2269⟩,⟨Z3319,(R Z7205 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4773 u86 86),Z599,Z599⟩,⟨(R u65 Z1700 65),Z5430,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2506,Z6178,Z2506,Z2506⟩,⟨Z3564,Z7674,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z814 1),Z4884,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1865 100),Z5709,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6396,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4259,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1250 57),(R (R Z5284 u43 43) u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2093 57),(R (R Z5815 u43 43) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),(R Z6808 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨Z1485,Z5376,Z1485,Z1485⟩,⟨Z2291,Z6002,Z2291,Z2291⟩,⟨Z3359,(R Z7358 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z679 78),Z4792,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1743,(R Z5484 u117 117),Z1743,Z1743⟩,⟨Z2576,Z6216,Z2576,Z2576⟩,⟨Z3647,(R Z7754 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z888 u20 20),(R Z4900 u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1908,(R Z5744 u120 120),Z1908,Z1908⟩,⟨Z2826,Z6464,Z2826,Z2826⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z905 84),(R Z5194 u86 86),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5752,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2832,(R Z6484 u111 111),Z2832,Z2832⟩⟩,⟨⟨(R Z268 u14 14),(R Z4279 u43 43),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1271 121),(R (R Z5289 u86 86) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z5821,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6841 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4598 u43 43),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1498 u94 94),Z5381,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6016,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3378,Z7421,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z689 78),Z4797,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u100 Z1752 100),Z5493,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2593,Z6236,Z2593,Z2593⟩,⟨Z3665,(R (R Z7763 u28 28) u111 111),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5214 u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1961,(R Z5771 u120 120),Z1961,Z1961⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),(R Z6562 u28 28),(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4307,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R Z5305 u86 86),Z1341,Z1341⟩,⟨Z2171,Z5837,Z2171,Z2171⟩,⟨(R u126 Z3198 126),Z6894,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z548,(R Z4658 u117 117),Z548,Z548⟩,⟨(R u96 Z1583 96),Z5397,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6072,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3437,(R Z7523 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),Z4852,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1794 100),(R (R Z5556 u43 43) u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2634,Z6298,Z2634,Z2634⟩,⟨Z3713,(R Z7847 u111 111),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4209 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5233 u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u7 Z1990 7),(R Z5787 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z6632,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4367,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5324 u120 120),Z1389,Z1389⟩,⟨(R Z2241 u111 111),(R (R Z5857 u117 117) u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3260 u111 111),(R Z7072 u28 28),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z578,Z4702,Z578,Z578⟩,⟨Z1659,(R Z5413 u117 117),Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),Z6144,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3503,(R Z7596 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z4871 u43 43),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u100 Z1854 100),Z5575,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2667,Z6342,Z2667,Z2667⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4239 u86 86) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1084 30),(R (R Z5273 u86 86) u117 117),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2052 u36 36),(R (R Z5803 u43 43) u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3029 57),Z6694,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z476,Z4546,Z476,Z476⟩,⟨(R u84 Z1434 84),Z5365,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2275,Z5968,Z2275,Z2275⟩,⟨Z3326,(R Z7250 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z621 u14 14),(R Z4778 u86 86),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨(R u57 Z2516 57),(R Z6194 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3611,(R Z7739 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z845 65),Z4889,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1870 100),(R Z5720 u43 43),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2731,Z6416,Z2731,Z2731⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z5200 u86 86),Z917,Z917⟩,⟨Z1931,(R Z5756 u43 43),Z1931,Z1931⟩,⟨Z2842,(R Z6536 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z4287,(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R u121 Z1279 121),(R Z5293 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),(R Z5825 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3114,(R Z6846 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z526,(R (R Z4610 u43 43) u120 120),Z526,Z526⟩,⟨Z1553,(R Z5385 u43 43),Z1553,Z1553⟩,⟨(R Z2344 u111 111),Z6024,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3385,(R Z7447 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4808,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1756,(R Z5500 u120 120),Z1756,Z1756⟩,⟨Z2608,(R Z6256 u28 28),Z2608,Z2608⟩,⟨Z3672,(R (R Z7767 u28 28) u111 111),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4014 u43 43),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5219 u86 86) u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1969,(R Z5775 u117 117),Z1969,Z1969⟩,⟨(R u57 Z2941 57),Z6572,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4314,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),(R (R Z5309 u86 86) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2185,Z5842,Z2185,Z2185⟩,⟨(R u126 Z3204 126),(R Z6898 u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z555,Z4670,Z555,Z555⟩,⟨Z1592,Z5401,Z1592,Z1592⟩,⟨Z2415,(R Z6092 u111 111),Z2415,Z2415⟩,⟨Z3446,(R (R Z7528 u28 28) u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),(R Z4859 u43 43),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1805,Z5561,Z1805,Z1805⟩,⟨Z2655,(R Z6312 u28 28),Z2655,Z2655⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4219 u43 43) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R Z5260 u86 86),Z1027,Z1027⟩,⟨(R u7 Z1996 7),(R Z5791 u43 43),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6652,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4391,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z5330,Z1393,Z1393⟩,⟨Z2258,(R Z5861 u120 120),Z2258,Z2258⟩,⟨(R u126 Z3293 126),(R Z7133 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z585,(R Z4714 u117 117),Z585,Z585⟩,⟨(R u1 Z1674 1),Z5417,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2497,Z6162,Z2497,Z2497⟩,⟨Z3521,(R Z7630 u111 111),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z788 78),(R Z4875 u43 43),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u100 Z1858 100),Z5580,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6362 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3775⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4246 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1145 7),(R (R Z5277 u43 43) u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,(R (R Z5807 u43 43) u117 117),Z2058,Z2058⟩,⟨(R u121 Z3046 121),Z6712,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z480,Z4562,Z480,Z480⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5369 u117 117),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u100 Z2279 100),Z5978,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3337,(R Z7255 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z629 78),(R Z4782 u86 86),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1732,(R Z5475 u43 43),Z1732,Z1732⟩,⟨(R u121 Z2535 121),Z6202,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R (R Z7745 u28 28) u111 111),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z856 65),Z4893,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,(R Z5729 u120 120),Z1888,Z1888⟩,⟨(R (R Z2741 u54 54) u61 61),Z6432,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z941 u20 20),(R (R Z5204 u86 86) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5760 u43 43),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),(R Z6546 u28 28),(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4295,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u30 Z1294 30),(R Z5297 u86 86),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2136,(R Z5829 u120 120),Z2136,Z2136⟩,⟨Z3120,Z6885,Z3120,Z3120⟩⟩,⟨⟨Z538,Z4630,Z538,Z538⟩,⟨Z1571,(R Z5389 u43 43),Z1571,Z1571⟩,⟨(R u126 Z2380 126),Z6034,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,(R Z7451 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4819,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1765,(R Z5505 u117 117),Z1765,Z1765⟩,⟨Z2613,Z6272,Z2613,Z2613⟩,⟨Z3689,Z7817,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4031,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5225 u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1974,(R Z5779 u117 117),Z1974,Z1974⟩,⟨(R u121 Z2949 121),(R Z6592 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,(R Z4334 u43 43),Z387,Z387⟩,⟨Z1373,Z5313,Z1373,Z1373⟩,⟨Z2219,(R Z5848 u117 117),Z2219,Z2219⟩,⟨Z3211,(R Z6949 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z564,(R Z4682 u120 120),Z564,Z564⟩,⟨(R u96 Z1639 96),(R Z5405 u120 120),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2426 u43 43),Z6110,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3470,(R Z7588 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z745 71),Z4863,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1846 100),Z5565,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2659,Z6322,Z2659,Z2659⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4225 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,(R (R Z5264 u86 86) u117 117),Z1049,Z1049⟩,⟨(R u71 Z2013 71),(R Z5795 u43 43),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6664 u111 111),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z456,Z4403,Z456,Z456⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5334,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z5867 u120 120),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7178 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z596,(R Z4768 u86 86),Z596,Z596⟩,⟨(R u65 Z1694 65),Z5426,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2503 u111 111),Z6172,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3528,(R Z7648 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4880 u120 120),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u100 Z1862 100),(R Z5584 u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u84 Z2696 84),(R Z6390 u111 111),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3782⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4254,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1235,(R (R (R Z5281 u43 43) u86 86) u117 117),Z1235,Z1235⟩,⟨Z2083,(R (R Z5812 u43 43) u117 117),Z2083,Z2083⟩,⟨(R u121 Z3056 121),(R Z6769 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4573 u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u30 Z1450 30),(R Z5373 u43 43),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u100 Z2285 100),(R Z5992 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3353,(R Z7310 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z641,Z4789,Z641,Z641⟩,⟨(R u100 Z1739 100),(R Z5480 u43 43),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2548 121),Z6210,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R (R Z7751 u28 28) u111 111),Z3642,Z3642⟩⟩,⟨⟨Z882,Z4897,Z882,Z882⟩,⟨Z1898,(R Z5740 u120 120),Z1898,Z1898⟩,⟨(R u126 Z2815 126),(R Z6454 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z947 84),(R Z5208 u86 86),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1954,Z5767,Z1954,Z1954⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6554 u28 28),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4301 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1336 u94 94),(R Z5301 u86 86),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5833 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6889,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z544,Z4646,Z544,Z544⟩,⟨(R Z1578 u32 32),(R Z5393 u117 117),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2388 126),Z6052,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,Z7488,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R Z4823 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5548 u120 120),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2625,Z6288,Z2625,Z2625⟩,⟨Z3707,(R Z7831 u111 111),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4046,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1011 84),(R Z5229 u86 86),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1981 7),(R (R Z5783 u117 117) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z6604,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4354 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z5319,Z1384,Z1384⟩,⟨(R Z2237 u111 111),Z5852,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6996 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z573,(R Z4694 u117 117),Z573,Z573⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5409 u120 120),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2461,(R Z6130 u28 28),Z2461,Z2461⟩,⟨Z3491,(R Z7592 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z765,Z4867,Z765,Z765⟩,⟨(R u100 Z1850 100),Z5571,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2663,Z6332,Z2663,Z2663⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4234 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1074 u69 69) u86 86) u117 117),(R (R Z5268 u43 43) u86 86),(R (R (R Z1074 u69 69) u86 86) u117 117),(R (R (R Z1074 u69 69) u86 86) u117 117)⟩,⟨(R Z2024 u111 111),(R (R Z5799 u43 43) u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3018,(R Z6680 u111 111),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z467 78),Z4414,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1429 84),Z5338,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u100 Z2270 100),(R Z5872 u120 120),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3321,(R Z7217 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z612,(R Z4774 u86 86),Z612,Z612⟩,⟨(R u65 Z1701 65),Z5459,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z6180,Z2507,Z2507⟩,⟨Z3572,Z7687,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z817 1),(R Z4885 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1866 100),Z5710,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 Z2706 100),Z6400,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4271,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5285 u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2100 57),(R Z5816 u43 43),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3060 121),(R Z6815 u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z496,Z4586,Z496,Z496⟩,⟨Z1487,Z5377,Z1487,Z1487⟩,⟨Z2295,Z6004,Z2295,Z2295⟩,⟨Z3372,(R (R Z7359 u28 28) u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z680 78),Z4793,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1744,(R Z5485 u120 120),Z1744,Z1744⟩,⟨(R (R Z2581 u54 54) u58 58),Z6218,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3649,(R (R Z7756 u28 28) u111 111),Z3649,Z3649⟩⟩,⟨⟨(R u84 Z892 84),(R Z4901 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1919 u69 69),Z5745,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2827,Z6468,Z2827,Z2827⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),(R Z5197 u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1924,(R Z5753 u43 43),Z1924,Z1924⟩,⟨Z2836,Z6488,Z2836,Z2836⟩⟩,⟨⟨(R Z269 u14 14),Z4282,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u121 Z1274 121),(R Z5290 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z5822,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6843 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4602 u43 43),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5382 u43 43),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6018 u111 111),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3380,(R Z7424 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z691 78),Z4798,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u100 Z1753 100),Z5497,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2602,Z6244,Z2602,Z2602⟩,⟨Z3666,(R Z7764 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z998 84),(R Z5215 u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1962,Z5772,Z1962,Z1962⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),(R Z6564 u28 28),(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),Z4309,(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87)⟩,⟨Z1358,(R Z5306 u86 86),Z1358,Z1358⟩,⟨Z2175,Z5838,Z2175,Z2175⟩,⟨(R u126 Z3200 126),Z6895,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z550,(R Z4659 u117 117),Z550,Z550⟩,⟨(R u96 Z1585 96),Z5398,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2404,Z6076,Z2404,Z2404⟩,⟨Z3441,(R Z7524 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),Z4853,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1796 100),(R Z5558 u43 43),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2635,Z6300,Z2635,Z2635⟩,⟨Z3725,(R Z7849 u111 111),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4211 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1016 84),(R Z5234 u86 86),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u7 Z1992 7),Z5788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),Z6636,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4382,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z5325,Z1390,Z1390⟩,⟨Z2242,(R Z5858 u117 117),Z2242,Z2242⟩,⟨(R Z3261 u111 111),(R Z7097 u28 28),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z579,Z4703,Z579,Z579⟩,⟨(R u1 Z1663 1),(R Z5414 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6148,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3505,(R Z7615 u111 111),Z3505,Z3505⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4872 u43 43) u117 117),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1855 100),(R Z5577 u117 117),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2668,Z6348,Z2668,Z2668⟩,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4241 u86 86) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1099 u24 24) u54 54),(R (R Z5274 u86 86) u120 120),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R Z2053 u36 36),(R (R Z5804 u43 43) u120 120),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3031 57),(R Z6704 u111 111),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4554 u43 43),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z1435 84),Z5366,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u100 Z2276 100),Z5970,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3327,(R Z7252 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z623 u14 14),(R Z4779 u86 86),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1720,Z5472,Z1720,Z1720⟩,⟨(R u57 Z2518 57),(R Z6196 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R Z7742 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),(R Z4890 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R (R Z5722 u43 43) u120 120),Z1871,Z1871⟩,⟨Z2735,Z6420,Z2735,Z2735⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R Z5201 u86 86),Z935,Z935⟩,⟨Z1937,(R (R Z5757 u43 43) u117 117),Z1937,Z1937⟩,⟨Z2848,(R Z6538 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z304 7),Z4290,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R (R Z5294 u86 86) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z5826,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3117,(R Z6847 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z529,(R Z4614 u43 43),Z529,Z529⟩,⟨Z1564,(R (R Z5386 u43 43) u117 117),Z1564,Z1564⟩,⟨(R Z2345 u111 111),Z6028,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3386,(R Z7448 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4810 u120 120),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1757,Z5502,Z1757,Z1757⟩,⟨Z2610,Z6260,Z2610,Z2610⟩,⟨Z3674,(R Z7768 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4022,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5220 u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1971,(R Z5776 u120 120),Z1971,Z1971⟩,⟨(R u57 Z2945 57),Z6576,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4315,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1365 u28 28),(R (R Z5310 u86 86) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2186,(R Z5844 u120 120),Z2186,Z2186⟩,⟨(R u126 Z3205 126),Z6899,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z557,Z4674,Z557,Z557⟩,⟨(R Z1605 u87 87),Z5402,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R Z2422 u43 43),Z6100,(R Z2422 u43 43),(R Z2422 u43 43)⟩,⟨Z3447,(R Z7529 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z736 71),Z4860,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1808,(R Z5562 u117 117),Z1808,Z1808⟩,⟨Z2656,Z6314,Z2656,Z2656⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4221 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R Z5261 u86 86),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R (R Z5792 u43 43) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6656,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4398,Z436,Z436⟩,⟨(R u96 Z1421 96),(R Z5331 u43 43),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2261,Z5862,Z2261,Z2261⟩,⟨(R u126 (R u96 Z3294 96) 126),(R Z7135 u28 28),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨Z587,(R Z4722 u120 120),Z587,Z587⟩,⟨(R u1 Z1675 1),(R Z5422 u43 43),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2498,Z6164,Z2498,Z2498⟩,⟨Z3522,(R Z7631 u111 111),Z3522,Z3522⟩⟩,⟨⟨(R u96 Z790 96),Z4876,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1859 100),(R (R Z5581 u117 117) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6368,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3776⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4247 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1146 7),(R (R Z5278 u43 43) u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2061 100),(R (R Z5808 u43 43) u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z3047 121),Z6713,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z481,Z4566,Z481,Z481⟩,⟨(R u96 Z1439 96),(R Z5370 u120 120),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2281,Z5980,Z2281,Z2281⟩,⟨Z3341,Z7279,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z631 78),(R Z4783 u86 86),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1734 u36 36),(R Z5476 u43 43),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2541 121),Z6204,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R Z7746 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z859,(R Z4894 u117 117),Z859,Z859⟩,⟨Z1893,Z5736,Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6440 u111 111),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),(R (R Z5205 u86 86) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1951,Z5762,Z1951,Z1951⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6548 u28 28),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4297 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u30 Z1305 30),(R Z5298 u86 86),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2140,Z5830,Z2140,Z2140⟩,⟨Z3121,Z6886,Z3121,Z3121⟩⟩,⟨⟨Z540,Z4631,Z540,Z540⟩,⟨Z1572,Z5390,Z1572,Z1572⟩,⟨(R u126 Z2382 126),Z6036,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,Z7459,Z3413,Z3413⟩⟩,⟨⟨Z705,Z4820,Z705,Z705⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z5507 u120 120),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2619,Z6276,Z2619,Z2619⟩,⟨Z3690,Z7819,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4034 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5226 u43 43) u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1975,(R Z5780 u120 120),Z1975,Z1975⟩,⟨(R u121 Z2950 121),Z6594,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4338,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z5316,Z1375,Z1375⟩,⟨Z2224,(R Z5849 u117 117),Z2224,Z2224⟩,⟨Z3231,(R Z6961 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z569 u28 28),Z4686,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u96 (R u88 Z1640 88) 96),Z5406,(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,⟨(R Z2427 u43 43),Z6112,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3471,(R Z7589 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),(R Z4864 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1847 100),Z5566,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2660,Z6324,Z2660,Z2660⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4226 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R Z5265 u86 86) u120 120),(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨(R u71 Z2016 71),(R Z5796 u43 43),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6668,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z460,(R Z4406 u117 117),Z460,Z460⟩,⟨(R u96 Z1426 96),Z5335,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2267 u36 36) u43 43),Z5868,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3317,(R Z7192 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z597,(R Z4769 u86 86),Z597,Z597⟩,⟨(R u65 Z1695 65),(R Z5427 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2504 u111 111),Z6174,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3533,(R (R Z7649 u28 28) u111 111),Z3533,Z3533⟩⟩,⟨⟨(R u96 Z803 96),Z4881,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1863 100),(R Z5585 u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2700 100),(R Z6392 u111 111),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3784⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4255,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u57 Z1239 57),(R (R (R Z5282 u43 43) u86 86) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R (R Z5813 u43 43) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3057 121),(R Z6783 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z486,(R Z4575 u117 117),Z486,Z486⟩,⟨(R u30 Z1455 30),Z5374,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u100 Z2286 100),Z5994,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3355,(R Z7322 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z644,(R Z4790 u43 43),Z644,Z644⟩,⟨(R u100 Z1740 100),Z5482,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2556 u117 117),Z6212,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3644,(R Z7752 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z883,(R (R Z4898 u117 117) u120 120),Z883,Z883⟩,⟨Z1899,Z5741,Z1899,Z1899⟩,⟨(R (R (R Z2821 u86 86) u117 117) u120 120),(R Z6456 u28 28),(R (R (R Z2821 u86 86) u117 117) u120 120),(R (R (R Z2821 u86 86) u117 117) u120 120)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z952 84),(R Z5211 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1956,Z5768,Z1956,Z1956⟩,⟨Z2884,(R Z6556 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z317 7),(R Z4302 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1337 u94 94),(R Z5302 u86 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5834 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z545,Z4650,Z545,Z545⟩,⟨Z1579,(R Z5394 u120 120),Z1579,Z1579⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6056,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3427,(R Z7491 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),Z4824,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1791 u43 43),(R Z5551 u43 43),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2629,Z6292,Z2629,Z2629⟩,⟨Z3708,Z7832,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4191 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1012 84),(R Z5230 u86 86),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1984 7),(R Z5784 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2954 121),(R Z6620 u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4358 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z5320,Z1385,Z1385⟩,⟨(R Z2238 u111 111),(R Z5853 u117 117),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6999 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z574,(R Z4695 u117 117),Z574,Z574⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5410,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2463,(R Z6132 u28 28),Z2463,Z2463⟩,⟨Z3498,(R Z7593 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z776,(R Z4868 u43 43),Z776,Z776⟩,⟨(R u100 Z1851 100),Z5572,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2664,Z6334,Z2664,Z2664⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4235 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5269 u86 86),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2030,(R Z5800 u43 43),Z2030,Z2030⟩,⟨(R u57 Z3019 57),Z6684,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z470,Z4415,Z470,Z470⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5339,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2271,Z5958,Z2271,Z2271⟩,⟨Z3322,(R Z7224 u111 111),Z3322,Z3322⟩⟩,⟨⟨Z615,(R (R Z4775 u43 43) u86 86),Z615,Z615⟩,⟨(R u65 Z1703 65),Z5467,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6182,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,(R Z7733 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),(R Z4886 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1867 100),Z5715,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u84 Z2707 84),Z6404,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4274,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5286 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2102 57),Z5817,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3069,(R Z6819 u28 28),Z3069,Z3069⟩⟩,⟨⟨Z499,(R Z4590 u43 43),Z499,Z499⟩,⟨(R Z1495 u94 94),(R Z5378 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2306,Z6008,Z2306,Z2306⟩,⟨Z3373,Z7384,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z682 78),Z4794,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1746,Z5487,Z1746,Z1746⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6224 u111 111),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3651,(R Z7759 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u84 Z894 84),(R Z4902 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z5747 u117 117) u120 120),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2828,Z6472,Z2828,Z2828⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z910,(R Z5198 u86 86),Z910,Z910⟩,⟨Z1925,(R Z5754 u43 43),Z1925,Z1925⟩,⟨Z2839,Z6492,Z2839,Z2839⟩⟩,⟨⟨Z270,Z4283,Z270,Z270⟩,⟨(R u121 Z1276 121),(R Z5291 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),Z5823,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6844 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z522,(R Z4603 u43 43),Z522,Z522⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5383 u43 43),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6020 u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,(R Z7445 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z693 78),Z4803,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u100 Z1754 100),Z5498,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2605,Z6248,Z2605,Z2605⟩,⟨Z3670,(R Z7765 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3994,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z999 84),(R Z5216 u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1963,Z5773,Z1963,Z1963⟩,⟨(R u57 Z2939 57),(R Z6566 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4310,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5307 u86 86) u117 117) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2177,(R Z5840 u120 120),Z2177,Z2177⟩,⟨(R u126 Z3201 126),Z6896,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z551,(R Z4662 u120 120),Z551,Z551⟩,⟨(R u96 Z1586 96),(R Z5399 u117 117),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2405,Z6080,Z2405,Z2405⟩,⟨Z3443,(R Z7526 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),Z4854,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1797 100),Z5559,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2651,Z6304,Z2651,Z2651⟩,⟨Z3727,(R Z7850 u111 111),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4214 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1020 84),(R Z5258 u86 86),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1993 7),(R Z5789 u43 43),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),(R Z6642 u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4386 u43 43),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5326,Z1391,Z1391⟩,⟨Z2254,(R Z5859 u117 117),Z2254,Z2254⟩,⟨(R Z3263 u111 111),(R Z7104 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z581,Z4706,Z581,Z581⟩,⟨(R u1 Z1666 1),(R Z5415 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2491,Z6152,Z2491,Z2491⟩,⟨Z3506,Z7619,Z3506,Z3506⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4873 u43 43) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u100 Z1856 100),(R Z5578 u120 120),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2671,Z6350,Z2671,Z2671⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4242 u86 86) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5275 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u36 36),(R Z5805 u43 43),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3033 57),(R Z6708 u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4555 u43 43),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1436,Z5367,Z1436,Z1436⟩,⟨(R u100 Z2277 100),Z5972,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3328,(R Z7253 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z625,(R (R Z4780 u86 86) u117 117),Z625,Z625⟩,⟨Z1729,(R Z5473 u43 43),Z1729,Z1729⟩,⟨(R u57 Z2524 57),Z6198,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3620,(R Z7743 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),(R Z4891 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R Z5723 u43 43),Z1879,Z1879⟩,⟨Z2738,Z6424,Z2738,Z2738⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z938 u20 20),(R Z5202 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5758 u43 43) u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2850,(R Z6542 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z305 7),Z4291,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1282,(R (R Z5295 u86 86) u120 120),Z1282,Z1282⟩,⟨(R u121 Z2128 121),Z5827,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3118,Z6883,Z3118,Z3118⟩⟩,⟨⟨Z531,(R Z4618 u43 43),Z531,Z531⟩,⟨Z1566,(R (R Z5387 u43 43) u120 120),Z1566,Z1566⟩,⟨Z2346,Z6030,Z2346,Z2346⟩,⟨Z3388,(R Z7449 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4811,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1758,(R (R Z5503 u117 117) u120 120),Z1758,Z1758⟩,⟨Z2611,Z6264,Z2611,Z2611⟩,⟨Z3675,(R Z7809 u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4026,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1004 84),(R Z5221 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1972,Z5777,Z1972,Z1972⟩,⟨(R u57 Z2947 57),Z6580,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4326,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1366 u28 28),(R (R Z5311 u86 86) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2187,Z5845,Z2187,Z2187⟩,⟨(R u126 Z3207 126),Z6900,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z559,Z4675,Z559,Z559⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5403,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R Z2423 u43 43),Z6102,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3449,Z7566,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z739 71),Z4861,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1817,(R Z5563 u120 120),Z1817,Z1817⟩,⟨Z2657,Z6316,Z2657,Z2657⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4222 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,(R Z5262 u86 86),Z1038,Z1038⟩,⟨(R u71 Z2007 71),(R (R Z5793 u43 43) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z6658,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,Z4399,Z440,Z440⟩,⟨(R u84 Z1422 84),Z5332,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2263 u36 36) u43 43),(R Z5864 u117 117),(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨(R u126 Z3302 126),(R Z7155 u111 111),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z593,(R Z4726 u120 120),Z593,Z593⟩,⟨(R u65 Z1689 65),Z5423,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u111 111),Z6168,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3524,(R Z7643 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4877,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u100 Z1860 100),(R Z5582 u117 117),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2694,Z6376,Z2694,Z2694⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4249 u86 86),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1148 7),(R (R Z5279 u43 43) u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2067 100),(R Z5810 u43 43),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z3048 121),(R Z6738 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z483 78),Z4570,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1447,Z5371,Z1447,Z1447⟩,⟨(R u100 Z2282 100),Z5984,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3351,(R Z7287 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z632 78),Z4784,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1735 u36 36),(R (R Z5477 u43 43) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2542 121),Z6206,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3637,(R Z7749 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z864,(R Z4895 u120 120),Z864,Z864⟩,⟨Z1894,Z5737,Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),Z6442,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R Z5206 u86 86),Z943,Z943⟩,⟨Z1952,(R Z5764 u117 117),Z1952,Z1952⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),(R Z6550 u28 28),(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4298 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5299 u86 86) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2145,Z5831,Z2145,Z2145⟩,⟨Z3123,Z6887,Z3123,Z3123⟩⟩,⟨⟨Z541,(R Z4638 u120 120),Z541,Z541⟩,⟨(R Z1574 u32 32),Z5391,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6040,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3415,Z7464,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),Z4821,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1788 u36 36),(R Z5539 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2620,(R Z6284 u111 111),Z2620,Z2620⟩,⟨Z3691,(R Z7824 u111 111),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4038 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z5227 u86 86),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1976,Z5781,Z1976,Z1976⟩,⟨(R u121 Z2951 121),Z6596,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4346,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,Z5317,Z1378,Z1378⟩,⟨Z2225,(R Z5850 u120 120),Z2225,Z2225⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6993 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z570 u28 28),Z4690,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u96 (R u88 Z1641 88) 96),Z5407,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨Z2454,Z6120,Z2454,Z2454⟩,⟨Z3472,(R Z7590 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z754 u111 111),(R Z4865 u120 120),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u100 Z1848 100),(R Z5568 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2661,Z6328,Z2661,Z2661⟩,Z3752⟩⟩,⟨⟨⟨Z88,(R Z4227 u86 86),Z88,Z88⟩,⟨(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117),(R Z5266 u86 86),(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117),(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117)⟩,⟨(R u71 Z2019 71),(R Z5797 u43 43),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6672,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4407 u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1427 96),(R Z5336 u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2268 u36 36),(R (R Z5869 u117 117) u120 120),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3318,Z7200,Z3318,Z3318⟩⟩,⟨⟨Z598,(R Z4770 u86 86),Z598,Z598⟩,⟨(R u65 Z1698 65),(R Z5428 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2505 u111 111),Z6176,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3534,(R Z7650 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z811,Z4883,Z811,Z811⟩,⟨(R u100 Z1864 100),(R Z5708 u43 43),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u84 Z2701 84),Z6394,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3789⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4258,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u57 Z1248 57),(R (R Z5283 u43 43) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2091 57),(R (R Z5814 u43 43) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3058 121),(R Z6796 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z490,(R Z4578 u120 120),Z490,Z490⟩,⟨Z1461,Z5375,Z1461,Z1461⟩,⟨(R u100 Z2288 100),Z5996,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3357,(R Z7357 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z651 u69 69),Z4791,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u100 Z1741 100),Z5483,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2560,Z6214,Z2560,Z2560⟩,⟨Z3645,(R Z7753 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z884,(R Z4899 u117 117),Z884,Z884⟩,⟨Z1902,Z5742,Z1902,Z1902⟩,⟨Z2825,Z6460,Z2825,Z2825⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3939 u43 43),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z5212 u86 86),Z958,Z958⟩,⟨Z1957,Z5769,Z1957,Z1957⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z6558 u28 28) u111 111),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4303 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1339 u94 94),(R (R Z5303 u86 86) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5835 u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3195 126),Z6892,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z546,Z4654,Z546,Z546⟩,⟨(R u96 Z1580 96),Z5395,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2391 126),(R Z6062 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3428,(R Z7502 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),Z4825,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1792 100),(R Z5552 u43 43),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2630,Z6294,Z2630,Z2630⟩,⟨Z3710,Z7833,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4195 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5231 u86 86) u117 117),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u7 Z1986 7),(R Z5785 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z6622,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4362,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,Z5321,Z1387,Z1387⟩,⟨Z2239,(R Z5854 u120 120),Z2239,Z2239⟩,⟨(R Z3258 u111 111),Z7023,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z576,(R Z4698 u120 120),Z576,Z576⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5411,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨Z2472,Z6134,Z2472,Z2472⟩,⟨Z3500,(R (R Z7594 u28 28) u111 111),Z3500,Z3500⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4869 u43 43),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u100 Z1852 100),(R Z5573 u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2665,(R Z6338 u111 111),Z2665,Z2665⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4237 u86 86) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1081 30),(R Z5270 u86 86),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2044,(R Z5801 u43 43),Z2044,Z2044⟩,⟨(R u57 Z3020 57),Z6688,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4418,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1432 96),Z5363,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2272,Z5962,Z2272,Z2272⟩,⟨Z3323,(R Z7228 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z618,(R Z4776 u86 86),Z618,Z618⟩,⟨(R u65 Z1704 65),(R Z5469 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6184,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,(R Z7734 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z840 65),Z4887,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1868 100),Z5716,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z6410 u28 28),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4277 u43 43),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1268 121),(R Z5287 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2112 121),(R Z5819 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,(R Z6839 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z514,(R Z4594 u43 43),Z514,Z514⟩,⟨(R Z1496 u94 94),(R Z5379 u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2310,Z6012,Z2310,Z2310⟩,⟨Z3375,(R Z7401 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z683 78),(R Z4795 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u100 Z1749 100),Z5488,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6226,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3661,(R (R Z7760 u28 28) u111 111),Z3661,Z3661⟩⟩,⟨⟨Z899,Z4903,Z899,Z899⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5748 u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2829,Z6476,Z2829,Z2829⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35465 ok35465)
