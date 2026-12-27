import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s42366 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 720658410730946582) (lf 90117)) (node (lf 15100813471) (lf 1117015861950873696) (lf 15100813471) (lf 15100813471)) (node (lf 14027382981) (lf 8634103139577201721384) (lf 14027382981) (lf 14027382981)) (node (lf 108203214782563847118798918) (lf 8855473099850629562452) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11342651529) (lf 3457393) (lf 8781442906086034505770) (lf 11342651529)) (node (lf 26940786663433) (lf 1053925882802372632) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 1080989262411497516) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058063) (lf 936838890701586468) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879587985) (lf 119856096296988) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 100066832744476) (lf 16040452267) (lf 16040452267)) (node (lf 16577716375) (lf 1053968763756265524) (lf 16577716375) (lf 16577716375)) (node (lf 2089207) (lf 7453250292487068925960) (lf 2089207) (lf 2089207))) (node (node (lf 5972959257) (lf 136347495333899) (lf 5972959257) (lf 5972959257)) (node (lf 12819292335) (lf 1117024657037197340) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 1008918473160097850) (lf 17114603743) (lf 17114603743)) (node (lf 3162395) (lf 7969759128750899150860) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3391829) (lf 7969741122048971030554) (lf 1204359)) (node (lf 15235080355) (lf 1117021359777448042) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 112155286732844) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 9371981937213971415130) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 7969930299621600002122) (lf 81000833945388945089052676)) (node (lf 97318121824421) (lf 954846689523875864) (lf 97318121824421) (lf 97318121824421)) (node (lf 16174948557) (lf 126456051843124) (lf 16174948557) (lf 16174948557)) (node (lf 9372022478413690945710) (lf 7969624018563054534664) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161240211) (lf 918826692289069096) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 12214239260) (lf 16174686383) (lf 16174686383)) (node (lf 1549304248956297240) (lf 128655075131450) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1007723) (lf 8191264170624869285896) (lf 1007723) (lf 1007723))) (node (node (lf 85231410240267290920763402) (lf 128655075401834) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570601027) (lf 954855485616848936) (lf 5570601027) (lf 5570601027)) (node (lf 53332287299617) (lf 1080987063388209210) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 675621314945531924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 8781442900588476366880) (lf 4630814725)) (node (lf 125905424130181) (lf 756688304174596120) (lf 125905424130181) (lf 125905424130181)) (node (lf 1679437) (lf 128655075131436) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 9372026976508780085344) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 83572212203544) (lf 1187979) (lf 1187979)) (node (lf 90067113590792198824411146) (lf 8412670144302153367576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 1008918473160097844) (lf 14295916691) (lf 14295916691)) (node (lf 974965) (lf 5903651732698609958920) (lf 974965) (lf 974965))) (node (node (lf 954846693886673028) (lf 9328607276) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 125356540198940) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711884953) (lf 1035944474742407252) (lf 16711884953) (lf 16711884953)) (node (lf 140203706269886) (lf 7674512144379207122956) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214846491) (lf 131950724382778) (lf 2214846491) (lf 2214846491)) (node (lf 46734412128261) (lf 1053942379637981224) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778806339) (lf 8265096220299510841420) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 6125057704176870785044) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3309929) (lf 7969786163542802956324) (lf 1122439)) (node (lf 100617059377319) (lf 981868287690637336) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465227) (lf 1035940071326973996) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574827) (lf 9372063008604333998182) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214731789) (lf 1026904284635267083) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 8634103130781108699160) (lf 3288719403) (lf 3288719403)) (node (lf 118761551708356) (lf 1035947767908483124) (lf 118761551708356) (lf 118761551708356)) (node (lf 1859763) (lf 7010501413119470108680) (lf 1859763) (lf 1859763))) (node (node (lf 12282224791) (lf 12214951988) (lf 12282224791) (lf 12282224791)) (node (lf 8120508441) (lf 1035947767908483100) (lf 8120508441) (lf 8120508441)) (node (lf 999919527894007962) (lf 1144037462869262432) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 7453178237092054122508) (lf 3326217) (lf 3326217))) (node (node (lf 14966579355) (lf 1026937272601968724) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 8486457129393218813992) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604255219359170628) (lf 9150639015030982262860) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391803) (lf 7231916391796985692180) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 6494019608349008805910) (lf 155659)) (node (lf 15100813457) (lf 1053967666459263076) (lf 15100813457) (lf 15100813457)) (node (lf 14027382921) (lf 8634112146776456478760) (lf 14027382921) (lf 14027382921)) (node (lf 131407143526567) (lf 9150639019429028773972) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 221195) (lf 3252619) (lf 972870984980430890) (lf 221195)) (node (lf 57727112241161) (lf 100065759150104) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125297862) (lf 1117019159478976556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485287) (lf 999913474338046032) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1204243) (lf 123154631229468) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1026913080728420380) (lf 1450033) (lf 1450033)) (node (lf 1108007568621060246) (lf 1080992560946430004) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2023607) (lf 8781415865796572561416) (lf 2023607) (lf 2023607))) (node (node (lf 88520954929289) (lf 139647305891892) (lf 88520954929289) (lf 88520954929289)) (node (lf 17114325151) (lf 100066832777256) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 1144026463994478650) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 792710507210866700) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3178841) (lf 8781415875692177211418) (lf 1597579)) (node (lf 1351717) (lf 83565836730392) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 126450682724396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243881) (lf 9372026973210245202010) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 918813498284261508) (lf 3359103) (lf 8781623070961850581072) (lf 918813498284261508)) (node (lf 792726454291169416) (lf 1035911484024504344) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132505178579089) (lf 139650191573044) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856716849) (lf 5903624711100845686792) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190509587) (lf 1035920282600914984) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686353) (lf 123151745187868) (lf 16174686353) (lf 16174686353)) (node (lf 14564368537) (lf 954875283403079756) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 1071931485487693832) (lf 2089087) (lf 2089087))) (node (node (lf 119857371897994) (lf 136351656640519) (lf 119857371897994) (lf 119857371897994)) (node (lf 13624713411) (lf 1035920280117477416) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 1080989262411497530) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309863) (lf 6272586620770541846548) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3375461) (lf 8191264183819008819232) (lf 13221568645)) (node (lf 1026913085091496068) (lf 8264898033328603856920) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388872717) (lf 112155286781996) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355992207350703931434) (lf 9150621013826612281444) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1695889) (lf 100065759780888) (lf 1695889) (lf 1695889)) (node (lf 1053937981793255562) (lf 9371900836136794882072) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569923) (lf 1080976068271767604) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 6493947543058389352456) (lf 974899) (lf 974899))) (node (node (lf 10256524826167014998022) (lf 119856096297004) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135802505322663) (lf 136351656640540) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844703002698) (lf 1144030865799495764) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195139) (lf 8781316788803793485836) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 139647305891898) (lf 2080595991) (lf 2080595991)) (node (lf 11953940565910645915652) (lf 1026913080728567848) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772459235) (lf 9150539935839179931724) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 7231862348601457147924) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3441003) (lf 8781415882289246978086) (lf 1122313)) (node (lf 127005875364007) (lf 1053925882802307096) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 1008922871206674476) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 9372063014101892137072) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 1035911486507892760) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 8634112137980363456536) (lf 3154468903) (lf 3154468903)) (node (lf 118761551593620) (lf 1144034160575987764) (lf 118761551593620) (lf 118761551593620)) (node (lf 958565) (lf 738665112659066888) (lf 958565) (lf 958565))) (node (node (lf 1677910037) (lf 116557561364532) (lf 1677910037) (lf 1677910037)) (node (lf 171531867324440) (lf 1035951066443415580) (lf 171531867324440) (lf 171531867324440)) (node (lf 69825498701903) (lf 1117018064128245860) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 6272613637970259607564) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843104918) (lf 1008926172358901850) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 9371900844932887904296) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 9150566961834990714964) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 855765300040679444) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 7231844337501482516506) (lf 548883)) (node (lf 2885984291) (lf 1117018061242564708) (lf 2885984291) (lf 2885984291)) (node (lf 14564237449) (lf 8855491090059883266088) (lf 14564237449) (lf 14564237449)) (node (lf 131407143297191) (lf 9372062998708729348180) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 3449251) (lf 8781623053369664536624) (lf 1269899)) (node (lf 2751766537) (lf 1008906382290452504) (lf 2751766537) (lf 2751766537)) (node (lf 12396644407632502292496) (lf 1144046255204073516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203773485231) (lf 5534653800828964536328) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 136348770959388) (lf 10134659219) (lf 10134659219)) (node (lf 62125695639569) (lf 3490021404) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777753) (lf 1144046255204073524) (lf 1777753) (lf 1777753)) (node (lf 8121032793) (lf 7969849198544423469064) (lf 8121032793) (lf 8121032793))) (node (node (lf 7969714099905612644488) (lf 116560447496276) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564849) (lf 1008898681950535720) (lf 1564849) (lf 1564849)) (node (lf 140202699612319) (lf 1117009263874179130) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178785) (lf 7969903243938975268876) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 8191291202118238208026) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 1026904284635299864) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206375243971) (lf 139646432870444) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500738601) (lf 9150612004428334268512) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385041) (lf 3506559) (lf 1071978764487688286) (lf 385041)) (node (lf 96768366002312) (lf 7822338305145354944536) (lf 96768366002312) (lf 96768366002312)) (node (lf 8855446076609906966672) (lf 123151745237044) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1657386792661942320) (lf 8781316786604770230280) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 29139004465157) (lf 1080956278874701864) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557187619) (lf 131948911951900) (lf 3557187619) (lf 3557187619)) (node (lf 1777817) (lf 1035940076695896140) (lf 1777817) (lf 1777817)) (node (lf 14093884496544902398014) (lf 6051198665889813790732) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143888236557) (lf 139650191679614) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 1144006672784982056) (lf 14161600707) (lf 14161600707)) (node (lf 123709958062288) (lf 1117019159478976570) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195179) (lf 693635713455046676) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3506533) (lf 1071944679627227168) (lf 11074183301)) (node (lf 56628003282983) (lf 8855193843688383250456) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495239061920055308) (lf 125351036928044) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 129207851638955) (lf 9371999957110039068772) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302663) (lf 918817896196046872) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 9371927857734559154200) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 1008922871206674484) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 7969687068957837836296) (lf 811091) (lf 811091))) (node (node (lf 1252017190627065862) (lf 136347495268359) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1107989974220161190) (lf 136347495383068) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066955) (lf 1080983769551077466) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 6493929530858903093260) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 1035940073810214988) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 8265060171711282511912) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 8855446073854818779212) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 7969741118750436147220) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740061028098481635332) (lf 3162479) (lf 909818391173873702) (lf 9740061028098481635332)) (node (lf 8486322024707362447494) (lf 100065759100952) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7449731143) (lf 1144030862041055276) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567638062) (lf 747674512212148236) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5436219409) (lf 1116976279532273688) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 8855491081263790243864) (lf 7449468967) (lf 7449468967)) (node (lf 14967054487) (lf 1080987063388209204) (lf 14967054487) (lf 14967054487)) (node (lf 8523817079) (lf 7305658325498614562824) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910025) (lf 125353654517812) (lf 1677910025) (lf 1677910025)) (node (lf 11585104749883086422042) (lf 1144037459110920220) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913153249393756454942) (lf 1117019163639873638) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 7969714092754625363980) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777233) (lf 1053962168901124186) (lf 53328528777233) (lf 53328528777233)) (node (lf 1468229558850871302) (lf 9371927866530652176424) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 125909249589412) (lf 9150593983432754987092) (lf 125909249589412) (lf 125909249589412)) (node (lf 3350935) (lf 7674755343157132083220) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 6272631660065350516762) (lf 1138821)) (node (lf 12013838499) (lf 1117019160754192486) (lf 12013838499) (lf 12013838499)) (node (lf 114362498449544) (lf 9372026945722454507560) (lf 114362498449544) (lf 114362498449544)) (node (lf 1071983720075411622) (lf 8486529214475047567450) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 24740957921293) (lf 3219847) (lf 8781587036667273412678) (lf 24740957921293)) (node (lf 7046832169) (lf 1080963976328511512) (lf 7046832169) (lf 7046832169)) (node (lf 14027448525) (lf 116560447045684) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762366017710) (lf 6272523563778688778248) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10403111059) (lf 92368305291304) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795094032) (lf 123151745122332) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526963769369) (lf 119858981978170) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712122584) (lf 8191246156226359771144) (lf 16712122584) (lf 16712122584))) (node (node (lf 972865490711117960) (lf 123157517262944) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12752126112) (lf 1116985074618040360) (lf 12752126112) (lf 12752126112)) (node (lf 1843297) (lf 1080983764853276730) (lf 1843297) (lf 1843297)) (node (lf 3293473) (lf 1071933684510949388) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630585349) (lf 3293535) (lf 8781415878990712094752) (lf 4630585349)) (node (lf 55528894341157) (lf 1143997876691763224) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634004080183119200394) (lf 119858981978156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196222757368004648) (lf 9371981940512506298464) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 385055) (lf 756688309341978648) (lf 385055) (lf 385055)) (node (lf 58827026571307) (lf 8855355973274968883224) (lf 58827026571307) (lf 58827026571307)) (node (lf 5704933395) (lf 131948912001076) (lf 5704933395) (lf 5704933395)) (node (lf 16175186096) (lf 7231799291609604079624) (lf 16175186096) (lf 16175186096))) (node (node (lf 117108257235077) (lf 1116985075893731368) (lf 117108257235077) (lf 117108257235077)) (node (lf 100067571941522) (lf 112162400469020) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711885013) (lf 1144026467752984652) (lf 16711885013) (lf 16711885013)) (node (lf 140203773386943) (lf 7010429357724455305228) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1279039888305635340) (lf 125353654517818) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1613893) (lf 981884785599922216) (lf 1613893) (lf 1613893)) (node (lf 123709555343520) (lf 1144042956669141050) (lf 123709555343520) (lf 123709555343520)) (node (lf 3375405) (lf 7305631310497920057364) (lf 3375405) (lf 3375405)))) (node (node (node (lf 73735) (lf 3424615) (lf 7453250307880231714852) (lf 73735)) (node (lf 10847144907794660253702) (lf 100065759035416) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 114362968260748) (lf 136347495383084) (lf 114362968260748) (lf 114362968260748)) (node (lf 129207784521898) (lf 9150639029324633423974) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695919) (lf 1008889888475185176) (lf 1695919) (lf 1695919)) (node (lf 1351106279510458380) (lf 8855446045267516456984) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12544308434414017740820) (lf 1080980466318344244) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023651) (lf 720650714149552136) (lf 2023651) (lf 2023651))) (node (node (lf 10671562903) (lf 139647305891884) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 1035944469373550620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244874) (lf 1035951071812173920) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211529) (lf 6272586616372495335436) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 1117004867103031372) (lf 12819112095) (lf 12819112095)) (node (lf 13758931077) (lf 9150503887250951602216) (lf 13758931077) (lf 13758931077)) (node (lf 8634112179769926238370) (lf 9371972922318135263308) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211577) (lf 7674611227969055965204) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11342520453) (lf 3342703) (lf 999890383721447462) (lf 11342520453)) (node (lf 2751782949) (lf 981868287690702872) (lf 2751782949) (lf 2751782949)) (node (lf 14966989007) (lf 1035951066443415596) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735787) (lf 738671711003901972) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14026940557) (lf 9328558108) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 9372026936926361485336) (lf 12819243183) (lf 12819243183)) (node (lf 14967005335) (lf 1053967664244621364) (lf 14967005335) (lf 14967005335)) (node (lf 16712130791) (lf 747672311913824264) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677893641) (lf 128652189450292) (lf 1677893641) (lf 1677893641)) (node (lf 1432179320012783646) (lf 1144039658134208540) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123710025195727) (lf 1144042960427401322) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 747674510937079820) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884652048) (lf 1144034161448697946) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1695943) (lf 8855446054063609479208) (lf 1695943) (lf 1695943)) (node (lf 61029942616103) (lf 8855464092651374805076) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227973) (lf 8781623037976501747732) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 6272631657866327261206) (lf 155653)) (node (lf 10805780625) (lf 1117015862219309152) (lf 10805780625) (lf 10805780625)) (node (lf 14564253893) (lf 8855464068462118993960) (lf 14564253893) (lf 14564253893)) (node (lf 108203214782563847118798886) (lf 9150621005030519259220) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 6198790635083801870468) (lf 3482023) (lf 7969876238833885413418) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 1080947480969248792) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966972615) (lf 1117018059967332396) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058031) (lf 972867687720615972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14027071633) (lf 123151744991239) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 918826688060915740) (lf 12819226791) (lf 12819226791)) (node (lf 16577519767) (lf 1080990361923141684) (lf 16577519767) (lf 16577519767)) (node (lf 17114783927) (lf 7969759126551875895304) (lf 17114783927) (lf 17114783927))) (node (node (lf 5972893705) (lf 136348770959412) (lf 5972893705) (lf 5972893705)) (node (lf 12819292319) (lf 1144046255204073500) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 1053954470104891450) (lf 15101321375) (lf 15101321375)) (node (lf 3195163) (lf 765688909446594572) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3424597) (lf 7453250302382673575962) (lf 1335431)) (node (lf 12013887651) (lf 1117024658312331376) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 116553870114860) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500755045) (lf 9150639022727563657306) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 8191327257303536304202) (lf 81000834017446539126980612)) (node (lf 92919941079177) (lf 981868287690752024) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432081) (lf 128655075131444) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 8190984947447971807240) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 981877087072370728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879653521) (lf 3892740124) (lf 11879653521) (lf 11879653521)) (node (lf 12691900407449987481624) (lf 131953610063930) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 1007707) (lf 909801898499457032) (lf 1007707) (lf 1007707))) (node (node (lf 85232590957989897410068490) (lf 131953610063879) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 981877083783725096) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315920) (lf 1117015860944044090) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211559) (lf 5903651739295679725588) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 891800694129475616) (lf 9463472261)) (node (lf 92370051022980) (lf 7527028270378879615000) (lf 92370051022980) (lf 92370051022980)) (node (lf 44535388921925) (lf 131953610063916) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355992209000575549514) (lf 9372063005305799114848) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1187975) (lf 83571943833624) (lf 1187975) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 8486457120597125791768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794259) (lf 1026932871938015284) (lf 1794259) (lf 1794259)) (node (lf 1007735) (lf 6051225685288554807304) (lf 1007735) (lf 1007735))) (node (node (lf 116558232961156) (lf 112159246352428) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642841239) (lf 126456051843100) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1053958873251922004) (lf 1794139) (lf 1794139)) (node (lf 1148553160883421374) (lf 7969660049559096819724) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214846487) (lf 136347495383047) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021381) (lf 1080963977402253352) (lf 55531042021381) (lf 55531042021381)) (node (lf 6778806307) (lf 8412670172889455689804) (lf 6778806307) (lf 6778806307)) (node (lf 3211569) (lf 6272631656766815633428) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3342697) (lf 792723701350400036) (lf 1237127)) (node (lf 127005338443943) (lf 1008889885857513496) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465223) (lf 1080976068271767596) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929839) (lf 9150666053121420951658) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473613) (lf 1026904287253135384) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 8855464059666025971736) (lf 3288719399) (lf 3288719399)) (node (lf 118761551708308) (lf 1053962166686400564) (lf 118761551708308) (lf 118761551708308)) (node (lf 1728691) (lf 7305649318299359805448) (lf 1728691) (lf 1728691))) (node (node (lf 6715326495144419672198) (lf 9328607284) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 171527303921688) (lf 1053962166686400540) (lf 171527303921688) (lf 171527303921688)) (node (lf 1826911) (lf 1035953270835429476) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 7969687071156861091852) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 1053958870366240852) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 8634031081983163662376) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604255219359170596) (lf 9150666036628746534988) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3473723) (lf 7969786154746709934100) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286731) (lf 3244363) (lf 6051252716781923729434) (lf 286731)) (node (lf 1008894837821472912) (lf 1080989264223535204) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14564253833) (lf 8855473075661373751336) (lf 14564253833) (lf 14564253833)) (node (lf 127008828350631) (lf 9371999948313946046548) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 3375481) (lf 8781541988576371720240) (lf 352267)) (node (lf 3288670245) (lf 918834389742878744) (lf 3288670245) (lf 3288670245)) (node (lf 1712209) (lf 1144040757645852716) (lf 1712209) (lf 1712209)) (node (lf 131407411994831) (lf 114357061877840) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1543675923) (lf 126453166161948) (lf 1543675923) (lf 1543675923)) (node (lf 26941055115281) (lf 1035920280117379100) (lf 26941055115281) (lf 26941055115281)) (node (lf 1108004269683425430) (lf 1117021358502264884) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2039929) (lf 7453277314084833198088) (lf 2039929) (lf 2039929))) (node (node (lf 119307280507017) (lf 12214288395) (lf 119307280507017) (lf 119307280507017)) (node (lf 140200551833775) (lf 92362869407784) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587355) (lf 1008922871206674490) (lf 17114587355) (lf 17114587355)) (node (lf 3440925) (lf 882782499758440460) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3227993) (lf 7969786158045244817434) (lf 1335443)) (node (lf 29140078338083) (lf 83566373601304) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291233317385788735498) (lf 128649974415404) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 9372063002007264231514) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112159850864778) (lf 3383707) (lf 1071971067906293840) (lf 112159850864778)) (node (lf 96768366002340) (lf 1080947480969297944) (lf 96768366002340) (lf 96768366002340)) (node (lf 16175079633) (lf 112155286782004) (lf 16175079633) (lf 16175079633)) (node (lf 62129454063665) (lf 6051198663690790535176) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29139004497941) (lf 1053934681110429736) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026295952) (lf 125351036878876) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1843417) (lf 981896881167351884) (lf 1843417) (lf 1843417)) (node (lf 69826438225983) (lf 5534689831825006821388) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119857170497674) (lf 136351656763512) (lf 119857170497674) (lf 119857170497674)) (node (lf 14161584323) (lf 1053934678895394856) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 1117018059967332410) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326247) (lf 7305604288900155785236) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3391845) (lf 936836690403262496) (lf 10000375941)) (node (lf 125355399856260) (lf 8412471985918548705304) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920104516) (lf 116553870164012) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411962059) (lf 9371981942711529554020) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302667) (lf 100065758871563) (lf 1302667) (lf 1302667)) (node (lf 128654538793098) (lf 8412697165899917639704) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698569875) (lf 1117004865827602484) (lf 14698569875) (lf 14698569875)) (node (lf 1007715) (lf 7010456377123196321800) (lf 1007715) (lf 1007715))) (node (node (lf 10256524826167014998022) (lf 125353654517804) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135802505322647) (lf 139650191573020) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696389844703002650) (lf 1008926175513018458) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227907) (lf 5682272791614206427148) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 981896878281670732) (lf 4228112411) (lf 4228112411)) (node (lf 13758931139) (lf 1053934678895444008) (lf 13758931139) (lf 13758931139)) (node (lf 15369789635) (lf 9150566957436944203852) (lf 15369789635) (lf 15369789635)) (node (lf 3326257) (lf 7969732111551181389844) (lf 3326257) (lf 3326257)))) (node (node (node (lf 79790579942186610048679940) (lf 3457387) (lf 792724800862027814) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 1080947480969183256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6375989323) (lf 1026937269984591916) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833839) (lf 630578722877046792) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957257) (lf 1053925885017407512) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 8855473066865280729112) (lf 4228243499) (lf 4228243499)) (node (lf 14564352199) (lf 1026943867054456884) (lf 14564352199) (lf 14564352199)) (node (lf 958549) (lf 8781388844198808289288) (lf 958549) (lf 958549))) (node (node (lf 18143619768329) (lf 119856096297012) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 1053965465221333020) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701855) (lf 1144039661892517988) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211535) (lf 7231844329804901122060) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 1008926172627337306) (lf 1318945) (lf 1318945)) (node (lf 1468216364241534982) (lf 8265123222106065813544) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 15369781444) (lf 8412724220483030745172) (lf 15369781444) (lf 15369781444)) (node (lf 3277119) (lf 7453367392674450538516) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 7305631313796454940698) (lf 548899)) (node (lf 2886000675) (lf 1144039659006836836) (lf 2886000675) (lf 2886000675)) (node (lf 14564335753) (lf 9150638995239772962856) (lf 14564335753) (lf 14564335753)) (node (lf 135805189808295) (lf 8486511200076538052698) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 3473785) (lf 909835983359918150) (lf 1400971)) (node (lf 7046766629) (lf 1026920780799967256) (lf 7046766629) (lf 7046766629)) (node (lf 12396716465226540220432) (lf 1144050653250650156) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203773452495) (lf 5682227753418909384712) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 139647305891868) (lf 10403094675) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 12214173724) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769429) (lf 1144050653250650164) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 7305793433487435923464) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 972865490711134356) (lf 119858982346842) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564833) (lf 1026913080728453160) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 1144030862041055290) (lf 17114587343) (lf 17114587343)) (node (lf 3211553) (lf 8191291194421656813580) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3473755) (lf 972862188887408666) (lf 1089541)) (node (lf 55528357437477) (lf 1035911484024258584) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314784459) (lf 12214288428) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642281) (lf 9371972933313251541088) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 647185) (lf 12214951943) (lf 647185) (lf 647185)) (node (lf 96768365985928) (lf 8265060162915189489688) (lf 96768365985928) (lf 96768365985928)) (node (lf 1728595) (lf 125351036928052) (lf 1728595) (lf 1728595)) (node (lf 1657386792259289136) (lf 5682272789415183171592) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 46731190509573) (lf 1116985074618007559) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187603) (lf 136347495333916) (lf 3557187603) (lf 3557187603)) (node (lf 16711884953) (lf 1053954475205410892) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544365527102) (lf 6124985642184786214924) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15944730714125) (lf 112159514787898) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 100066832891944) (lf 15235342531) (lf 15235342531)) (node (lf 123709958062240) (lf 1144040757645852730) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244331) (lf 6051252713483388846100) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3539301) (lf 6272640672762163413028) (lf 13221666949)) (node (lf 10846892702916925472774) (lf 9150341748868272947224) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912724082885) (lf 126450682773548) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857656139978) (lf 9150666049822886068324) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695879) (lf 954846693215076376) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 8412724187497681911832) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 1026937269984591924) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 693629116385280008) (lf 811059) (lf 811059))) (node (node (lf 100615582834835) (lf 136348770959404) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220161174) (lf 139646432919580) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610245066907) (lf 1117012566570106970) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 7969669056758351577100) (lf 3482023) (lf 3482023))) (node (node (lf 6375858207) (lf 1053954472319729740) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 8412634124301227360296) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 9371954907919625748556) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 747678908983590932) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740061028098951421958) (lf 3260783) (lf 8781559997477323096102) (lf 9740061028098951421958)) (node (lf 8486322024707295297670) (lf 83566776451096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 1117012562409111596) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332299202606) (lf 882782501033508876) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9731940489) (lf 1116976279800709144) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 9150638986443679940632) (lf 7449600047) (lf 7449600047)) (node (lf 16577667271) (lf 1117015860944044084) (lf 16577667271) (lf 16577667271)) (node (lf 8121147495) (lf 7453232278088559411208) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346057) (lf 126450682724363) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 1053967664244621340) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668928030) (lf 1144040761404145766) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326223) (lf 6272631652368769122316) (lf 3326223) (lf 3326223))) (node (node (lf 53328528744465) (lf 1080983766665396314) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027736546106338197510) (lf 8412724196293774934056) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369535652) (lf 9371954912317672259668) (lf 15369535652) (lf 15369535652)) (node (lf 3547567) (lf 909808495569223700) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 6493992588950267789338) (lf 1204357)) (node (lf 15235063971) (lf 1144040758518464614) (lf 15235063971) (lf 15235063971)) (node (lf 118760544960648) (lf 9372062974519473537064) (lf 118760544960648) (lf 118760544960648)) (node (lf 1108012517094375590) (lf 8855464095949909688410) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 24740957888517) (lf 3375485) (lf 999907975907491910) (lf 24740957888517)) (node (lf 57727649128457) (lf 1116992773347541016) (lf 57727649128457) (lf 57727649128457)) (node (lf 15101206735) (lf 119858981978164) (lf 15101206735) (lf 15101206735)) (node (lf 8855513644349823500462) (lf 6493884492663606050824) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 100066833522728) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914660876304) (lf 125351036813340) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1549304248956297300) (lf 123157516910650) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16712122584) (lf 8781541966586139164680) (lf 16712122584) (lf 16712122584))) (node (node (lf 1269787) (lf 125356540485732) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1144006672784916520) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 1117012562409111610) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326241) (lf 5903633724897170210836) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 7674638256163890004000) (lf 1409392645)) (node (lf 55528357404677) (lf 756688303235072024) (lf 55528357404677) (lf 55528357404677)) (node (lf 8634058124478226456714) (lf 123157516910636) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13282196226605860044840) (lf 9150639026026098540640) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 647199) (lf 756688309610414104) (lf 647199) (lf 647199)) (node (lf 32438613270563) (lf 9150503878454858579992) (lf 32438613270563) (lf 32438613270563)) (node (lf 1745107) (lf 136347495383092) (lf 1745107) (lf 1745107)) (node (lf 132507124760752) (lf 7453160220494521352200) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 83572884127876) (lf 1144006673658003496) (lf 83572884127876) (lf 83572884127876)) (node (lf 3557187621) (lf 116560447045660) (lf 3557187621) (lf 3557187621)) (node (lf 14564368537) (lf 981901279213862996) (lf 14564368537) (lf 14564368537)) (node (lf 140204243271902) (lf 7231790286609372577804) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1279038238836817932) (lf 126450682773515) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412128323) (lf 1008906383364194344) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 1117024657037197370) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 7453205263087864905748) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3457383) (lf 7969759141945038684196) (lf 188423)) (node (lf 10847144907794593103878) (lf 83566776385560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713499443340) (lf 139646432919596) (lf 112713499443340) (lf 112713499443340)) (node (lf 1071985919098699946) (lf 9371999958209550696550) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7600842271574581133446) (lf 1008889885857349643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351104630041640972) (lf 9150593950447406153752) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12544308436063486509076) (lf 1117009263874179124) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023635) (lf 6125057697579801018376) (lf 2023635) (lf 2023635))) (node (node (lf 12282175639) (lf 12214239239) (lf 12282175639) (lf 12282175639)) (node (lf 3557105689) (lf 1080980466318344220) (lf 3557105689) (lf 3557105689)) (node (lf 122060489244826) (lf 1053965470321688672) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227913) (lf 6493947545257412608012) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 981901276328181844) (lf 14966595743) (lf 14966595743)) (node (lf 15369674949) (lf 8043735271623384268840) (lf 15369674949) (lf 15369674949)) (node (lf 1876069) (lf 8855473095452583051340) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 7969759133148945661972) (lf 3277113) (lf 3277113)))) (node (node (node (lf 92919001391241) (lf 3375473) (lf 7453277332776530870314) (lf 92919001391241)) (node (lf 22542605918217) (lf 1008889885857579032) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040730831) (lf 1080987063388209196) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090831) (lf 81372115697684) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805715081) (lf 12214951964) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 9372062965723380514840) (lf 16040468655) (lf 16040468655)) (node (lf 14161600663) (lf 1080989262411497524) (lf 14161600663) (lf 14161600663)) (node (lf 2040055) (lf 6494019600652427411464) (lf 2040055) (lf 2040055))) (node (node (lf 5972893717) (lf 131950724382772) (lf 5972893717) (lf 5972893717)) (node (lf 1432213954964701214) (lf 1080990361923141660) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 140202833862875) (lf 1117024661198012528) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277079) (lf 8781397853597086302220) (lf 3277079) (lf 3277079))) (node (node (lf 10625756950164884619280) (lf 1026943869671735392) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503843527) (lf 9150593959243499175976) (lf 15503843527) (lf 15503843527)) (node (lf 57731273252903) (lf 9150611997831264501844) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 1071938082557460500) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 6493992586751244533782) (lf 286725)) (node (lf 123705863905425) (lf 1144037459715145824) (lf 123705863905425) (lf 123705863905425)) (node (lf 13356277897) (lf 9150611973642008690728) (lf 13356277897) (lf 13356277897)) (node (lf 108203214755541699262988326) (lf 9371981933915436531796) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1138699) (lf 3359091) (lf 8781541985277836836906) (lf 1138699)) (node (lf 2751782921) (lf 1116976278525083672) (lf 2751782921) (lf 2751782921)) (node (lf 16040714439) (lf 1144039658134208556) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735759) (lf 90168208719908) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14027202705) (lf 123154362794012) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 954855485616750620) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621060294) (lf 1117019159478976564) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2023655) (lf 8191120055436793167880) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929301) (lf 139646432870407) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114325175) (lf 1144050653250650140) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862863) (lf 1080976068271767610) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277083) (lf 8781415867995595816972) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3490133) (lf 7969759136447480545306) (lf 1204363)) (node (lf 15235113123) (lf 1144050654123114616) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 123151745187884) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731273498665) (lf 9371999951612480929882) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112709673787525) (lf 3506557) (lf 1071967769371410506) (lf 112709673787525)) (node (lf 97318121824393) (lf 1008889885857628184) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353741) (lf 131953610063924) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 630578721601978376) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 1008898684568207400) (lf 1220629) (lf 1220629)) (node (lf 16174686377) (lf 112155286732828) (lf 16174686377) (lf 16174686377)) (node (lf 15101272277) (lf 136351656640570) (lf 15101272277) (lf 15101272277)) (node (lf 1007675) (lf 972852293282758664) (lf 1007675) (lf 1007675))) (node (node (lf 86871821664394) (lf 131953610063883) (lf 86871821664394) (lf 86871821664394)) (node (lf 5570650179) (lf 1008898681950601256) (lf 5570650179) (lf 5570650179)) (node (lf 1585320401457315872) (lf 1144037459110920250) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227943) (lf 6051225691885624573972) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 7674755349754201849888) (lf 10000343173)) (node (lf 125355601207458) (lf 7822176175558769311768) (lf 125355601207458) (lf 125355601207458)) (node (lf 44535388921869) (lf 136351656640556) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355992209000575549482) (lf 8634112179761805312100) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1302673) (lf 83572212269080) (lf 1302673) (lf 1302673)) (node (lf 90068884532267569981440010) (lf 8855392002071987912728) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728707) (lf 1035940071326974004) (lf 1728707) (lf 1728707)) (node (lf 974947) (lf 6125012661583527231496) (lf 974947) (lf 974947))) (node (node (lf 116558434312324) (lf 112159514787884) (lf 116558434312324) (lf 116558434312324)) (node (lf 100617327796375) (lf 128655075131420) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 1080980471016194132) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 8191020978444014092300) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 136347495383051) (lf 4228128799) (lf 4228128799)) (node (lf 11953868503918561476612) (lf 1116992774421282856) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181492323) (lf 8486457149184428113996) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 6493992585651732906004) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3359083) (lf 972867686445547556) (lf 1368199)) (node (lf 127005875314855) (lf 1026904284635430936) (lf 127005875314855) (lf 127005875314855)) (node (lf 6376005711) (lf 1117004865827602476) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574823) (lf 9372026982006338224234) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957261) (lf 1035911484024225799) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 9150611964845915668504) (lf 4228259887) (lf 4228259887)) (node (lf 972894631594852500) (lf 1080983764853276724) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 135255098540210) (lf 7453223270889304653832) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1253401) (lf 112159514787892) (lf 1253401) (lf 1253401)) (node (lf 171531867422760) (lf 1117012562409111580) (lf 171531867422760) (lf 171531867422760)) (node (lf 69825498701915) (lf 1053967669344944228) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 6051252709085342334988) (lf 3244301) (lf 3244301))) (node (node (lf 14966579351) (lf 1080980468130512980) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 8855392010868080934952) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604253569890156580) (lf 9372062994310682837068) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522875) (lf 792714905257377812) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3342667) (lf 6125039693076896153626) (lf 548875)) (node (lf 1335331) (lf 1117018059967332359) (lf 1335331) (lf 1335331)) (node (lf 14564335813) (lf 9150620980841263448104) (lf 14564335813) (lf 14564335813)) (node (lf 135805726941383) (lf 9150666041026793046100) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 3408249) (lf 7969930285327948841008) (lf 614411)) (node (lf 26940786647049) (lf 954863186761908248) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192781) (lf 1117021358502264876) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411994799) (lf 118755511042136) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812111379) (lf 128652189450268) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 1116985074618007580) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568620961942) (lf 1144042956669141044) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 8121147497) (lf 792708308187611144) (lf 8121147497) (lf 8121147497))) (node (node (lf 119307817394313) (lf 12214951994) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200551833759) (lf 918826688060948520) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070879) (lf 1026937269984591930) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 891789699013197836) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3277145) (lf 792718203792261146) (lf 1597587)) (node (lf 55528357404707) (lf 100065758904344) (lf 55528357404707) (lf 55528357404707)) (node (lf 120410416455883) (lf 131948911951916) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642341) (lf 8486529217773582450784) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112159649513604) (lf 3408255) (lf 999917871512141912) (lf 112159649513604)) (node (lf 792726454291169416) (lf 1116976278525132824) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15101206673) (lf 116553870164020) (lf 15101206673) (lf 15101206673)) (node (lf 1657386792662138960) (lf 6272559592575707807752) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46731190542357) (lf 1080956277062172679) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 126450682724380) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 1008918478931624012) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902529118) (lf 5682263784414951669772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 981871590588432522) (lf 136351656796280) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 1080956277062271016) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 1144039658134208570) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408169) (lf 7453178241490100633620) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074117765) (lf 3424613) (lf 8781587015776552484896) (lf 11074117765)) (node (lf 125355601207428) (lf 8486258962213521129496) (lf 125355601207428) (lf 125355601207428)) (node (lf 1495239061920104460) (lf 119852807700524) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411962027) (lf 8855491123045232099428) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433739) (lf 100065759813656) (lf 1433739) (lf 1433739)) (node (lf 128654337392778) (lf 8486484142194890063896) (lf 128654337392778) (lf 128654337392778)) (node (lf 1744981) (lf 1144026463994478644) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 7305604282303086018568) (lf 1007699) (lf 1007699))) (node (node (lf 1252013892092182534) (lf 126453166161964) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 135801968320663) (lf 125351036928028) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696388194831515674) (lf 1026940574022533210) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3252619) (lf 6051207673089068548108) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 1008918476045942860) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 1116985074618155048) (lf 14295802051) (lf 14295802051)) (node (lf 15369789603) (lf 8412724216084984234060) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 738671709728833556) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9739988966106397196292) (lf 3506539) (lf 8781442903887011250214) (lf 9739988966106397196292)) (node (lf 8486285992611741450374) (lf 1116976278525018136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731147) (lf 1080980466318344236) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291503) (lf 666609718919331852) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288604689) (lf 1080947482513244184) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 9150620972045170425880) (lf 7449468971) (lf 7449468971)) (node (lf 14564352151) (lf 1035951066443415604) (lf 14564352151) (lf 14564352151)) (node (lf 958517) (lf 6272640657369000624136) (lf 958517) (lf 958517))) (node (node (lf 2214797335) (lf 123154362794036) (lf 2214797335) (lf 2214797335)) (node (lf 11585104751532957909034) (lf 1080987063388209180) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451407) (lf 1053968768856572006) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 7305631306099873546252) (lf 3244303) (lf 3244303))) (node (node (lf 53328528793629) (lf 1026940571136852058) (lf 53328528793629) (lf 53328528793629)) (node (lf 12027736546106338197510) (lf 8412697174696010661928) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369781412) (lf 8486511196778003169364) (lf 15369781412) (lf 15369781412)) (node (lf 3309887) (lf 7674728321559367811092) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 7453205266386399789082) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1053968765970890854) (lf 11208532131) (lf 11208532131)) (node (lf 118761216065732) (lf 9371999924124690235432) (lf 118761216065732) (lf 118761216065732)) (node (lf 1108016365720846534) (lf 9150593986731289870426) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1663115) (lf 3506553) (lf 8781560015069509140550) (lf 1663115)) (node (lf 57727112224777) (lf 1035927980054724632) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716473473078771728) (lf 12214288436) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203773452463) (lf 5903588682303826657288) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 92368305225768) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126824) (lf 112155286667292) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53332287332377) (lf 112162400469050) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712122584) (lf 7453376393276635529224) (lf 16712122584) (lf 16712122584))) (node (node (lf 972861642219094152) (lf 119858982379610) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819243169) (lf 1035920280117411880) (lf 12819243169) (lf 12819243169)) (node (lf 17114587295) (lf 1026940568519524410) (lf 17114587295) (lf 17114587295)) (node (lf 3244321) (lf 972854492306014220) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3490139) (lf 7969741125347505913888) (lf 872488965)) (node (lf 55528894308389) (lf 1080947480969052184) (lf 55528894308389) (lf 55528894308389)) (node (lf 129207314800843) (lf 112162400469036) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044900) (lf 8855473106447699329120) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 385035) (lf 136348770959367) (lf 385035) (lf 385035)) (node (lf 1400875) (lf 8412634115505134338072) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 126450682773556) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 5903633718300100444168) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801187861) (lf 1116985075625295912) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 139646432870428) (lf 12282388643) (lf 12282388643)) (node (lf 15101272277) (lf 1080976072969683020) (lf 15101272277) (lf 15101272277)) (node (lf 140204310388959) (lf 6272559594774731063308) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143888187405) (lf 116557561364538) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 918834390816620584) (lf 14161633475) (lf 14161633475)) (node (lf 123709957996704) (lf 1080992560946430010) (lf 123709957996704) (lf 123709957996704)) (node (lf 3260715) (lf 6125039689778361270292) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3359079) (lf 6494001601647080685604) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 9371702677753190219800) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114362968260804) (lf 128649974464556) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857656139946) (lf 9372026978707803340900) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1433759) (lf 981868290979348504) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 8486511163792654336024) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623812) (lf 1035944469373550644) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 679987) (lf 7453205256490795139080) (lf 679987) (lf 679987))) (node (node (lf 10268893331) (lf 139646432804871) (lf 10268893331) (lf 10268893331)) (node (lf 1107986125593821334) (lf 1117004865827602460) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245001371) (lf 1144034164334379098) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 6051225687487578062860) (lf 3514795) (lf 3514795))) (node (node (lf 10805829787) (lf 1080976068271767559) (lf 10805829787) (lf 10805829787)) (node (lf 14295867589) (lf 8486421100596199784488) (lf 14295867589) (lf 14295867589)) (node (lf 15772442819) (lf 8486529206778466173004) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 6494019607249497178132) (lf 3522869) (lf 3522869)))) (node (node (node (lf 92919001325701) (lf 3285391) (lf 936839988938145830) (lf 92919001325701)) (node (lf 1384489) (lf 918817891967991832) (lf 1384489) (lf 1384489)) (node (lf 14027448523) (lf 1144034160575987756) (lf 14027448523) (lf 14027448523)) (node (lf 110621361574202983892762670) (lf 936825696562053132) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805715085) (lf 1143997877296545816) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 9371999915328597213208) (lf 11879702699) (lf 11879702699)) (node (lf 14564253847) (lf 1144037459110920244) (lf 14564253847) (lf 14564253847)) (node (lf 8523800679) (lf 7969741112153366380552) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 126453166161972) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 1080989262411497500) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357382577569822) (lf 1080992565644099690) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162391) (lf 7969732107153134878732) (lf 3162391) (lf 3162391))) (node (node (lf 10625473221738958618640) (lf 1117012563684425818) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630403) (lf 8486511172588747358248) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 8486529211176512684116) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 936830093333495828) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 7969732114849716273178) (lf 1335429)) (node (lf 11476983971) (lf 1080992562758418538) (lf 11476983971) (lf 11476983971)) (node (lf 118761216065672) (lf 12214239276) (lf 118761216065672) (lf 118761216065672)) (node (lf 1108016365720617126) (lf 9150612001129799385178) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217805837) (lf 3391869) (lf 8781650087062056714310) (lf 42334217805837)) (node (lf 7046766601) (lf 1144014371111813144) (lf 7046766601) (lf 7046766601)) (node (lf 16174948559) (lf 123157516910644) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762365821102) (lf 7305541231908302716936) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161207443) (lf 100066833555496) (lf 14161207443) (lf 14161207443)) (node (lf 11879702697) (lf 136347495268380) (lf 11879702697) (lf 11879702697)) (node (lf 1549291054346960920) (lf 125356540198970) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 2040024) (lf 7674755336560062316552) (lf 2040024) (lf 2040024))) (node (node (lf 32437539397651) (lf 125356540518500) (lf 32437539397651) (lf 32437539397651)) (node (lf 4765294659) (lf 100066832842792) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1144034160575987770) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 6272568606372032331796) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3342687) (lf 7969786161343779700768) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 756688303771942936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058123378647646346) (lf 125356540198956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13282196226605860028456) (lf 9371999954911015813216) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 647215) (lf 83565836697607) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 9371864807339775852568) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 139646432919604) (lf 14698586323) (lf 14698586323)) (node (lf 132507124760752) (lf 7969669054559328321544) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 954846693886673028) (lf 9328558124) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3557072917) (lf 119858981978140) (lf 3557072917) (lf 3557072917)) (node (lf 16711950553) (lf 1008922876978135124) (lf 16711950553) (lf 16711950553)) (node (lf 140204243271870) (lf 7305577262904345001996) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1279039888305586188) (lf 126453166161978) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042021443) (lf 1026920781873709096) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 1144046255204073530) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 7969714097152671875092) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3178857) (lf 765702103586127908) (lf 319495)) (node (lf 100616656707747) (lf 918817891967926296) (lf 100616656707747) (lf 100616656707747)) (node (lf 114362968211596) (lf 1008918473160097836) (lf 114362968211596) (lf 114362968211596)) (node (lf 1957999) (lf 9150666050922397696102) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1008889888743620632) (lf 1187857) (lf 1187857)) (node (lf 1351106279510409228) (lf 9371954879332323426328) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 117112149942421) (lf 1144030862041055284) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023603) (lf 6272631650169745866760) (lf 2023603) (lf 2023603))) (node (node (lf 100615985488019) (lf 12214919220) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120606761) (lf 1117009263874179100) (lf 8120606761) (lf 8120606761)) (node (lf 122060489179290) (lf 1080987068085960800) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260681) (lf 7231817308207136849932) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 1008922873824018516) (lf 10671579287) (lf 10671579287)) (node (lf 14295801989) (lf 8265096200508301541416) (lf 14295801989) (lf 14295801989)) (node (lf 55531981545509) (lf 9150621000632472748108) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309881) (lf 765693307493105684) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10268844169) (lf 3408241) (lf 7969786166841337839658) (lf 10268844169)) (node (lf 57727112241189) (lf 1026904284635496472) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893198023) (lf 1117015860944044076) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090799) (lf 765696606900404250) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456905) (lf 112159514787868) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 92361929850908) (lf 11745452199) (lf 11745452199)) (node (lf 16577716423) (lf 1117018059967332404) (lf 16577716423) (lf 16577716423)) (node (lf 16712130743) (lf 7010528434717234380808) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214797321) (lf 136347495333895) (lf 2214797321) (lf 2214797321)) (node (lf 1432213954964602910) (lf 1117019159478976540) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 123710025195679) (lf 1144046258962284656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293463) (lf 7453250294686092181516) (lf 3293463) (lf 3293463))) (node (node (lf 10625756950164750401552) (lf 1035951068658057312) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1892551) (lf 9371954888128416448552) (lf 1892551) (lf 1892551)) (node (lf 56631493189671) (lf 9371972926716181774420) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211591) (lf 5903651740395191353366) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 738672809240461334) (lf 548869)) (node (lf 15100813465) (lf 1035953267949748324) (lf 15100813465) (lf 15100813465)) (node (lf 14564335815) (lf 9371972902526925963304) (lf 14564335815) (lf 14564335815)) (node (lf 131407143526599) (lf 8855491114249139077204) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 106507) (lf 3424627) (lf 8781559999676346351658) (lf 106507)) (node (lf 7046766631) (lf 1143997876691959832) (lf 7046766631) (lf 7046766631)) (node (lf 16040845519) (lf 1080990361923141676) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 936859781019861066) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7674638256168252833928) (lf 123151744991243) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 1008898681950502940) (lf 16040583343) (lf 16040583343)) (node (lf 999917878626533526) (lf 1144040757645852724) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 16577781943) (lf 765686710423339016) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 139646432870411) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325167) (lf 92362466754600) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862815) (lf 1117004865827602490) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293467) (lf 7969786150348663422988) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335435) (lf 3539285) (lf 765696606027989018) (lf 1335435)) (node (lf 8338730055520019054755) (lf 756688302966538264) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 125351036878892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642343) (lf 9150666044325327929434) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 79174300680324) (lf 3539325) (lf 972891875701358672) (lf 79174300680324)) (node (lf 97318121808009) (lf 1026904284635545624) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709085556881) (lf 136351656640564) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913457) (lf 5534689829625983565832) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004465171) (lf 1026913083346157608) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030800529) (lf 116553870114844) (lf 132503030800529) (lf 132503030800529)) (node (lf 1777877) (lf 139650191573050) (lf 1777877) (lf 1777877)) (node (lf 25502367860) (lf 8781623031379431981064) (lf 25502367860) (lf 25502367860))) (node (node (lf 981871590588432522) (lf 131953610285168) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 1026913080728518696) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457250336) (lf 1053967664244621370) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 6125012668180596998164) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 7969903254934091546656) (lf 11074084997)) (node (lf 1026913085091496068) (lf 8043537104443686584344) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 42336231399437) (lf 139650191573036) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355992209000575352874) (lf 8855473108646722584676) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1433745) (lf 100065758871559) (lf 1433745) (lf 1433745)) (node (lf 95668988559498) (lf 9150539907251877609496) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728659) (lf 1053954470104891444) (lf 1728659) (lf 1728659)) (node (lf 974931) (lf 6272586614173472079880) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 116557561364524) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 131953610063900) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033349713947) (lf 1117009268035223636) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 666609717644263436) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 136348770959418) (lf 6375612447) (lf 6375612447)) (node (lf 11953940561512599404548) (lf 1144014372185554984) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504023779) (lf 8855392030659290234956) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 7010501419716539875348) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3391851) (lf 1071946878650482724) (lf 1630343)) (node (lf 127005875298467) (lf 1035911484024389656) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 1144026463994478636) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574799) (lf 9372063010803357253738) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2214731785) (lf 1035911486239457304) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 9371972893730832941080) (lf 7449485359) (lf 7449485359)) (node (lf 117112082825364) (lf 1117012562409111604) (lf 117112082825364) (lf 117112082825364)) (node (lf 991349) (lf 7969732104954111623176) (lf 991349) (lf 991349))) (node (node (lf 18143619768341) (lf 116557292929076) (lf 18143619768341) (lf 18143619768341)) (node (lf 171531867422744) (lf 1026943867054456860) (lf 171531867422744) (lf 171531867422744)) (node (lf 53332690034719) (lf 1080989267109216356) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326221) (lf 6125039685380314759180) (lf 3326221) (lf 3326221))) (node (node (lf 14966841503) (lf 1117009265149542484) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 9150539916047970631720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604255219358924836) (lf 8634058127770183745620) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3162431) (lf 7969849205141493235732) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 6272613645666841002010) (lf 286739)) (node (lf 2617548835) (lf 1117018059967332363) (lf 2617548835) (lf 2617548835)) (node (lf 14027366537) (lf 9371981909726180720680) (lf 14027366537) (lf 14027366537)) (node (lf 135805726941351) (lf 9372026969911710318676) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155211) (lf 3424633) (lf 972874283515314224) (lf 1155211)) (node (lf 57727649128485) (lf 981884784526180376) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192721) (lf 1117024657037197356) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773485263) (lf 5460866824533992112136) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1812127763) (lf 131950724382748) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 1144006672784883740) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108007568218308758) (lf 1117024657037197364) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 8121147481) (lf 7305766411889671651336) (lf 8121147481) (lf 8121147481))) (node (node (lf 720660063086346376) (lf 112162400985164) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1144019320927797406) (lf 954855485616783400) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612367) (lf 1080980466318344250) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522845) (lf 8781541968785162420236) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3342681) (lf 7969849208440028119066) (lf 1597603)) (node (lf 55528894275619) (lf 1008889885857382424) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410282221763) (lf 136347495333932) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454227497) (lf 8855464099248444571744) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 253969) (lf 3473791) (lf 1071975465952804952) (lf 253969)) (node (lf 92919873962120) (lf 1143997876692008984) (lf 92919873962120) (lf 92919873962120)) (node (lf 16174948497) (lf 119852807700532) (lf 16174948497) (lf 16174948497)) (node (lf 1657386792662138928) (lf 7969660047360073564168) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46732801155093) (lf 1080956277062172683) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 128649974415388) (lf 3959857203) (lf 3959857203)) (node (lf 2040025) (lf 1026932877441138764) (lf 2040025) (lf 2040025)) (node (lf 14093884496544902529086) (lf 5903624713299868942348) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143888236565) (lf 139650191646846) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 1116985074618105896) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 1080990361923141690) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162411) (lf 7969687075554907602964) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3457381) (lf 972865487422292000) (lf 13221601413)) (node (lf 1368103) (lf 8633832914803465977880) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 123151745237036) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411765419) (lf 9150639028225121796196) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695883) (lf 83572212318232) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 9150566928849641881624) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972369477) (lf 981901273039798324) (lf 48933972369477) (lf 48933972369477)) (node (lf 1007667) (lf 7453178234893030866952) (lf 1007667) (lf 1007667))) (node (node (lf 1252017190694215686) (lf 131950724382764) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 855784546461073558) (lf 128649974464540) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825607806998102042) (lf 1035947773277290586) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260675) (lf 6272568601973985820684) (lf 3260675) (lf 3260675))) (node (node (lf 4228112407) (lf 1026932874555457612) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 7822338313941447966760) (lf 15369543875) (lf 15369543875)) (node (lf 15772475619) (lf 8486511192379956658252) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 8781388850795878055956) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740061023700435124228) (lf 3539307) (lf 7453376409769309945894) (lf 9740061023700435124228)) (node (lf 8486322021408760414342) (lf 1143997876691894296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6375989319) (lf 1117009263874179116) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 738667312957390860) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436088337) (lf 1080947482781679640) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 9371981900930087698456) (lf 4228243495) (lf 4228243495)) (node (lf 14967054535) (lf 1053965465221333044) (lf 14967054535) (lf 14967054535)) (node (lf 2023543) (lf 6494001586253917896712) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233367) (lf 123154631229492) (lf 48930482233367) (lf 48930482233367)) (node (lf 11585104751532957909018) (lf 1117015860944044060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451359) (lf 1080990366620844134) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260687) (lf 7453205258689818394636) (lf 3260687) (lf 3260687))) (node (node (lf 53328528777241) (lf 1035947770391609434) (lf 53328528777241) (lf 53328528777241)) (node (lf 1468229558381068294) (lf 9150566937645734903848) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 125909249589412) (lf 8855446078252865290324) (lf 125909249589412) (lf 125909249589412)) (node (lf 3326271) (lf 882786897804951572) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 7969714100451206758426) (lf 1106053)) (node (lf 11476967587) (lf 1080990363735162982) (lf 11476967587) (lf 11476967587)) (node (lf 972891882010476680) (lf 9150666016837537234984) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1108016365720846502) (lf 9371954915616207143002) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155085) (lf 3187075) (lf 936857581124190278) (lf 1155085)) (node (lf 3288670217) (lf 1053942378564239384) (lf 3288670217) (lf 3288670217)) (node (lf 12396716473473078755344) (lf 112162400469044) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 9372026984762366017742) (lf 6051162634893771505672) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14161191059) (lf 92368036855848) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 116553870049308) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426865689) (lf 116560447045690) (lf 66526426865689) (lf 66526426865689)) (node (lf 2040054) (lf 7969885227341442498568) (lf 2040054) (lf 2040054))) (node (node (lf 972865490711134344) (lf 123157517230176) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1450145) (lf 1080956277062205480) (lf 1450145) (lf 1450145)) (node (lf 9371954918371161129118) (lf 1053962166686400570) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277089) (lf 8781623033578455236620) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483101701) (lf 3277151) (lf 747685506053357600) (lf 2483101701)) (node (lf 29140078338053) (lf 1116976278524887064) (lf 29140078338053) (lf 29140078338053)) (node (lf 8043708269824413548682) (lf 116560447045676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13282160193960349040680) (lf 9150621011627589025888) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 647179) (lf 83572212072472) (lf 647179) (lf 647179)) (node (lf 32438747504683) (lf 8486421091800106762264) (lf 32438747504683) (lf 32438747504683)) (node (lf 5704933443) (lf 128649974464564) (lf 5704933443) (lf 5704933443)) (node (lf 16175186128) (lf 6272568599774962565128) (lf 16175186128) (lf 16175186128))) (node (node (lf 117108257235091) (lf 1116985074618007563) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 12214288412) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493337) (lf 1117004869988712524) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204310388927) (lf 6493920523659648335884) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1279039888305635348) (lf 119856096297018) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235375299) (lf 954863187835650088) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976446263456) (lf 1117021358502264890) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326251) (lf 6272613642368306118676) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7231862348606289805445) (lf 3408231) (lf 747687705076613156) (lf 7231862348606289805445)) (node (lf 10847144904496058220550) (lf 83566373732376) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 936861435992506508) (lf 131948912001068) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 130857655943338) (lf 9372063007504822370404) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695903) (lf 1008889885857349639) (lf 1695903) (lf 1695903)) (node (lf 1351106279510458404) (lf 8634085116382599184408) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12544308436063486623764) (lf 1053958868151468084) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 111830139851395718072385586) (lf 7969714090555602108424) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 100615985504407) (lf 139646432804875) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220062870) (lf 1026937269984591900) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 120410684874907) (lf 1026943872557416544) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 6125012663782550487052) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 1080976070084001868) (lf 10805829783) (lf 10805829783)) (node (lf 15369609413) (lf 8855355982071061905448) (lf 15369609413) (lf 15369609413)) (node (lf 15772442787) (lf 9150611993433217990732) (lf 15772442787) (lf 15772442787)) (node (lf 3178809) (lf 7231889370199221420052) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10268778629) (lf 3309935) (lf 8781587019075087368230) (lf 10268778629)) (node (lf 26940786663461) (lf 954846689523826712) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448519) (lf 1026943867054456876) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090855) (lf 76974069186572) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456909) (lf 1143997877564981272) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 9150666008041444212760) (lf 11879702695) (lf 11879702695)) (node (lf 14967005383) (lf 1035953265466703924) (lf 14967005383) (lf 14967005383)) (node (lf 17114800375) (lf 8191102041038283653128) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797333) (lf 128651921014836) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705567) (lf 1117018059967332380) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321435) (lf 1117021362663129194) (lf 15101321435) (lf 15101321435)) (node (lf 3211543) (lf 738667311682322444) (lf 3211543) (lf 3211543))) (node (node (lf 87046200935750735069642768) (lf 1144034161180262490) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503777987) (lf 8634085125178692206632) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616135) (lf 8634103163766457532500) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195205) (lf 972858890352525332) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 738675008263716890) (lf 1597573)) (node (lf 12013854883) (lf 1117021358502264839) (lf 12013854883) (lf 12013854883)) (node (lf 118761216049288) (lf 3892740140) (lf 118761216049288) (lf 118761216049288)) (node (lf 9076870067985174806694) (lf 9150621008329054142554) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 1071965570348154950) (lf 80999653353768227677749252)) (node (lf 89464347790445215167578120) (lf 918817891968040984) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 15101206733) (lf 125356540198964) (lf 15101206733) (lf 15101206733)) (node (lf 9372026984762097385646) (lf 7453115184498247565320) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013756563) (lf 92368305340456) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849705) (lf 139646432804892) (lf 132503030849705) (lf 132503030849705)) (node (lf 1549304248486494232) (lf 126456051843130) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 1040507) (lf 7969903241739952013320) (lf 1040507) (lf 1040507))) (node (node (lf 50031738724379) (lf 126456052113510) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 918826688061014056) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 1035951066443415610) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 7969669061156398088212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 792721502327144480) (lf 4630683653)) (node (lf 125905424130211) (lf 819747501359038488) (lf 125905424130211) (lf 125905424130211)) (node (lf 8634058124478159274122) (lf 126456051843116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 9150666047623862812768) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 83565836697611) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831894059) (lf 8265096191712208519192) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 954875276826345524) (lf 14295916739) (lf 14295916739)) (node (lf 16174940336) (lf 8191029983444245594120) (lf 16174940336) (lf 16174940336))) (node (node (lf 116558434312338) (lf 12214951980) (lf 116558434312338) (lf 116558434312338)) (node (lf 11363716796102272647188) (lf 123157516910620) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272217) (lf 1026937275487649876) (lf 15101272217) (lf 15101272217)) (node (lf 140204243140798) (lf 7453151215494289850380) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1302559) (lf 128652189450298) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 1035927981128466472) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 1144050653250650170) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 720657311219318804) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3228009) (lf 8781415881189735350308) (lf 581639)) (node (lf 127004935774371) (lf 954846689523761176) (lf 127004935774371) (lf 127004935774371)) (node (lf 1695823) (lf 1026932871938015276) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 9372026979807314968678) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 1026904284635267079) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 8486529178191163850776) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 1008926169741606964) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859795) (lf 6493992579054663139336) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 12214239243) (lf 12282159251) (lf 12282159251)) (node (lf 8120606745) (lf 1144030862041055260) (lf 8120606745) (lf 8120606745)) (node (lf 120410617757850) (lf 1117015865104990304) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293449) (lf 7305604284502109274124) (lf 3293449) (lf 3293449))) (node (node (lf 12819095707) (lf 1008922874092453972) (lf 12819095707) (lf 12819095707)) (node (lf 15369543813) (lf 8412670153098246389800) (lf 15369543813) (lf 15369543813)) (node (lf 57731139018789) (lf 9371981929517390020684) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 8781415872393642328084) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11342585993) (lf 3441009) (lf 792726999885283370) (lf 11342585993)) (node (lf 3288670247) (lf 1035911484024455192) (lf 3288670247) (lf 3288670247)) (node (lf 14966972619) (lf 1144037459110920236) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735783) (lf 792718204664676378) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026940553) (lf 116557561364508) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 92362466721820) (lf 12819226795) (lf 12819226795)) (node (lf 14966907031) (lf 1144039658134208564) (lf 14966907031) (lf 14966907031)) (node (lf 17114783975) (lf 7305676339897124077576) (lf 17114783975) (lf 17114783975))) (node (node (lf 48930482233353) (lf 136348502523956) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732696719070832476190) (lf 1117021358502264860) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101321423) (lf 1144050657008795768) (lf 15101321423) (lf 15101321423)) (node (lf 3326231) (lf 7674611223571009454092) (lf 3326231) (lf 3326231))) (node (node (lf 10805829785) (lf 1080987064931844192) (lf 10805829785) (lf 10805829785)) (node (lf 15503777987) (lf 8486529186987256873000) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 8634112170965712289876) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 7969687076654419230742) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p42366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x784903521583ae036a909c02f07cd484610a8246a41f0ff428551afa35e0b12866c093219948362a390ce84b7017412d476f81e2453205fc76f017d482e29f85b8a413041423b80daa40f0414902c47901b5480e25585b8a403022c8d2448987f612228ffc7fb0ead46ee8dd81faa3fb0e8c8f35177a2ee02fa8fdc2e9229d47e608287fea3ef1ff4404c89910111ffe04982f501b510ee04a843a8ed3016405f8769112e1d5c037800522a11db6395857480db02fc3b4876d112e22243ab87ff00da001c1f551f5868e0e3a60cc0f7235110fe04a843e9823302c6088669183146a603282f701b501ce03991a903f547ce0e58089021e46928f8c4a301b5478e074846923c547be230805923110fb602c83eca3db02fc3b488971026124a8f5c059000e01b23b9c773017d47a6395837e829701640b5814aa3cf190421551e58b3e43728f1c29b0e9b01643a651e18ed202fa3adc75b11121f1418c51df80b201ca8eec0bf0ed2225c3ab806ea2a3454412a51db82e21ea28ecd1030631475e1b58378a3ab469c3e251d382d6039c14082e30f51474602c806ca39f016401c806ca39b167c24a515d837e472a3d4c059230620ec3d48253001e00148ae518380b21d7c3be9182a2ef45dc12c51cb8e560df23f5c8750fd5459605f916503f5459e00a80bf22ce1d228e4c2fb0d411fe644487f8900b1fc440251c7842e090a3b5c76b017d437605f849521ba1da28e2c2fb0d6d470e8d481f4a38308541214765a34e1d928dfc10f02910b061b582c0a28301948a051bd81160b023f0c89f0fc146ee8bd87948f6b21d43da4767903a1fc43b35195811e03dc8ca51b985ee09aa8dbc727111a227c44e47558eaa20928a0c2f72281223e448888e8ee31dc405f4821913e20828dac1df071d451e54b835f1945449607a9146915322ac4549124810703ec0c48082a36711ec06d51b1890e165a3d0c0f30f4146be05f91670f611ebe44b87ae8b5716ac28551ad842617fc12d51ab91121e928d4c795234f22243ad51a580b645e605f917902a11f7e45587dea347035c1c751a18f621f0c18b476391321d8a8cfd14b062d46763e08318a19f1b5c39390cf11091cc68cc8730a3371b9c89291998e4e433c4545197a16e21228cac04d014d462e045805d0426462c16187a3232722643d85177a2ee1e928bac05d23151e860478043014d1d463308c868e8f1e843d487470ea21d5c4019174a3231db405f474d817e1da43b687470e9a1d5c3ff9175a2ea01ba8c7c8890ffd46363d4883b1005462e1098254a3130e8c1f9518782e245228c2c05b01d20a5c0b88779817e1da43b687470e9a1d5c3bc918380d6000c0a45181813e0c4c3b187c391321f0a8bfc09508ea036a8bed179017d45ee4448778a2f31de48bbc8890ed91f263a887c8a2eb001c1f65147811e451a3bac8970ee9458e02d9162a2e7016c01b80e702d6452603580bf22921d5a8b8c8750f0945668ac87a0a2df07240a4516d912e1e828b5c06101051e0e44c87828ff7225c3fd5169817e1e0c8b3c8990ed545968a48790835302440d45163821e458605f876d0e9a1de40a5515f8222058a3bdc77b10ea1e9a8aec14900d6456e3ba9159912e1d5a8abc0ed22990936049824ca2ab1d443d4515386060d52433c89f10cd45463d480bf0ea21dc2126c2ff05950916122801d049906b604881aca29f084c12941ad823206b28a6c313229702fc3e09149912e1da28a3c04b014d451606280c7071d450e03283032283085413548818d5e1d4e3a98880a27f1bc439790b9a1721c4a89ec01f005e090a89dc27f0c0544e62458454a26f02440d651358cfe1cf2899c70902b60cd41a9513187aa1382897c21f04421b9229cc5390e291d563aa8894a25b01ec0cb512b83de1692894c15b06a9449e0cf81b6a24b1bc48795123895e036a88ec7270b4e447444e51218dfa1c6288fd0f10061447644f8840a1e71c7c39847cf8e4e43cc3e7452f8df614bc38c4887910e1b5a88dc4a90d7944663c588239122208a88bc6f90e2d207e40f8831915620c288ac8910f9d444e194832101b51766015802d0bb11fd617f82c68e8b0bf416443c5878a00543fa88970e894446219845490f71c7c39686ad115222ac43d510f911e2244421510d842e0b1a885c4ff09ee048a884c06101fa0a9c041450d875e1432883c09508fa0ebc21f5105822204ea6edcddb0c4218b46ee4ddb9bc6188c6ed51038f42225c3e047e7912e1f9a880c0c901ae082a87dd0fb0a1543fe40090fd90ea1dea87dc1db0e02165a87cc0cf01a600c287bc6e90bce43d6393884d21e7224445050f18432086c37250ef8d6e1afc17d90ed890e036a875c6f90e3543a63808e42a1cf15942d350e581f6075c0c4820aa1c714f438e50e18dee1c6286fc7fb21bb225c409450d812a11f421b45078a1a1b6c28350db8802141a86bc0950752435a86cc1db0b5e11e42cb50d788a611d421b50d58e461094869c54921a31c9c41890cf9156226a866c3010595432e10e82c6a1931c8c2128646a18f2234425c89f1095431616b90c38e4e1ef444188a2a1831b8c36d826506a9153e391856d0a9e11b439650bf8e4610942a650bd8c2242ca85dc49b095a036a85cc88b216f22ac45441a78242069a85ac4bf098200c2859c21d05fa09ca389c6e70e25) (ReplayFast.packedGroup 6 0x4ac62e78652a55f0b943b887ed06f14ab601c83f3255747fc8e84043808602a2954c2fb0d6a11ec34d52a782323eea952c589098615622a9c1dd023206920d3c553034d4a8e2e7869ca5431a942fb866ea53f1c0439e529d8a7e16da8afc1c522bd4a6e0e78148a533130c2bb8558a52f058c2788198a52b1c4431d5293834a06a40908558a44b0b3c10891a08f670ba4109836b0f6518362eb92248c0f181c30686e4876714ac2c085b087630ecc1d886e4a52320141f551af81160bac1b591aea2b3456412a51bfa37e1dec129528fa3160952946c03700e11ece3d982c4a5171a1439d525d83824972944d15904a54a1e3e7833ea50b018c0f180daa5071c042c0873ea5031d8440e8494a4ff07940b1527d8d1e1cea78ec6b51e3949ee2e485eaa4f319e432b5105808a441293bc7a724eb43f40a7521580c64852939c795234e4742938c5bd0bc91e0601a91d083430dac17587810f5e068400782c483430dac0e581a0a4df009c121526d85f2079c90350ed83ce43b23cfc21105861e7c11e526b8d3e1a74934c5cf0cb1499e29384bb226149961ce83eaa4c719ec06d51c383c6018c8e15261873a17ec1f7525f8b5e082a92ec0350362457a92dd24b06d9496612a925780260fca923c487248d0d2e1a583430dc9495617185f90d4e19ba876c30721d9494e2e48658a4a3173c30d5105830e4412927c7db0f4d491e39c9246a49b0cbc1b64015a1fa0052925c7df1135492642387730eae2014037800707d5491e183869ea48b1f2418c5243a1e2092a8e6c7ab100a0fba3d9d1cd0f6549063548318a47f17ec91ec39d07e548ee380873aa47304440b1523789561afa91ac3072467121406d523189421afa8d0c2e123420b0a917d0f50bc948b68d391dea413118c42351fd862646043e243ad875a0eac37251f380d6479e8ad916ea3c71c042c0873a8f3f1e7c3d9410d836604328f0c8a1108a168a8bbc0e3007a0b548bb51d3902222828e6d1ab23f546b60b5916e8f0b03e405343578e120d42086c10d0f090d3e1a786dd06ad466e12c918ba31a0fca8c4c71106d146068d3806e80e701640395177810e46028a8c05d22a145ce02e91768e631c7c398513f811a478a3a3c05f0e8d22ae0e191728f0b0bac3c247e980ba1fa2160c08b0581229e23291cc914b0b9418c48a3811a479a44fc08d23f91db6239876c913b0bbc8f9489980be46b244bc46b2311224638f919a82cf070c0b3488980ce48220a5c1c30295221e0e191d287db118c1f6488385d2462a43cc71f227d01be02c806e80d70164035407180b201c2323c7210c8d192639086488c8b1c8432246438e42190a2a4c7230a91179637485e4834302240d0425380ba094a051c08701450b0e04582c2834702240d143ef80be0fba04fc087013d10a6046842887d7017c1f543f380be0fca1f8c05f07e1095e02e825684ab017412a425980ba09620a8c05b02a1053602d814c829f016c0a7414980b60522213c08d084d028604380a090ef1234225433f8dda0cfa26dc6eb09b5136637584d889af1bac26b42c581160b12215c08d08551cb638f872c86db1c941b6454d8e4615322a5c7230a950dc6392837086df1c941b744d58dd61352397c71f0e5d1cce38f87328bcf1ba42f345e18dd217822f1c6e90bc521d6448888690b3224442c484d91222132438c89f11391d2e444874a90bf222442f482b911220aa3cfc8890f3d211e44b91e0900f225c43847f3912e201a3f2c7f30fc91f563f987d48f7f1fcc3df478f8fe61e3a422c847108920d64238834904b211c4124811908e20423c6c8470f1921ae441886a90b7220c42d480f9106203a427c883109d1b5e45586d690cb22ac4324855915621523f8c7f110f1218e3f88862907b1fc441e482f8fe220ba40ec7f1103920ee41d887690c320ec43047dd90761f7241bc875106d20b643a882c8fb721d43ed479790ea1e5a3a4c8990e911fde44c87f68f3b22643ce4727914e1c9a450c8a50e4d227644e87269137226c393488591461c9a3a7c8a10e4d1b5e44286d6802b1d3c00a474b8e9600523a4c7490029457e073805922bd48ae1b581cb05d60de28fdc05d23f545be087805b22dd48a6079804322d546e603291b88107018404152278df614e23a2c0930e891fd604987f4a21b024c8864437812a10da056c08f015942f603290bc84d701941354439812a10e221ec095087909ce032827284df0194137426d80ca09b2138c06504e10b1e04982c68593024c16442cb81260b2a865c09321950b3604982cc82c7018c0b140a9811e02a2055c08f0155069e04881a6834b02440d241ab812206aa859c0652165470e18391b2a2bf470c035418583ae018c0c2915e80e7168403952258baa00c23dec8830f79488e07a80a7811e029a7ddc06303ae06240b147158df61c527b7cf6f036206bc79f4f6f9ede06cc7dd522185ca1f0e07683128f0b022c0e5836b0f0a06823d8c7c30f6146fe0e5805d237d487e0ed85ad0415453e140914e8f0b1e1416251d78b2e1ed6261855e8f0b1ed43c247ed90761fb28a7c0e923b51e96177805d0396475c3d2914e8fd30bbc0e5836b229e0dfc3d2c7a511121fa2406c7f1101944260239108a43b128422a4781912e1e0290dc08701c60b5401e809e82cf042c0b38148a43300b41f352178122)) (q (ReplayFast.packedGroup 6 0x564c888b30dce1c940478085012602440cf872711361e3c41892c927fe263c04e84231eb23d2c0dd81b9057604cc094801502cd39f68108995033e258437387250e4e1f5404a8093065e0d7c73e88cd057a14dc10389a10326494c092899d04720cfaa01c2070279500624f85b8a7ff025404793eca7fb209426a4ffd9ffa23ea9f8c3250d7d3ff649f86e70e4a14cc9f889910e4e40843c78995033e12ec9fe93ff0b32032c0608091119a082c0f781b702d23ff29ffc4bb011e02442948f63013a44c44c753fd8a2214644669131131e02740dd81b9024a07ac0c953fb8db219629f9c30905b14fc628993f1104a4fcc4b053f9810214c49fbc3fd08354fd619286770d714fce04a8091026a135c25984b50abe26529f8c6e70e4a22829f7c081032d4fb624f8458a7d7213c3e853e98e0a483a9f3c83b0ee14f967d981b11e614f8e9f189270c4624a29f1c62b0c62281a976d2ed0e4d4f869f082310472249a9f0c919046625c29efc095011e4f762528458a0370af47b44fa9812a02442bd855c9ed3024c7d48f69036206cc7db4f699f52023c0498f35035e3da27adc08f012602440cf809d20363d6c1678f58a7b718bc2f153d9896a135a810c0950122408247fc8ff27b2231409a88d2a7b304b4095896891ff22dc47c812f11fd4f5e2df82bd084a1922413c7d5104d406e047809301223d5480c82d12035408625e855e8e2b1bb44c14533a042009406581630e2a14cc4d64715a0421c544d653d58916492e44287530d5939f6392809301220dc473e924aa7a70af41b8864527a321ac3f153cf91022212813c885109e1782807c2bd033e409a7d4c08f012602447ac900f036a3ea29e6c86b0c894aee23492baa79717149e4c2bd25bb4b7432253c7a3321cba9e2c0950122130c2c58560a78702540499278926318c43168930a4b71c9492d491d92c20d7448e5021804a032c0b18531277e40844ca53bd840e4eda810c0cb004a4f0c988898d02c6408410385b30ac61b9c39288fb1322067c868c4b50a9743442a55021819600949e19311131a058c0b2808f01224f147dd88fb033e26449de8faf1ec63b4409a813301be40841b1806b0fba1d7a810c0cd004e024413a828504d640829e2d3c32622263447d93bd033e023c0488faf202e06d47b153c3a77e265409286e7131a1c9447d819f127e258419788a10e4e1e343ea87e503760cfc1698370a78315942a553bf812a02443da53bd9322144c4cc47558eaa135a9ddc75311094ee698284d4a76f16042d953b58dce1c4c44693b3909621c436585e29ee306cc7b853b185fa087413653afa39e4eb68ad8148a7570a848e053a985ee0854150826ca4b70af492d42238446089437251f788d20e8c1f991f708554e9e08284b0a74b11b49d1c3a30bfe0fca9d0c5ff07e14e7e9a8843ea1470bbc0e9919082e705cc0a750498b3615ca823d0492146167c82350498b361684824539d8dea1cba9cdc1012733076406d539782024e560ed80daa7270bd4886539181f64e3e023916a915322a4445538d87ea00c29c1c06327054e2e2df85e4a71311142218f3aa70f1d4c44952aba5560faa9c2cf4302e63caa9c1c0670a0d4e06242873aa6ff040c07a8f40a56f118c95b83f0a6fb1904912537b8c2209ca3b2c765013d4de642288a0a6ef1904338537581260bfc06d53738caa441a085c10b021e3cb29b8c7490eb1458602d9160a6df015401851bd85c20c4c3d891bca6db0b8410882cf05854dae23885f707e545f60e1917d029d4da617b82a506554d9e362872ca6cb14fc2d95363a6c64d945d7862f19f94d96319862d174d4d8e6878bad0c6233ea9b0d0b70e594d7e2a0871ca6bb1994246887aa6b716f42f153598c06215442453578b4a22c642288b0a6ab18c438953538dfa1c5a9a8c4c30ab5051608981a4827f051400d813ea69f1984397534d87ae17aa9a5c3d509d14d2636f85eaa68f12f48985345897a13829a1c8850ea61aca054c0f901514d0636c85eca67f1c7c982533d8a6a4c4299dc5650b494ce625e84e2a66f081c2dc533588664a62999d1d3089d4cc6410884b0bc21b4426a532f897a139a996c6e70e3e21c2995c65d0e594ca644d88650c8d4c9e15585c9060a1a82992c7090a1d4c8e32e931ea6431c241a9531f864a1ae298ec32507314c6e25d84e4a6330f6c27453178ac61cb298ac08103314c4e442886b0c914c4625d84e2a61f0c94918530d8a6a1382985c70902b60d4a984c5630ab54c1e26b9305904a2282981c6610c8d4c062e48652a5ff10cc2ac52fd8a624bee040841ea5f31c240ad92f78a62142297ac3b909c14bce384815b0a521422978c3db0bd54bbe2e68030a5db1e3c0dd52eb8f1e1c9a974c5cd0b9600c2973c4bd0ab14b960ef81a4a5c71a1c06d52e1860e1a6a96fc3db09c14b764358884a5b714d42d852d9823e069296bc40109c14b5617f910c937717242f649738112022c4dd872512e61bb4969c89b065e1f7c1b852d1a36e1c4a967c32f06e14b3610b82c8a597223c43452c9896a15328dac2ff23694b1e3808742a58b0174401918f22aa46440058254a58702342368846a583006c12152bf809e02a21bfc36b06fd4af63b187fca5770e8c95cc3f3256f47fc03752b583b6040c902489780b6225c87f8150a56700e4074829b00dd) (q (ReplayFast.packedGroup 6 0x1c9496952ed8dd604d4976550d86021a72a85c6f1195154263928721196d541e38f87211a1954164479416aa07144c28a8a84a52f079494b51af839646ba039c0eb00e5540607594bea96b1204a5a515f82fa457a9acc62126b1524637a9490a3d703ac8f5546185ca51828edc28523b5512e172944aa9ff130c97c524181e24902851c05d214541262329048a56f03ac95b489783a2225a1bfc2eb06fd4a8623892a0a37f0bbc8df514f85c6453aa24c1cd289153f60e88150a74311c49d0539b85f24e6a9dec52d27790b0617582c0914f03bc45348a581da2292a7dc46d1145227e234889e8edb074c3b6489985da2262a67c2a3299d52c60f094b0a9470784a5152d78e024b5a8fac1e323e94da607e9368a9f318849ad537b860a4dea4c6c7251319069e0f081a6a1970bf4865443b887610e425e94f78752139aa7ac5ff0e8d53ce044808b259d53c624685a2a9df1c7c44254ed8dda1c9444254eb84720b6a9edc23527b553a629384e0a9cf0e14a2754e590fa1abaa71c5310a0d5386312823326b5537e17b827080db01b4000800d2555537610a826ea9b7211c00683eaa5734ae412b54d98dc2186aa6bc309056153560b5861ca9a7456c8e854d18dc60d52a67c047238145061509140a99b0e741f754cb81f202aa910c2cf24411d1e95c8746a993083c13c8252a98f121c0f387390b2d1dae109876aa98b1c04261858b0a09530e2c59350a93f01440a14e458c5a189c7225017877e4e2a7b8d49f1ee2405a753c17b1d4d530638385c70c291d9601a8764a97f168424a5277817a02ec93b825281e7083c1778252808703cc0214b15962a2c6c1df8b16a97b12f42ad54bb83c20512a5cc5d3006142e637890b90e5952de28993b4a96b193c9cf4745843a1d12a59c2ef22e51d9606f876500d50f1e02085df078d52c623f85550b2d52be2ea84310ca52bfe57f94af162208d458d54af846208cc5954aff95fa2c2411c8afea95b0254031834d068a44bc37283b7006152ae38286148d33085413946978d2e036434c53598b7a4d6c3329358a9530bdc13654a785ca03c486ec6ab21b9529602780a69f3f3abc0b88f9ea8b717fca2d548d841e52329bcd3790b51528e2aa9136a943070c0769160a93f06d40d78f62a93b07440a4549b8e120d62a4cc5eb0dbe139aa4bc5fb05060b8c07692c507e60034009945ea92b019c03287050c35524e41e877ea9231994300548f842645428bac2e922e9523613b945ea91705bc0e181faa9130b4c77d54879002463ca42d0fd232200240a454838b7e178aa40c5c70bd951fe36f86d90a153c367868ef8a02716f42f0461d85de1ea230cc61d0db218627b6c1c31e553d7e7af901303663db27afc1b5035e3d7aa3ec6f10e5951d62198652a8e31bfca3851638392458a760c70128e93a56a3e8e9503663b02a3ec1b5035e3a4aa3dc2390bcd4ae60098005257151e601c91d1078e4af63fb87589d6b018c0308eb481434af40505477825e136a956c39d255951ce06980d100ce018ca398596a8eb019c03184bb0a154a8e30d92a30c3951ce261850a9d6b3e6c75a8177216305b47534eb580c63e6c0308ea99d6a05a47544f9b82fa05e40b88f9aa13b096c3bd8150a13742c484d85f9213942c62fd85ff21614d869b0883e9e1b09dc786547180ce019433f861ca8df1bdc38b546d80ce0194a35c5c70c3551a60328063070a0d3aa33c20f28cb200c8aa8256a3d71d7440091eb07d5518e32786510c29518613f8318a8bf0b8c8a847478e8e0952a2ec20f28b70bc412a5181a302205aa2cc5cf0cb5515e34594558b9e18528fac30323e9514e06480c70e721a82a28c3a9086d513e381873ca89b44bc135544b85320c62a24c545034547a60e982f323d14f9e0e4810f02a1220e02d81d10ee11ede1db86e48ed70ba412d431180a60f9c26f841c861710b495242c3811a190410982c322a2095444187ab061e1fc433742c386160b0c3db91930fe21dac188866e86170c3418593e70cdd511e29585b1270642eaa22d0bb0b6d129e10484a70b69510e1c29282a883120432583b7087150fe2a98508a5af160429285b109764b5c282543d8af6506aa1dc19b08421572a1cc2b50842196aa1bc88510d6190a419c86b106550d60cf93d2a86721943e654318842190a5abd431286628c40978b56a86704ac09a8ac0a86329f4595812d19a550be032826d004e036aa16ca59013a28b2a15ca950c462a4aa14c88d10961782a13c67f284b1bfc39d54238de61c4aa10c4bb283f1c24372541d8b7e1782a0dc703070a1cfaa0cc1d926e9505e378871289a31b4426885e4a82b10cc22d54138b8e17aaa08c81110a1503e04e940d910a203c228540b8e1214128e9c5650a9121de8e98876a813197c2e28642a80f0f3c1ef8030a433006c90c5405809e02b2934c095012649a29fdc84d10fd456650c8629127144d63198627125127268ac806e931b1c7c39089c9278626fa00ac01513193ff604082b29cfb025404993fa927f128422c48b38dfe44d215dc5bd0dd2433a0b3c48d23c1005600a89ad02ce0aec9df899485770aec47d4423a6f2169215dc9990196030401280190122067c913935f13222334105813d03de04b47d14167802a438c4d641338a7a1c6200ac533012a24fc7fe88fb133239f400a92991329) (ReplayFast.packedGroup 6 0x1cf2b69c81d09255b46285927f0a095b3e3788d7cad9b188c3168d02ad97322411c8d04ad9308e411a8b98ad8f08e466556c5893e5b0e2959692ad831c1c30b56bf8e3e1c8470556bd8a7e480aa00c52b28015aee64782391a1d55264259548ad73020429f841eacfb59f416e41338df204cab5bc8ad0e5d5ad62c28740a417127c90556b38c42197cac356b186be2b4ab57d609193d5ab609284e2ad570ee422556a986be2a32afec6e92bf95a9e355919ead4b1c1437294b98ba252e290ec3d524395a8e2e9825f0c355a76092969cad4307ac211479b903a1e6ab4fc35f14b15a463309690aae755cc5d8476f85ca1dbab4ec3b909d15a6e2939310ad331c1c13296978ba20fdc30d56958c623052b49c3fd082944a63849128ad2318b4ac3568f8102106ab46c67f284e1ae493686b6ad17164c39d55878dd221c444d958710fa219435782cf2d0155e6abc9680ad1303c435482e7233d56b637487212b595a1e19384af0d755a1611c8c36aba708e4ae9444f8e42113a9abd35721e5574eae98c30a6cf4d9c322444f884a113ab41c48d26f14d869b085a4ad0316fc32247518cd21d42b3fc72121ea5072b3ec7bf10a559ee1198a3ca79b22142df93ccacf30f6420c56778b260fe4283567589021edc21f51f1893247c2419c8330c8559ce0339232ace30fe434d55adab5a1d3ab37c6e92bbd59b63749586acd7142428584830b2d59a6182944caccf17acb32c0550485598e180929ea273108489c5661861a1abab2fc4c50dc959764308638acb70f7c2f7565987ae1152b2bc871115a1cb2b2ac71f0e42399ab29c47f08714e1eb1093872ab559462e39648ac9f1a1424e86b6ac8b1c14b22564d87fa1072b25c5c70bdd59261fe94aaac8f1c1cb22c3fd0c35590e36393b89c4b1c8471253c1896a4f02b20c2410be5379e39187211bcd37ce6f98519159158fe18682d6a1b7061486d563d8de6341ab1dce15096a37c2b1cc479085a1152856d0a7209e167c85656378de21bcc6b956358b8a197c32242638c361854131869cac670c241cc56318cc242e2abed57d08b558be12085eeac5b0ea421c562b8cc251f2a74c4bb29d158a61af8a6eac4f0d7c54e56258de21994313887aac471c1c13285c70c2d588633286270d59587e1ed9412ac3b43c4121561b86be2a42712c71f0e463892b0cc54121d557a639195e8ac2f123404e844cac2b02747375613847243dab08c3a90879583e28884e48f171e2c3c791150e4e1b3c19f55fd847257f2b06c239046a2e42b05d1150da60cfab04c35f1525581e1ae8bbca18f431c38952d18dce4b42afec74f222a213419f95fd0bc958161af8a2cac07173411f85ecac031bc43798ddeabff1c1437255fd8772049427355fb824a57e628884e2abef12f402a805109cd57d6ab78504a7fb4ff442855f3847257c61df90f6abdf049419f55ed83d616daaf5c6690dea1cb2af4c4b52771579e1df9330abcb020420e55e3813a06f2af0c5131aad577e11c9586abbb04b454355db909a4d6aaecc4ab2539575e4308802abab1b5419f5599ab322142ae9c2351735574604e8b32ab9f1bcc65055cd8a2633b2977c5f30bda0f8c97751c5a38a1afa8e4d1c90d7d572e3838354ab93130ca0553b98dd64ee2aa7d54f067d571e26195c58e12056c28455c3894a16c2ae0c4a50d6d56fe193831f01b556f638295bb87fa1412a88c4a10d6d02960529510ab73197435b55b7809a02b2a87c2070b65113e1df86eb11421d3ca878811109a113c16990168f6f0ed43db55b5910a21acad855b3a902186435d94c1228156c62e286690c8556be25586b6ab5b213480b55ab89161afaad4c727013a1e3c0de55a7a1860b6a999c09d26655696245844cab474fac19f55a190a2214c3ea88252b3b567419f559f8c46508aacec6d509b1566e8639416ab33209426d5597a80e17aaacac23526b5548637d9520ab2711d421c47d38fa61f5441287270d9a1362ac8d30509b5563e09a9306ab1b0ebc23e8438ab171054024841cab131bc437a8e48ab0f1c842df9585a1ea178aa1bc7210b7e50daac1c7010dc95606382861ea5975024965955aaaff0d745e1557d887e11d422e54f7812a00c409d94f6aaf71694887d10f0e2555e6434884d283955de37386e919f955d637386ed12fd55ce1b08a86aae30d745f8556f8dbe1852ab6c4c5006155ae26d84d5067a1342ab4c15b29c5559e3828504aacb127c2d8556384f2180aab0c4d9104a2142aafc6ff0c3d55762638030aab7189ca1155598dbe1b64282555787ae504aaaac6650c4e21e2aa9c1dd035955461dc9412aa9f1b5426b554d8c5a1abaaa5c5bd0c42409aaa4c87d0d59551637a86650e59381eaa28e06aa8f04d47fd55458cca37faaa1c2ef23b5550633086691c0154fe09a812f147154f633086691a0554ee25a91d2aa73131c372481f896a4b2440f84d4aa6f131c0af9324aa6b38ec2b28e22a3db03c48f6553387fa5312a98c51309b554be1af835d149d54b61b08baaaa57197c702552989420f5c20c5527970204d470655258dce1bac66d55238cca4e728bec05b22f94c4e3909312aa43144438d551f8e3e21c44469416aa3b2234389551b826a2dfaa8cc35f06ba28faa8bc1930822063aa8ac1eb0731544e2038618aa23128c1ec845caa1f1c842df9312a5a7)))) (q (q (ReplayFast.packedGroup 6 0x2cfc517876f0dc244a23b7cb072f0e4d045b78b29167e0d7c51785bb16ce1bc44838903049e09945b486232f2a2db49ac86650472180c42d8859115e21fcaa295232c421abc23281d30edd5e56484888b2f270c9435f86b905560acc23d830501fe036cbc8c1ff2f1f0e0c1cc578986e6093c1a85341960e5e1c5b786f10e522424445932716da5e249a096030bda17cc2dd86e10b8e17242e58b690d2e2ca43139067067a2cfc7fd8053006204441aa8353049e0dcc301939d2f17216c4575787af0e2d9c9a08716af0f5e2cbc38b6caf17445c5b486210cca5e2c18486af163221f442594f92f1b08e4594578ba22e2da4374871f110a199431085bd0dea216c301824f05555e1e19297870d7d5e2633089bb16d55e1e38e841305654c9e19294810d7e1ae42f6847b264d5e161a7839921ca0ac2bc1d523232e53e2bc0c6610e421b9c9e786f10cc2171439086e704fe180cbbfc87110ad5df6078846522995dee02a9060aef3210445685a30d4a1cb29e6c6e927995dce39281ef26f1477602c91dc84df44bc137576f8546085413543c788860f1aabac46f24c9481607f806103ce4812a86c09305fa036aa4ac46927070e8c1f5422585960b1c1128652940b0464a514a018c9e54324ffc5c90ca927f6246911c93d3092c15749dd872a063a4d7c06500c20ac24cdc6790ca9265e12582ac92ff03a4037496d8eba47424b3c197027524962108652920b08e4a7c46fb86be2322069c6fb0e1226ac48286fb2aea1c0438287090db62574069806700c601841af899f135e232438f8529032e4e0c87d934507720f6c4cd85bd0c46409a482c6fb1116018c0308021002e2414492897f12ce144c4b688c3028205a24b6c06311b30184010801711b1249648289250e12018c0308021002e2364464492586be1c2437d89aa920b1c2437d89ab0e122574384835f0a622322445c88b0e12265a445c88b0dc601940318355132d23660a18194911725b4bb98a01124a27fca4a89fd00ce018c285850f0a2223642b1955b13ba22344458821216e5514502976f13d212d426b813512095dbe380806700c6130cbb748d9aee62804294835f11b15dbe2c5850e924b5dbc492806500c20c941585495a92a5ddc4cb576d8a765db2bbbc06500c65dd637086d906a91b5e392832f0dad4dc69b8806eaee74d4c4cb47558eaa1c4abb8c7072e621b841ac576f92da0d741ad8a01132e23642a0c54122415db61ed9344a8f30e74a3c576b89161062bb4c30104460b22abbc6112de14d6637a9358a4830b9c920437f83960dfa6cec71f1b3936e638f8db8a90f1bb4abb520d8e4648328aec2f322b9519e1499466a55f071495753298e424ca2a25c05b290d4aae17287710f92512a8c5c5ff2316516a8f5c16b23d643f40a5801100064aaa8b1c08922c55d9e023911eaecb1ba443848b18b4622c4879576187fa14c420e53b38dd24eca37bc6f72ec2160429585b6aec3268424d976123c55d8eba9873eaec312b425592830a5616048e183070a0e0ff434d575f8dfe1a5439e575dad1a22ca8a3c5eb2c06501a38cc10323651bde37b871907261cfa38cd1470b5a1bdc38c575b84125d4abacc53709c51bde37b91479aee081c8a352e38d0a4b8ababc62725a1446625a812d09ae4464893575585f64e5aba9c389070e036aba8c5372a1d47268e486b6ac5f02040ad8531032951b619b83350e0e51b42e39699280e58bcb7948a99152505a522ca4506be0d845d04a4594ee0d74522574f818e032434e445b811e025422d574d812202542af574b82be51faba4c70704ca057c1aa5747ade654e2ba2c15306a95d0e0ad95c52e831b8c990573f863e1a0c35d573d8db61b7409143e387c65902b9dc5cb07a617aab9cc15f26415cde1a782a10bda5cd637086d906a55cce30786e4ae631c1c30d572f82b2065ab96c05302815cae2e685ecacbf1c24b2f57298486085489452d3857a4b4a6e0c5191b810b5e15e82d6ae4f15dc9a85433a86619126dcc7250e4236e2b7ac7251979367639187251b3955ce33b8654a0fb5bd435d5061812a55ca82dd05b20fa3e1c1699060a0b7416c16782d51f01416e7ba82d120b55c96b79941eae470bd4165541f8986507ab90d1d70ab95c7e17a82fb0ca95bde17a82c690f319741b98878accf17242f696f700aa17aa7cfc6e10432599a0bcc35b194d05a67cf817902d23af2b8ec2bd21895c6e0cb815b03c60e3ab8cc1dd0232058ab8bc1df226d4b0601592c0aae70ea40184a5594aa55ca3f7c7f10fdd5c560a48009108d5c4e2898aa094ab0d741af8a54ae230bfc164570f876a10dab86c6df0be15c2e32e8654aa4b1bb4a92570982b644a49909707860609b2b82c3070d415beeb7d8c92ae070dac52057018e0e5bcc37253cb8cd24f2a980c2cd2df24c02b7fc32f24b55bf665d82bd1a155bee73382bd1b7d54e63849538adf3196433e82c6adef172432c91c70bd95bce19a96f2adeb031c06486a0ade70cdc01856f1860a09b2161c2f105855bbe38484c7066e1b92a4dd4c70b2e0794a4d56ed8e664e7470f85651c6d5bae0ad834eadd3502c38486e306a15b9e37692d2adcb144c68b56e3ac6e1c4a036c05f00d95b862a291f6adbf058499256dd822a045c37256db8236142a8d7c213235d5b662648438adaf0f9c20d56d585f6) (q (ReplayFast.packedGroup 6 0x30a465a82bd1a015f46074829b0d565ed2764c523051a3b22be7d791070a513c1cc820325c55f3625d97cb8e12056c28557c98aca51f2628cc51183e08d45c552f389764bcabd8d33d0a4a5c6e02984e0ac3b056c0ca54f58cc21912a44c4870f014ede2e795728227044c08b855aa4ff188433286f510f549ce2528454a4a319dc9584f57836a06bc7ab521b8732466e2d790e4a31b0bbc12c518b84b242568c694cca12717ec96250738bf60bbc8cd50718e0a5a8cb4b8030a0df11c4a7a501d8a221c4438e8bd8a0231a5c34d84870e7d3ffe18082c89f733ee414c8293050e41527dccfb904f20a2c8354fb9a0c609fc82b4fb584ca0aaa7d5c6eb10e13e9e316967e9ed73dac83890930bfe42927b5cf6b20de17dc8394f6b8bf617e484a4f5d9eba06cc0d78f6a9ebb3d740da90109e333c6479e4f179e2e3cca793c69d24a21a7a792c2a52f7d3c7e7a18faf03623ef278ccfb903623eaa78bcfa703623ed2781cf3b1e663cf4238820f073a462a75ecbff1d7a301460b862118193b9e6028baf04722e62772c231046633f25ffcee51dce300c3138bfe9dd73bac64f823118793bae11a823318393b9e311862d18153b9631586310c66391a771c0472c393af675e8e530c52392275ec6250c5e39723c9ca1112a608e44c14523806e148a335c29b23bd137e01b91d0806b5ec499e84df013e19ac01a4781860e1a723b1c7970f8d19ae0b6817d03023af20fec02b0fe900d62cc803501c207f43ca91a7013e07ac99e84df2f620f6c3c08197099a16640fe8795105619ac0f59203146228d4316871d146d19ae28e8f2483435b7409d409f83d64cf426f85b30b72137401a80e12f6216640d081fd0f2a1e4c8c791a710561d8c04f857721ad027e26f85b90b66044426e80530b32027c09d839903ca018c280815b0a665eec9038031063a43c426683db0f02147457f8ee6813f137c2dc85b30222100403184dd00a60e4409d85011d9607e43358381060e0c0cbdd803121e21e0404f8ee31dc9027e01e921b2912027a771cedb1dd64e94771466ba76e5c6a0fcc15b002906860c081eb0b7216cc08881e502ca15dc86b93b724fe1c2420080e1010e06b40be81eb0b7216cc23c85991e2e3c7c02f83a308d23b440e081a103f218fc3ca8791231e211c1f982df0bea19ac3508f26834316640e081f90f22211c16f81a11e063bd611182c6834306841748f1123ea3bd2769cf190a8a3c52765c2230fe93b268ea83128a470a34035403583d64cf426f85b300a65ec42cc94bb1ffe06c407084cd006a49cc3ae87c70f023b4c388852310561e540fd80b9038a3b2c1c88ec9203a0a641895273899a20b428e4fff8362059409d811124e63ffa01ac1b1006940be1b99514a03b0b4416a8ec725aa3b0a01ac0e11da200d48e8875d0ebe1e5c3e481fb01720714817839120560a5c18982d105aa409496a901ca4e705fc0b78eb29fff03847688fff006a070c0b5927303f55f1e2dd8658af8b10947d6562d88ea58b2be1c1e1034942c60bb90b0af831f2445250b183d63e6c85857bf868e0e62bdec5e92f35452e173914b248146f610882cf23791ece79c8f2d1e661ecc79a57bb805e00b419c83acaf73070c8dd8148af6f022c17082cf22995ed61708318af6307acbd857b3881e16e2bd8c40f082216e2bd7cfbb0036020abd6c21d05fa09aa6face2d1bea144c72457ab8bf251743d588630c6d519e2fd946707e54b1696283f3001a004c8a857a98752594abd3c47308ce168a33ac4730ce918163118604af4710cc2af579d8af6156a2b4c6670ad21cb2891c30504e1187e38283fd0c3d317e0ad8196928714bc632894318c618b462f862718c2171cbd18c21128a0d7c52e8c3501020994383946d06a20ac430d835507020c8c1fd928492875e8c4a18945186a5e7452e8081064a4c7c35f82b12f220c1424e9122af4b19fc30a521380aa484c12557a38a5e3194610835d17195e860aa8194af3f1184249579d984214bc1af8c64af370154125579989564b6abcbc0812ec15e4e2b18558af0f18b49dac6e9276a1b143619584af0b5c64287524f88fe10da5b6c6e30dba1422517ca2f14c6144c52f4b6b98de31f428a8a6c945f146428b8c68920f03cc92783648edf1dbc594490384ca0d3a3b7c76f160e241c5b68a2f12062dba517c3251212222c1af8b3f145e5e44bc286bf16d61ae2bc2c3252f220e04192890911161afc35c847b22452dae1cc871904c25e12483c909160e222c4818b6f06be2cfc5178b6b120e2d9cbc3837326161b8419b9146af0f1bc4376871f278d241e5b586f104525e1c48383730e5e22bc3a9954d0102535a483c2292f0e5e4c5b487070c5a1a8c37683510dc202041588309120d5e4ebc1978d86e65baabc3c24f04ca4d645b44b6b8cba19943308b6916d6099438393418b9e185a481d353167d1dbe583978716de1b9c9a08b670ede5e4c5b6862d12060c2459f890796da1c7c438887d0d5e19743328b6904ca5b02481d34116ce2c1cbc3979316da240c154978716522dbc1af979692072dbc31686f1120e2c1c481824f167e09945b485bd0cca4d64301885b10b222bc43f95452a46588435781d305ca5e34bbe5797810228babc9cb292f0e2dbc484888b06be2cfcbc98a2eaf2b19ec32a476f960e5e1c5b78b2906be) (ReplayFast.packedGroup 6 0x17ec776482ba2b2288a414cf5f1e311f8e76687e31d2e0b3c74d47e385a20b4c76f4733882217ca37ed06d0bf6422a04fc09f00291be636e94d88a7318ec43187aa8a373cc42ef8f3a813f4d4c04f851b142214e437e8a230c42286438382650df11bf604f851b0a72025404986fd0cb21b7c04088f3011e009400c8093004e0c9491b895304961afc5018413081e04ec82d84e50a2a279a37eca21013e146c29c8a25019e033400c8093004e0c944e38953057a1e4c1258fb514321a84334905e8a73284404989390c4a18bc50c8a230e0e4edc510853906e6271c4a98233057a260c92682990fc61ef416b45399442024404989c7018200648b5808f004e091c4a993e113060cbc29c8309057a0b5c80c8f730f76445419f81b3122114e64a98091138e033c065809524620e644ec89110312081c7ad835323ae3aca28dd46f14220e1428d89390c4a18bc50c88b31445146e1c2946f0196030428d8a2301020c941cc92370415146e1c2946f14221c0c3108f131431109e394809501263c0477e8f0908d20d1c39c8eb71e0a043c0e485450aea524ca7e409f802a027c21393531431109e00a8019004e0c44312862126a624e4511832504960aca188d353142107de04a80930cb1027e06680cb1e1e3b0c04f8707071d027e213809f03ee051c18885390c290c46787851b06211be606780cd2545146e213809f03ee051c28d85398dbe143a28dc6150cba024cab987171e1e109c7128ec306e6284451289f50dd25f54501856523321cca213c095012215747878427019e032c04a809123ad109e04a80910abe1b6c36f86152faa0c4606780cd012a024c93541f7884e4efc04fc09f1e1e033c06585970e0a07dc29586f90a7107de25d85250a15027e78785f50dfa033c065808f005213e4278974d0b2e166437c8539099a1384988831121b207dc750809f1dad07de04a808f0122146c414882b0ff61e541f89495017602cc7678e9f1daa06040d881f68df3127c20e453980520064b6b44279d863c3c04a80930122109c7638f011d6e3c142a286f8884f3b0c7878095011e024421386f90a723a7c74985451d4514e67878ec30dfa03340658095012214e47678f2108de07341c785f5019e033404a80850e0e0d1c30c8f271de60a1c174917301c6039478e8f0a8a733c3c76186fd0a721be606680cb0df20e3a759c6e30ac227d237cc09501221c1c1a397310dbe158438b89f48a730e8c23485f5019a032c04883f3100645541c783470ed63b142a28ef6884f17d437e809501223acc75f8ebb0a8a11bc1d185390df2109a29ccebf012a3aec0488eb30a8a14e476989f48df33b7440545398df2025475d808f1d2200a400c8441088e3ae429c83e69d87445c7614edda31e0fca761c983142200640498027012200543838f13138e24e412482351dc23b0c1b58edc9e1f1bfc78788b328de2844511862f12720054789c2650c361b841a84f0fa8de0e144d64ef1929e287415e89c09da70254048855c9d9b3a6476e82d51df524fe37f85cf2fc51bf637e911701263bfc04a8f15012249a451086411e3624fc76989f51d9a1ce42ae4ecd81223b340498ef11dfd3b4e0488ecd01263bfc04a8ed30e723bc6787836b138d3a7604a808f1f5227d421293ed13b124fe0498eff012a3c543208f1b019e033477897d524d51bf6c1c86fd011e3a7404a8f151422188451197d51de24f0c510893f1e26106422384a113b124fe04a808f127e00a400c89d907ce109481089f4afab00a400c84ab27be1074bea84189de3033c06580950122475c0488ecd012a3b4c4fa8e7d8986158237ed46f0e2e033c06680271cfa1bf435082731e3617e477858398a5e2862c1bc02f005a0ce2c1ac13702aa14a40ca5833805a1324be1c55f2f8615622bcc42d0af21562c18c093012a494ac17c58b24754c562989314b05b167c0e381fab0572b6c2468abab03b607466d58298ac642e2c13c22905656096a7c86030452093c15458238a5615dc2d851d5a3aa4902c10c48524295aa609a96a8b03f5b3467b862719f560761df8ccab0370d7464e5819974a33ac1198c24ac1b583463b823117e5605e22894110bcd60561ae8bb6b0270d74524581186ba292ac07c88b15a9576e19e95db0e9d60363b78b7081430394a4a84450141409e2de9026b01703ac8e758098b264a2a5b7cb6f026a37c2a23c57f288d601e6f6851915856016289851715a9600e5ae812f16656006289851715b15ffe70686211c055ff60b1802b04e55fee34386b8aff32df43108b80afef0c7c13082b0afeb5d5435b57f3895e1afabf8c6830e315fbe34186b8afdb1fb41be514b81e2452abf5c32f057a0dc2bf4c5cf0d121952bedc5610aa6143aaefc2332905222e445946f15b50ed61da8551087d222e53d961b11165f8456b488b94c65f6c569888b15b218b437495df14f55f9e25e84e32fcb157ca5d8558a6634cc4a8e57e38d121852befc04b01595d7639292d0ad0f5a1c06d488b91162374bae57dba8de2b6cbef97db14915f8634494e6afbf29ec46e97df28de586c56d57df8dfe0e14132946d06a15f761f084e0ae8f5d1c01857db86ba29eabaac4872ea95f6638085950e7d5f5e37f86890c2d41ae261970e9e1b41ac7868ee8a0d741ac140827b20c541ae82b828d20d55f5629a83e6afa7))) (q (ReplayFast.packedGroup 6 0x27c012801913b223f40a0890b86be3b5c45b48fd83f2027c744862711de2764047809111fa242c2938f709217587c48548fda0423a4c00c8025027660c406780c1012a3b5c486890b2aae3b4c47e84b1121210942468ff09daf60c47b4835f11d6233c15e88c09d270d7c46a4a2587b64d2498648ef8e22027a22dc3e108b507e604f8a2503f23a1c4778a2503f23a1c04f862d1d26238c74ec35f013d3a1e04f897b0c5a189c4b8955712e907e651281f9013e0254047802500323a1c74e897b12d625943168971306225e4212893d027623e4769809d11fe3cfa76ac09f13e618b44f64e9d9d0e07e404f8095004a0064048813b1d3a60c476a835f116e233c46a88d111d6067cbe24ed58032009409d88ff1da714d498c4e9d944a276604f88ef013e18b44ec4e89813e23be1af88ee9d0f07e4512809f03d600547438e9d1d1223761af88dc9d3b1c8c39289b69d131b9c438884106be23bc46a88d1091a44748738563283623da743c6e712de23144bd896b12ca14643919682944b032c06089310415286600c8027049527661af88e2932f4f8c04f4931872e48da38ac6230c5a285a1d9c931013d07e606580c101225c9c105409f8196030404f83b30a5e280c0fc871513ea265c10588f32042279c28a813d13b207bc488413da042009400c813c93b33ef40968910932f025404884eb09de1582436c56328351c5629789110a5e07e447983b3140607bc06580c104161c544798025003202444c1813b02563e8a38ac19f138d07e604f83b30a5e07e44368e9d13b240844fa8a03012a14ec38a85630aca289438084bb26224bcc4cb92f7030a28842129047208a167485047158a5e07e404f83b310da3a744ec902113ea1c8c501871514463a1c7448425144a265c51047158e2a28849e18a1914491c5638a902113ea1094391889b21aa219436895b90c853a1e04a848d1d0e21dc767c3b929d13a26501902113ea1c8c06780cb011e024439485971432288c2468f9320623a2488e81b11221286681089f514322844756c3db29d128663748723012a024c43888ad1d5a28849db8a190cae1bd49954eadabd60ff450c4e9d880253a2436c1f910da3a7404f486d812a023c1ea845683f314bc1d9809f13ce07e44cb8ead10da3b3c297809f1d9a0ff45088a190c4a188449c930f14453b3e3808997013e033c06683fd09421a6c39d486d9442280c4ec923b0cba0ff450c8531278a17144fa84b5084a20cc321886910da208c4088ecf08960ee41df8a110bd61b7cae289ac9d9f0254047859b1f22112426a4ead8a5e279c0fc809f278a27d42b189971d5a2882419c42510661522766c095011e0f5c22b4ebba826100435b49978a5e60c49e18a111446188450c8689132d07e61d980cf019602540488ebb23ae3b340fb86d903f24bda766c6df03ed3aee297809f07663aec763c0cf0196025404897209d7728845018a2513ea279c2b28ead896a1bac04a808f21aa276422c8e9d8802116a74dc0931d763ab274cc2d305a23f121d9d0e31d324f7c4ec895301260ecc9db8a21012a023c488809d1d3627d42128f7d057a271a74dc0912e4d3a664a98015138e0ecc74d8e99144a244451180cf019a023c01280190126024431f82bd0cc21a748148f85033e06cc0d889f51fbe40e481094029d37244404989c7012a0244a738fa90d1227d4510819f057a3a748114e99a4d22882415c6e9286d0ece0678e9b127220ac74c84ab0766472274dce9b1d470c9491b4e9b8122033cb9389f5143203345118621142260c4510869b0cbe478c51286f512a617144c189c70dda0254049832f057a4f4c9069086932f0254049945890df1b743708614813f3a6c04f8069019e033400a886f0e0e09944cb8f130c320c941c28f2690df027c74d8ea312a6260c4e3832f00d200640138a191d8e0c941598229049660c498f8a210cba171415e93d30c8a21a443791150f7e244419f81b305b53b1e7518a1912a6271c4c18a230c422844c188a210b8a197c762c2bd0c8a21aca764ec384ca0ac24cbc019004e1c1c132946b132d3afe04e84509d373a8c74d4ebb81263da47db8f9d02d622da75cd3e51f493ace7b2900b03663eca751d35300293a7e144829b052a415274dc09f053a24e274cc09330622844312862f14324edc511409f819a009c00a8e9b1d66027c136935312723a8c7dc409f802a4d4c04f4e9387ae116a213c40f0be5027e04f8eb312a63a6c50c9831144222d400a80cf019a02540478085012602444e382bd1d3e3a4c7638e991e023bfc77d80e30bee11a478486a10d36109c35181cb25553a7e04f8eb312a660c451089c7057a3a6c50c80cf019a023c0498eb905463a7c34d8a230cbe42047c282d520bd3a7e74f85f29d73027c75989533062288400a89c7057a3a6c06780cd1d724c7c35f86a128360e141cc919b069d3ae674d8a19013e60c451080cf019a024c34d8a230cbe3ae48424eb39d36005404f9831019e03340498eb326a60c945108a19138e1a6c5118953057a197c7849085054a3ae62fd90689d6700549a98eb29d6f06cc7b34eb39d36027cc188a21004e033413689c712a60af44a989390032024c0138243130608c414390529d37027c00a85c71d365cc2751c01924dd3a7e20786be9d37099474bc019004e090ca404e939dfe) (q (ReplayFast.packedGroup 6 0x1afc2038409080228749bd8699003a00ac106905b028628540b28159032207544f980df1f023a847c388d51ee9037e06f9083204a06cc58a40df81be3b440868f1081bf037c3b291a1036640aa50ec161142f1c242844a15a0b627c44f9cfdb1d5e3f2c7f18f4301be48924f8c9f113e62c5c0978b1093e704ac0968c2293e3297c514813514ad27be39187251b2d27b69c48fec888f27b47f884471e8127b622484431e7d27ae71d85151c1127a61b582c493cb03ac8c089bc93c7184418284852fb21a8432c86e1044209cc0b0932093b705ac0a749d78386053a4e9c463297d012e025814293a3110c4de8641138320544048428937f014c0a149bd88865e7a4dac2f105121da24d9c75d00e1265e1a981df02452636176937692eb19dc9a0494f80220faa4a4c94920ae0a7476d494985220a4c77c494794662d640978b2c925354fcaee8b3492433e7c122491f993a30ec11c8d5691d74cac35c48d581d2489245bc5971d8e036a2a3cf0d116e3a7c2a38f0d116e3a7c76f48b79e1a0a3c14a827d1ddd151e1418eda87675c7c33e86b8827b3e6c8588ea8813f151c09e83b3013e00640138243290224a41ae89748767151c09e809f0c560ecc48a85db11aa22dc4758921084a17143738e93123d250e2e3867f0dfe3aec30a492b897657fa2a4c4010bd504f600a854707660c9435f813d116e150c067854928360e141cc820702b64c2c37186e10bd6100420690fa8a930ecc2a3931f064a152409e4715840e0e622a4d831019e03344da86a08a8f0ecc09e809f0032009c2a486310a8e1c5448a4547916e0ecc04f85490c621c8c37380950032024c0138091128e08e41258943132e4edc49585bf123e0cbc15e90592032151c38690ce928f250c04f85490c6224622a4c54912870ecc09e8019004e1c56192824b1ff915264b8809f06ba249a22dc3b92bd10ece09e845b013e0ecc3168633124e020438a8019004e152404f83b30c5a116c4ce43b3827a116c50583b301021c5400c8027134e152613289e888b722dcc1889430882252445b8723013e250c3738885101e1ef444d88651062253c21286270c66116c06680c1131a00544d983090656152415e82d721924c4c11486a50b765aac2f74549928e15244a649b3813e189c319813d13660af448a894d136b020476149b3916e109404a809321921a9c83d498d8e461b9c44d8831137a247c4da8549896a15242b19831019e033400a941b0d3a588a4a7d831131a22dc22d89e3013e504c1dc87112bd1250ec18894313a6555c4c649439286275c45b845b13ca12d4391809f0dce2704aab8a170de617144df832f219d250e04f86271286253c4d99557137926ce04f89d9045222dc39186e7057a226c44288650f7a0b5c35386450b764d324a7c8b7013e250c3138723027a1b9c4a789d10102276c11488850f7a00544d9826529ae0b5a4edc13d129e027c040862713a20abc132801493b30f5c2f94943813e189c4a1894c937f3a1c4b24943aaae250a4c6c09f143a189c50a494f813e275c319892088b7116c09e80cf0182253c4c6853b07b64bec51284b0931b027c00c802704863b5c89a494f88b660c445b8949929e243a467d5a50d7522de0128019119e050c04f9021129222dc81088cf024a25ac04f86e7306227c439089b704521f3c4c649b787b617ca4c6c33f065e26da4a4d021013e3b544f986272c3e27ba467d3bf119d248e373842292031c9439089be91df1b7c36d97a4919f233c4b589d911de240447589ec9203027c318930f124523be4b58901119e27640f5813d013e2524477898d13d61b9c21189951397158c9794949919e081c09e49019396233c4b581eb013e1b9c04789db120204d44a4809d143239b497549d983d604f404f86e7019e030476a89f3306218cc31389f1124627bc39080812aae272c4a489d913b622843c68a1912013b3624685a89433027409a81bc93b314ec1ed8ed30962107a45bc9ed0c62188c49188b713dd233e9df88ce91fb14a498c48d184ca5baa467c09f011e0244480813d0e2214c446748b78032009c192824b1f6a00520fcc26501022864157413d83f222dc766983111a223f44b58979027a23e47b482bd127923f645b896291a3150c4ec81f91d9a60c446888b71d0e23f276bc3db2c95276601280190275253e4a78ef113b2275a26bc4b5025a135a766c8d1116e027c4bd862d12e13a764878ef11ed11c5604f87151416189c50347158e2a027a468c1f9116e027c04988d1027a23e47b4893d12c60af44bc9831276e25c431189749d270af498948d19d26234445b81f9013e009400c8093027625c447e8623276e25d2749c8d1116e07e40128019306204ec47e49d9812a023c0498091013a3df47ac8425033e26fa47ec96b11f225944bc842513b1234645b88d112e223ae2508ecc91a322dc04f8631261e2462467cf711e3d22de47e81f9012a009400c88cf204222dc09d89d91d3a487446848d5925660c449348d1813e024c46a88d1084a23acc188e9293b3025404780911ede276480a81b51ec122de04f835f116d242e29a9202919f009400c8141121623f40fc809f01260d7c4678e9391c64edc31188e8921707e400c80250282242c04f4e898a2e23aa467c35f116e23ac460901b119d276604a808f01223dbc7d648fd83f2) (ReplayFast.packedGroup 6 0x3e168f78f3f09023b7c7a44f81806e4aea7b9c4671e913dc601382151e623dbc10e8f47044210142f7851b172646a410a821d1e8e088420285ef0a362e4c204936901be1ada5c9cf351e623cdc1678b929edf088410e8f35045203f479b82cf080a3d1c2f7851b17270a3c5c94f5b9e56016c79a83031e123d6c7a18f6f01ba03ec07e8f2f1e6e070c14597b69edf14c48b54f5b9e5614444a78f3701fa45ac1ca81929eb30854151826c929f0a2c4a74f0988de3c247a2494f929e3ccc0ba8f6f1eb60b841738f351e9252547ac8f3e9edf0194400880521fa1d849f389d7029a053c7968f2f000602bc0e781d1012201ac79c8f451d1e0c0c07d920521da3d1c31a8f409eb7253c79981751eb63a3c07485230eae1dd40a6814f002202ec1f54f5b82ea3d6c23180f107d600348be8f2f01e63d1a7adc06502ea3d047ad80bb08e211a4237814f1e923cfc7a2877d060a025478487ed0f921f7495a8f391e5e0df4452836923121bc443d4f5ba4ca103c79d494f82ea0b8c10794c924ee1e9c3d590fd100a253c0a647f7873a118c1f585df00820e743fe87f7078e3cfc4028761100621847b48e8f0c6a3d842408f370d563d6c31b4f6981d601ba7adc5f71e9217ec799830500ca20143b0918f013e118c02f80f125663d6c74780fb01b606fc0ec919105ca3ce2793cf2707e53d8631a80f31e86104479d839d031a03ec23191091e62146c14994671e660a948b5801d2de217d4b2583f3174e292c401835f2cb918d60798f4308223cec1ce818d1e923b543528f3722123d8479840f381e618d27b0c2931e9918d61f4851109161052079c09f01f60184231805f009218d400683a31e7e3d8407984811ede17ec7998305242a036c79581bf03b607647a28f390b36529c79b8f690efe1c440ba882f0a413dbe23183f09ec301242318f490bee0fc435285f70c6a004407d8801100643f4430929504ea45ac0418165029a3caa31acf611e9217dc9b586a51006218494a871104ea0a1c14986351e663cc42ed92109ec3118c1f580f3813e03ec03084631002200c8c790fd22aa205c0798f691e6e3d847b24f6981f6018417d975501b648547a281d51e5620b608594fc81e7463c40b880322aa200441680fb08c6121c7a2859b1eca3cdc388852102ca44248b58f3104ea0a9479980f31ecf0e5479c4f6581e21aac24a4f618b363d140ed80db05be0c041828f351e66084c2fd828304a93d7e7a184111e753d6e0468f3f01163cd476a85fb1e923ccc7acc64f0e893d4614b97b49e9b17dc28d936b1e4f575c31b4f21853a01c2405c3a3113e202c8c7936a876b11fc1da4f1f87460e7c79e84051e753c7602e877322a22034009842a9e37022ca474f119e8e1a9c78c85ff08e2104c7a187110c7621743fd916d1e213c661418f469e2b09fc78a87c524813c562ff8471231e46ac788c3f30026516a787c0f105e20a048374f0d88a658b2785c0ed038e0b2a784c46908c63cfc7a08095240919be7848f3522ea1eac3f8866f0c7e190479f8555220d3c2624181e700c24dd407d8f2f0386154c7954efb815e17e414191750f561fc43ad863f0c823cfc77d91069e0b3d04780c4091e793bfe10682132e223cd23adc6a70506027c171925508ce11cc7a08f451dfe00141098f3505fe48143ad8e8e9dff1a9c2fc828305c6476412a42cb8d4e17e414182e31dfa022c0058f3504aa0bfc3d582cb0fe218fc3374efd85c64544a4682131e624b5479a49b58bf227244da4efb837e02ec77b848b1df64dfc79781c1038e3bf277dc47d00ce1a9c2fc828305c64dd479a91750f5645b43f887570cde18fcac684531e764acc2048e8e9def02ec7a08ed51e7a3bec77f8ef71e713bfe0e981cb1dfb3d142aa8f2c9df70ebc23e86a70a1a10fc220863f0926495441d881a9def3d0476a8f3d1dee3cb40e481cd1e563be627f8f449def15547a281d11e56046497249c98002002c4e44ef3811a11843b44ef1a29e3caa777c1cf1ddb13fc7954ee1a3be3a3a502cf2b270a1ea21c9c3931e72072c0e78f2d140a3caa76fced51e8d3b6e8658f349daf0a347984ed59daa0a649204ed58bee118c3e28ed1a31e0fc275dcf3705ce1aa413a80f11e8e4914754c8030ebe4dac003806e8eb71d6c0374e9f850e3d1a749c673209220dc4394e87813e1a943538f411e6e0be44444d978bfe0e7423883f293df0c9c35f80ff0565278e39089ee81bf037c1c189e296db1cbc37896ec96d7145c28c8dea962b14c49f749e38c220c144f186b508121d924f1c611060a4fc413844f39f923f5c1678fe089d713cc27586e492cf13dc27e912e8ecb2c5413840df93c6259c182861113c60ebc24297d90d42192c3b280de8c0b16f43024b59992631fc2898c70962f06ac0f44765819601942f685eb07be1d9434c4967a4ce149c25d850d268a4ce42c6840507ba044c2ad81d503ba259a06fc0df00ca032c4f183af0c220c1413881612aee007408648d591aa0b4c1678f5091ab3d34168900481bf278c06f858d11a9037e4f184850c220c1406f8511064a1afc918840920d6287458ac699056528be5178b6a962350ac54d4a2592522b2250acb6d264127ce28186e481bf278c06f88d5a61e14323b2c161021b5bcc99040df8c22130c24283052fb21a8497f82750c7e031435180ab064a))))) (q (q (q (ReplayFast.packedGroup 6 0x36c90a81d903aa3cac79c8f2d0f661d643f4863f0bea1ca4350463b831a09f413a8f331e8e0c1c17d8f391e6e03c435594610c73440c8fd418d831a18d62088f431e8e103c2028f4101e63cf20c6cf471e663d242fc82f104fa09d40c686351e8643241538f370e2218ec42e916d100e463412a90831e723bfc31f875a8c6b3d1c209840b1e8218d479e418d9e763d1c79985f904fa09d407d86a50d4e3d0479b82a71e62146ca2e87ab100a218c29c8f43031a3eb47a2840908e63cf41ce8fb68a731c4431c427d9e663d1c07d885f1e9214e479b90cf221245ac798804904fa146cbd586a51e0644762048f40a19f3d1c2fc82f102ca06347a18287219e096229ccf470bf20bc414186a71ebe3d0c388853904b14326798851b2f55217e7998f4710be3cdc1418f5f1e86432479e908b1e6a44749c884050a3617cc5c9511d84260b8c7a3828302ca094c867c7a70fb64622864cf4705063d7c7a182e301e617ec7a0840f23163cea7afcf47031a104c9c88f4108163cc43fb8f3c90bf3d1c42f84131e82102c7b08f3c90bf0bec7998f47013e03ec7af8395069e608442f4f5f9e863d1c38e82870e222f1242fc061069e020c00c97552dd118f67a3885f01f63d7c8b5818d1e86020c1818061013e18f479e80f31e824ad4a714f5f8606076407d806104ea0a8c1528f311e6e3d1c04f863d01b63cf4864847b1e821fde3fb80f31ebd43267a486350bee1a9c7a0841308ea3d0c79f8711292a575c31d485f860607640308019008e01247988f3b10be09d41528f371e8e18f479e839d0fee3d04858c7191e921a9c7a6485f9e8e0c0c00e826b068e3cac13685f500c203ec0ec801901b6117c0248f3b008e3cc431e82931e7a1fdc1ce8f4107e64ad440084131e8a43f47a181d1213918f603080fb03b2027c18180db08ee3d042428f490d4a120c7a2845f072a3cdc14c80f1210e1c442cd8495102e217c31e92950bea3d64202851aa143101c7a04667839e0b942058e8f01d2476c0b882971e66460c3f687c906fa0c6439486a321963cd4045918508be199c7a483050c221a7a84ec175029d422e24280fb00c2024ca0c83011e72036c90a82ef03b607547958f45021653f43be915529924434798508788163d0a842c09f0bf617e479e92351e91420e13f80b104b142060e7805b001646448d291ab001e096a005c0090016427283dc3031e2a3cca3cec2df05ee3ccc109875984b61dec9f346378d5247b2161c46d0585114e0e181c504f73cac1a38f38847b022c3088f3d00be3d1c06e80c9018a031c060823d1d1e03fc07d90191e823cbc79b84630d560b84167828f233e0c5c0e387cb1e8a20747d189d31e8508f610882290c223cf47a385f501ba032401b829500de4aec3ab87590ebe3cfc3d7827b0f3a1f2479b82e1059e4db411e83170c7e146c35583a91e82114c21c427b820a3d0413d846308ce3cf43088f4884f704147a080370bea09ec95b8f3c84f7040479781051e8200dc7b485f504521d5c3af876122da218440e827b1e6618447a48f47052a1a9431b95010a3641b62018f4284f70844174827b04a9259e0828f4108c6119477c8f3c89bf03f4747803702023cbc0828f4101ba031c0e1816b20da3ccc26f896704da09d44edc06b09d7456c4ed44df81ba03f474781011e5e41b4799816b038600dc06384eb1e7a137c136827500d61d5c3ba814e89d7040479780fd1d1e04147a080dd23d5137e06e80fd1d1e04147a081011e5e41b4799821f044205ac2758f4309be16843ae87972915259e23184651e7a259c7a2506d83860ba48ed506982ca05ac0b18f2aa08b0b841678ec89f0b07440e681c71e563cb479792a71f0a3a3a7c8c3030056047c7c886e52a721c141394f91821200ac0a381df01220c0c03286d90c1209b4139827520d205343bf90fd100a1d748228f3d2a6e43b4a29864b1f2141160ef8091090a036c82280dd1dc141a6795817502da05c47a18f2f1d1e3eb407d92330a1d417e3fd877520be0d1c7958171029d417e85e90b31e7a41662fa83f0a0af3d0c38d81830e22294a818cf470d560c2424581eb020e01f403f840b1e86060414c9030a0ab11948f2505381ba3d049bf80ff080e3cbc7478f431e8e05fc3355047a3b63cca822c0fd1e6e40e414c8f46a07303ec79780ff1e8203f479b807d00fe102c7a38f430d5605bc818c6bf14a140ae31f82c88023004400981490ef60952814c801100643f48aa8149001e0952812c817102645ecb8a5023813e3d1a80dc5fb1e8d406603080fd01b540560e282e5108d402e14e83f323fe477a802c1c501160bac05f87eb24563fc60d28f2c9fdb193c1644fe181160bac8c84fd785c60ba479b91f91e693f2614e8f46875b0eb49b74fc580ca148c0358f310066085401c8031075a3cea7cec1831f393ede1f9936b0bea17ec7a48f33054a5bc400e916a9f5b018407d841103b63cec20584131e7a3d041ce84631e8e027c7b086351e6e121c06d82df06020c1479a8f33042617ec141928e9f47070c2788f2a9f3b13c47a14f9b868e3cca7c3c8190f2e07ea7c2cf3701e20a3401b806f0eae1fec7c28f331e1e3e6a7c2cf3701e20a3401b806f0ebe1f243ab87fb1f0a17d47c38f9b9e923e4e2408f91a92a3cfa7c3cf37051a03c41738ebb0d524ec418b82cf1e69) (q (ReplayFast.packedGroup 6 0xdc14a806b0eae1dd40a5486380ce027c06d937506060be479a8f331e6e022c109908501d23beca2f485f85e20a2422f848308ee11f43398f451e823cfc0758ef30ad61252416c2ed1e920b8479b823d09bd206604f88191e7220b479a80bd01620b7c08291a9111211ec23a8f3d1e923cfc2fb83a303163a3c41c97ad228209d47c08f3090730d1c79581712015062e10e82a52f5a062c38d481985ca0bcc40c482d85c20bb440ccf371e92041423d91a88fef0a242fd92b88e373cac0798f2f08a603f415282f704da17d438d916b02ca064ca8b841308163cec7a08f3d073a118c1f9927510011c6e7a380470092592c02480470a363cc479580f31e5e0a940b6829300ee292a0c5c2a5081e041417b8f47013e0d3438d826d0fee011c798851b2c960a4c5d39353180a1c441af8f430316292a3fbc2a505ee09b41a6810500ca10248b5815702a64064018847b0ba2185238dcf47003a088410a916b1e62146c2f7818b05263d0c38d871118091fbe1488f308f67040490a47b1806e1ec47a485f7256d1ec601b8f690eae1fec7c9478981d605f4c164759860a59c2333c6a51e8d18f60798ed50d4a3cdc07e86350092545c8b546359e760e747a64315854a3b7c79b42c1862a3ce41608f4907ef17dc7a342c18bea0fdc799814705823cdc15296f1276200747ad42c188c618d40798f2f01de070c02f80612f6e0b0479a8819012643b431dcf451e8e167c7b246358bea0fdc79980f31e5e03bc0e1805f01fa3cdcbdb8f3500fe4ec21fbd01b041e095c16087a6862b104c7a081f504fb0a4c7a341f580be03cc79781c302da118c077827d1e660fa41608801062a1df48bd87ed0fba1e547f0836906c607ec0fa8f350b3e087417e837b011202fc17282f31e6e3d2415296f10c1e0b242fa946306fb3cfc1d183f286f706ec3c490b70fbe4b3c1bc837b05e651f218ac0f313ae3cba160c0f31e5e05b40e1927484fb083c13c82ef04a61e9c8d5948484230a941cc40f39e8e03c413e8f3d058203cc1518f310fee3d0418a80f101e60a8c79886351e76010413e8f3d073a0fdc1608f470fee3d04152805f0c7a3ce404f80610a220df479581d70312058c9538109023a3cb4044921b1e8a1414aba87050ffa42cc3a482111e690fde31a80f101e6098413e8f3d05823d1c1518f310fee3d041528f37013e018479d839d07ee3cac0eb90b087ef03c407982a31e623cec13e8f3d1e8e018416087f71e82027c31e8f3906fa0c562098f4281e73d1c1608f5f1e861c44079852f178903ce7a382c11ebe3d0c388827d1e7a03cc7a0840f1e7603c431e8f39013e018418a8f310a360df47958083069a007438d8c052c965bc460685f71e910df60e7909d129e1dfc79b880505ee55d495a8f44862b09f479e8f4705823d7c7a180f31e82103c79d839d01e218f479c8047042a020c1248f2b0bb6073c84e877d0efe2184402853926d617d4b788f48858303c47a3829305323cc479b8047275509f613e82c101e218f47a3809f00c20a4c14c8f311e6e011c9d491410c260d4c1fb96f2858309d47a3818927220a4c798427d81e23d1c04f80fb04fa075c31a8f3b05823cdc15282f723523d7c444847d1e86115c223901c858303ec7a3809f01e209f431d8f490c6a18f479c83090d4e0c54160837c862b3d1c7a486a705ca0c2479d845f090611dc23e8f451e821aec79f8457088e074c04689d50c6d0b0607882a31e6218f479c82e503ae3d1c04f80fb00c2036ca8682611e6a4a9c16782111e5a0c543d882c08c770c14c10437d84fa03c47a38f5f2f5e020c7a1834d003a1024388871b2aee3d0435d8f490d4a305a13ecf471e5609f47a28fad1e861fbc0788fad1e8618f479c87d70eea073c84e427d81e218f479c8f2b039e09f47a482f30e5618ec33387d70fce0df231dcf2b04fa1ecc2fa80f10c7a3ce47a4872b0ac6073c7af8f430c7620b441c8758905b03c49d88f3504fa3d24239863d1e721cac7a3883b105a11dc23e8f411e7e1a944c6482d90761fb407893b11e6a022c13e8f4908e618f479c872b05e6073c02d8f47013e03ec8d48f370d4e47a433882bd2d12447213ec0f1090a09f43be87dd0cce3dc4abb466781e218f479c8f47054a3cdc3338f430fdf05d48c447b381e218f479c8f2b039e3d1c7a482f30e5611cc3d982a51e6e1a9c1be87ef0ce51ece7a4847301e218f479c872b05e6158c79581cf1e8e3d7c7a1863b0f6611dc7a086a51d251ece23980f10c7a3ce439582f31e8e027c07d91a91e6e1a9c3398873106e1d66824911c8c773d7c078863d01aa035c7b88a1504d509f60788f47013e03ec0308305090a036c0ea882c81e318ec7a180f1031b102c79e40f18c763d0c7d68f4508223cec0c6827d04ea3ccc7a3809f01f601842fd839d08de0fcc401918f22aa205c8ba8f3506021d6479581d7242a1c642408f411e7e3d8479b80f10d5626f23accf3304fa09d47a385fb0c763d0c2088f3b073a3eb47a2846f07e6200c8aa880121fa095c00794fc8c77063413e82751e663d1c04f80fb00c218d479d863b1e8211ec3ac8f3d073a1ecc79a941906023ce495a8f4508de41ca3d9cf331e8e1d6479e85fb0c6a3cec13e8275212a45d23acd11d0c77063413e82751e663d1c04f80fb00c203cc79e848521163cd417482130c76) (ReplayFast.packedGroup 6 0x7ac0a58e8f054a05b479581e30731052e0be810f81a206fc29c877502e63cdc15282a11e8e3a3c13e907300b226347a2875d234e1e5c4398f2f01ce07ec08787890b3216747958f411e86077479680891d921ad47a4814b08e64642764c0d7018a12c4203840d08823cf479d851b28f105ce0b987c381da03a4160cf2f01e63a3a13ec5390eea21720b9c5390eea06fc0b987c50f8e469c3cb898d1d1e03cc79781fb01e63cbc42e8f3904fa3d142ce859f1e86104c7a0427d83ca0784795810b253505ce184817301a209f43e182c11e7a0acc10a937b142b3d1c4ea8f4885831f0c747898d234e016429c877502e606fc06a885d1e720b9416086991e8e17d48398f4508de4644006900a85833a3c1608f308f8714e43ba817301a209f406a80f305463cbc7a38f3113aa3d243e18f35043a42f479e805f10ba3ce4164864f1e7e0234234901490bb06fc0f181df21623caa29cc17301a209f43ab87c110ba263474780f3054a0a8c7978f371e6214e48598f350f870b8416787c28a7309f40688f47054a3cdc0798f2f01da27547a482a301aa17d412f86110c1e3cf429c88a52f6a3ce479a81df03ce0b24a318f2d1e8a18fcb708f3e8a731aac7a08413081e3d0c28d853893ab0b9c4ea498d9e8e034413e898d1e6e0a849468f30931b03a4335417381a205cc747898d05423cdc7a380e9142a1d5c3354a1581a22634150877510e65e3a4c6c1731d1e09f4798803700e21d5c3ba863d02e63d1c3ba88731e5e043c7d6487383ae0754795916f1e5918f60ec81e303be3cbc50a8f2a858303a41728ec9059e3b6a0b9c0d101e60a94bc7414f9e6245bc3be87dd23123d0c205841308223cf47a08f3b0a360e741608f2681a3053c0688e8f02c2422a068c14f03ae3cbc0be80d1029e075c79780e700b207947a281e31e7209f40df80c501aa01ac3af91a70f9205cc13597ad042a3cd479892211fc23cdc239846506563d2435a8f4082e705840a740d1829e035406880cb006e00e47988f3b042a09b41358707068a05741d6414f82e6053c79e901d0c79053e7a3908b01e63cbc7ad8f491e5609f40df80d71ee21c6c79b80ed05ce1a9c0b6814f06321f243be463d9e8e422c0798f2f1eb63d2479581bf08e218f438d8f3701da0b9c439463d9eb63d2413e80c5003a08548b59095082618f47a041739e5609f40df8e8f1de64274073898d1e8605cc7b0d0fd0eba477a7adcf2b04fa3d847ad901d219f05c4747501d9e5603cc0b68f2e9e4f1aac2318f269ec3031400e8f61203a45aa7b0cf2b1d1e433c7478f2b03d605ac4c68f4303223d82867c1712139432623291dca13b3cbc0ec8f3903b63d140ea8f2d04fa42747ad8f4922de1df43f6915ca13b3cbc0ec8f3903aa3cb413e821d1e6a0dac0ff8a40931b3a3c13e80e702d642747a48f5b042a3cc401b806b0eae1dd44c681bf03be42c60858148a13b3a3c0b580e7037e3a4c84e8001000600dc8b08f3105ce0bb479b93931e6942760b5827d01ce06fc84e806b00124eb284ecef300b209f40df80e723e6452479682f303be3ce284ac0f30325422e06280d504d600748b58159203b03cc298819284fb03547af901d2ede09f280ec2751ebe407479580c502ae45ac023827ca03b422c80e8f5ea11709d406a826b042a09f280ed01d04ce051c7a3871b21070a6479b501d81aa3d6413ec27d1e613d7e7af8f469f6f0cac79b4f5f853a3a3a7adc0d504da3d1cabb8f3d0bea06fc0628f5f1f6e407474790731e8a11bc8418f5b1e55420e23781d71e5e039c95691df1e761d7420687970f123d02839c1e503ce076c795810f1e5d40767a3916b0822011cb25851b14953ede06a826b02ae3cac13685f5037e053c3bf90fd100a1d747db8e8f00e2001c1f74fb781aa09ac0ab871b2f213d7e06a826d2aee3cf413585f5037e3d7c0ab8f2b029e1dfc87e88050eba0fbca6683f1000e3cec23180711e82103c7474f5faaee3cf406a826d1e8e17d40628f931ebe3d140f281db1e563cbc08789d722d61dfc0248805299a3cea7afd5771e7a0354135846f1ebe3eb60b08f2a9f27078c0f385069ec33a3c0df82151e6200dc3f78f611e7207640f181df1e5e3cac08580e7275a01aa7b0ce8f042a1fbc10e8f351ec23cbc0ea97031e593d861b98e8f042a1fbc798803701ce01ac3ae87971ec23d147a381e5021e3caa7b0c1bf0b3a07ea7afc1bf01aa09b4abb85f51e7a3d6e0a78f4d8efe20141f84f0383ae06047974eff906e200277dcf43270a05fc0eb8f2e9de705f479781d71dbf05c47954e9388e2119c8508f3c93b71d5c3ba929a931b043c7a3488388e60a947a38f3705ce1a9c07692451105052e0a58f4690e7512c8be808b001a3cd41f985f52761043e747829d1d1e039c0df810f1e6200dc4ed410f821e3d2474780e71e72263479e887323be3d143ab81e10eea28568d68f2c821f3a3c073810f1e5a07840a5829d1e723d1439580e7037e5fb48c1498d83d618449d4839890e7039c0df80c501aa11bc03691eb05e60b947a08f491e6e1ad4150832a821f052c0878f3d08e221ca087c10f029621cc233898d1e8127563538318931b06fc74793af129f100479d4873821e02240df91608297035c06280d11d1e02c417682f305ce3cd479c8f372832078c0ef8f2f1e56042c0b593931e62))) (q (ReplayFast.packedGroup 6 0x217a42ec05b00ba3e6c795483d88ce11c42368f411e7a3cfc04a8888902b3cbc06e8f3702d6070c007829702161fe67b08148821704240d2810a89d709d40078f47013e13ac19191a88ed30bac79a44eb890a1ec479e437b8eba1f6c3cb87570fce073c0b5915f0f120da41bd836287db073c0b583ed09d618f607791d087db073c02d80ef0002001c001803702923cc43bf917b275220142fa83ed1e7a18447a4857388ce0bcc8c84571850225fa29ccf3d07ee3cf41ce846307e6463c40b8667114d148679d8f3d073a118c02f809501de003c23f85211e9214e4797976b00c203f480c91a90ffe0be47998f351e7217fc0e28edd1fc114e679e846301de003c07981011d1e46a479985ff05e21ad2290c47f0916003c17d9019083113f64028f3b09fa3cf4231926489fb16842148f4508ca125e7b28f468853168428880ef09163d1c20f86ab1eca125c23384411e925634286842924f61544798804709fa490a28ec0ef09163cfc2238461092110a67a3828f013e019c2148f39206243b2214c6ab0b4203bc45287c70f2e522c77643c7890a003c17d90232031095e0778f331e7a083ca2d87ab103a03cc797866713a5094617d91b283c7039c0bf91d0831b1eac8b688050eae0fcc003807082970a9430c410f9e8e1ec479840f1839e476a068c00f05be0b9c80c8f36816b45543b5400f821e3d0407780d11e66003c2328f45016a3a3c439814a816b095c79e9087021e3d0400784651e8a079479581db1e5e078408580ef0b4205bcbdc400f821e3d0407780d11e6606fc736825101e23cbc05a800f1e72078c0ef81e71e56042c7a2859f02da06347a1916102920bc43bf882f107a148428e90491f561bc4b5b418d878e3a3c12b818c801f043c7a080ef04a20f1c74780b501e23cbc12b8f3d01a23ccc02e81bf05de02fc3cb800f1e5607947a2859f03f6102c7818f42801f0344799805d021e3d0407780b5037e0bbc8c891ab04ae3cf412d800f081645840eec16f1e8502d60878f4101de03447998089016a3cb40ee81df1e56420479c43c781e23cbc0878f4101de0f1c044800100123cb40ee81df1e563ce40b594d325350f1e0878f4101de09440688f33037e3d1c14489b50ed10b068f391de81e3043c7a080ef01a23ccc0df80f103ae07647478f2b2a863ce2077c0eb01de0b02128c5f504ae3cf40878f4101a23ccc06b80d504a23a3c0798f2f080a102c7a38f3b1e8617e42d08f490ae6095c79e810f1e820344799805d037e0f1c21480bf108e20dc4098491088214342a1858d0ae23d12214c2571e7a0ebc0688f3305de0ba479c8f3503be079ca5a43c7821e3d040688f3300ba06fc06a8f3f088e0e7c2488817102a204c3fc8809108e0f1c21482e91e6218fc9668f3484a314e40688f3305de094442e45398bea034479985391df63d1c144898d000218f229cc2571e7a034479981bf01ae03542018f471e760a2429c80391e9247742b9c08b011a022479a8f3f1e5a193c0ef97d90d41095e0878f4101a23ccc23182571e56078c0eb8f391e5e0bbc07785731d1e406c3a3887385123d1a35ac2850e8d15ce0878f4108c6095c79581dd1e5a02240df80d11e6601740eb8f2f01de078c79c82ef017e20dc8c8918f03ca3d1406b80d520aa1a8c13e8f4320920fc49d087290bea1a7c7a4427d88223d1c91f8f3a84af043c7a0827d1e5e03bc23186b51e72077c796825702da458a12bc873021e3d0413e8f2f0d6a3ce40f38f450b3e118c07791eb1d1e095c7a180d11e6606fc06b82f105d23d2479a841107e23cec400918f106e205c2b98491092a1ca422386a3140121ce068901b1e651ad60878f4104fa3cbc23180ef01a23ccc177901b210109f60878f4108c6034413e8f3284af043c7a0846301a23ccc12b8f2f04fb03c40ea81d91d1e3cb479c80eb1139095e0878f41037e03bc2d0816f2376095a087c0d11e663d1c143810e84af05bc4eb410f90e63d1c0878e8f01a23ccc12b8f2b03c63ce435a918c84af26cc0878e8f01e621cc13e8f371e8e0344799814703264424798820f0d6a095a4d9c10f08263a3a439c7ab100a3d1c0878e8f01a23ccc204840f1e7a498479d427d9e8e043c74780f31e5e034479981bf05060b8c0768409081e3cf479d85fb073a4b148e6827c8d6b17ec780410f9e8e03447998289021e039c79781d703aa07647958f2d1e723bcc43991bf21fa00144d9410f821e03447998289037e1ad479e85fb258a26d6177885d9e7226d47b0885c8d6b3bcc35a49b583b2078c797816b1e551ad635a8f3f011a043c4c6c0d11e660a240a58f4523be1d5c8d387752146217479c46b581a23ccc144810f037e101c2008f3b007214e47a4863d05d20b8c79a8f370c9e0ff4954463d9df60344799805d037e45240448f2d03ba281229cc28905e226d2087c0d11e660a2429c8f490166052c7a2846f1e7a043c3ab91df080e3bea0a5c0d11e6606fc0f281e703b63cac0a58f388a7302cc05e80d11e6606fc2398e931e8a0794502427d817a034479985fb04b105ce7f68f3e821f1dd43d780b301a23ccc0df863d1e72043c7a281e503b63cac0a5d4d51e5d043e05980bd01a23ccc0df80d70ac611ac79f83af080e28140ee8f2d273e52d431f8f35042627a2068c10f01a23cbc07981d71dbe3a3a068c10f01a2) (q (ReplayFast.packedGroup 6 0x1dcc40682f300560b2479f8f4908be02240a7805d0ee620348c891a7231e18fc21585451e8a120c9d18f3c8857117c21583a3073e3cf479d840508063a3c7a3898d0512477a179c45f0056121424384811e7a3d1479f854507460bca1bfc14b1e66017408c8f2d0112053c084802b03961fb43fc87c722e20dfc22f8485090e12043b98f3d1e8a3cfc406854528920e8c1b587fd08550dfe3e391710fda1fe408c8f2d0396052c7998089023a046c0a7802500560dfc2fa86071e7a3d1c4f98e6d1e6a0b24405863f0c9e3d1479f846f0a8a3c72736c1cb029e0424016821306d63c6c8ba81a308d21e8c2a18f3f232610fc31f82c493e7003c14182891e6e4064747480b85921934405437f805a1fb476487f902323cb40a58f33023604740128021001e036c4f987c70fd600ac73682c90d423cd4394837e9cdb017431f85010dca19347364ec98fda1fe408c8f2d0112053c0e5814b1e660174016811b023a0094010800f01b627cc3b9880d0f8e45c4084802b1e8a3b2479f854528920dac79a82c90c9a18fc372842b0746140c79e4ec99e5a3b242adc55b087d3b2602e863f0c9e39b68d78f3493e739b47a2846f08d63cf479f89b3936627ca736c4ff1e7a118c7a08e6d08d23cfa736ce6d09525104405c5010dc91f1e3f687f902323cb40e5814b1e660174044814f00420094007875d017e117c06d880b1e8a1f1c23184ff1e791f1e08d811d0fda1d7408c8f2d039602240a7814b1e6601743fc80bf004a0084007845f01b6202c7a287c70f4e00ac7a0920701fe3cdc747828106321a8c8298f3d08d23cfc73685f522ea3fb479a4e6d8d361a7c32587350dc9202e232846f1e823cf408290531e6d1fe60108025001e037407780db08f63d023f6c1191e5a052c7998021004a003c7a487ed01ba03bc06d8f4108ee11e423a8f3d1e8a3cfc2a287f88ffb18fc1648f348ff34e9477f876c8fdb3d2408c8f2d0396052c799805d0112053c3098771017e46448aa8837231e1fb479e825b8bfe096a3f6c1191e5a072c0108025001e13fc27a8f451e861cac3b690490a8615147a08f3f23e21432333c5f91e8d096e92b825a8c27046c08c847308e23d148858f3c89d71dc4175c7ed2455052e0af811d023600ac139814b1e7a08f630586130dc9052e08e811b005609cc4e08f490bea09ac08c8f2d029e0fa411e814b1d1e13ac17581cd1e8a11fc23c8f3f1e8239b475d44eb88e200ac0778f4108ea11e479f8f451e8e0e8c2a283f310161ff479a880905e740ac21542eb9382052c7478f4908e209d42fa80890e99052e7a4847100be0fa413a808901e6052c7978f371e8e0704076877105d31f244ea423d823a046c015827313823d241358021004a003c06d823d1d1e0c5407f8f40847b0094010800f01b6037408e811b005609cc4e08f4908e209ac13a85f502323cb4044814f0e9a0094010800f01b607340e08f451e5e4dfc9cb8eba829f00ac16f82e905e63d240a78273047a3cac08d811d138108f601282df0042003c11e82f31e9200ac174814f04e61a2c06d826b01720424175807f1d1e05c40a442eb85be00ac174814f04e617d41758f3d017a3d320a7c2f31e920ba419b814f0c1254e20a7c33705e63d2411e82e9017202c416f8109005609b413a84eb1e6e0b841728f351e7219341a383490dca3cac0908f2d0cce3a3c07982a31e5e3d1c0b6814e8ccf05c43fc44eb801e4ea41528f311d1e3d1c27588191e810bce1758f3d047a0ba405e80b105be00ac32e82f305ce3ce479b86671e7e0e8c73683471e564ac413682a51d1e3d1c0b885f7201539b679e827304d645042fa827502963cc47c08e8e8ccf0b9c79b82ed1e6a0bcc79c865d05d63cf411e82e905be0094015800f0cce09cc135914104ea052c7988e8f1e8e24fca318819236a5cf47a083230f624a12333c23d05da3cd432882e71e6e0bcc79c865d05d60ba405882df00560cdc1a383490dca3cac0908f2d0c2a09b49d48275054a3cc4747803702e247ca175c23d05d20bac79f8a011e920bcc3338f38940300ac9bd864b2ddd199e01282df0042003c1758f3f08fa036c174802b05ce3cdc333832304d5199e01282df001e0b9c79b88891e820bac79f847d00424e6c11e82ed1e6a194406882e9017a02e40588109066e0d1c1a486e51e5604f426581490a1a1dfc33384412da50bae174802b14020cdc1758f39068e39b47a482ed0fea3cd2736cf2b098e3e4409142eb866e08f417982eb1e923cd432695389403108411e82e905be00ac139937b256108f6174823d1e920bb43b4c7451e690d363b48150847b042411e8485090e120479e8f451e7e0d3479594fd0ed343fca4a434d80560ba416f8a0104e604741a683471e725da43b44a01847a1a4c2fa84811e7e121c7a284851e7a0ba416f810900560b2479a82eb1e7247d44f4c8971e5508f617480bd01620b7c016801b00420094015800f01b60b2479a82e105d63cdc79c901902023a3c79789d70bea1824308823d1e8e3cf479891412e020d1c41c817d053a0484795800723e63cb24ebc69b064e09b24e0c6092e650ba679982ef1e720ba40fe8f34936b0bc47a4800f08f63f5a4d9c4810c964e7a4c6c1831e8525fe1dc841e90bf119c2458f3f088e1474320839f13811fc62fc82f1051209543d5881d0fe2) (ReplayFast.packedGroup 6 0xb2c22f84631e12068c06d42cb9e6e1f0c05f82ca89d704643e184fd1e6602fc795889d039a3cf405f8f2b00420094007845f08c6036c7a080ff03474dfc74788871e5d04663e1825b1e9202fc0cd973d1e5607240e68f3d021200b400780d9060e0c0479c8f3506d6046427581a308de11a423185431e8a3cfc7a0843f0d2246c426385aa84b71ad479b87c304b51ad635a81cd1e7a13f479985ff017e3cac17a879d1e691ad60e68f3d09fa3ccc2ff851d04b7073479e8471017e3cac0e4814f0112016c3b988050ee2455427e825b1e6514760e68f3d017e3cac0848021004a003c06e80ef01b63d0423c84751e8a225c79f44fd839a3cf405f8f2b02120084012800f09fa037407787c31e823cdc17b91a904a2481c23a8f491e8a3cfc7a385f7112d13f604480bf1e5607240a784fd0212469227ec1cd1e7a02fc7958021004a003c22f847108de118c7a48f451e820c1438c920701b603fc40a8e8e89d702fc79580890392053c02d84ea85973cac0e4808900b6053c084917883bb11dc7a041cd817e3cac0a78109039a117c241847d08ee3d1479f8f4103a2023407791a4839b02fc0ee90fd0eba13f4747851d1e660b2c79b82eb270a100c0e68f3a85d71f0c3358f4685970094015800f05960bdc8d48889107a0bac7a0451d89fa3a3c0ee90fd0eba1df48aa814f0c261ad479b80b3059513f60ee877f103a03cc204840508163cbc7a08f3b1e86168428e84fd1e6e0b2c1e38f728d6b053c4398005800a01ba309c2810ae20016002825283bb02fc79581dd03a2070c7a28f2f01e6184c747414b82963d22309c0bf1e56042427793850299077605f8f2b021205240ee90ce85e70a244e4917283bb03cc20581dd1e5d0b2e05f8f2b00b6053c08482f305f60bdc17c82f51e923ccc79c8f35039e022c165919101de3d042038f470bf21dac8aa84090efa3a3c9c2929a88571dec3b542f3817e3cac0a781090042009400780db203203740808e8f1e5e05ac0e1814922c243f4000896c85d711847a48f3f0c2228044eb42cba2f605420e6d2b31e8d04661758786817f053c084802d0232046c08e8f2d011202fc0e682cb1e920bec1838301060a3cdc79c8f351e661f0c1b5805d05e63cf427f8f4513663cfca24846b22d10bce05f82cb1e920bec79b83051e6609fc1808f3523f602fc1658f49060a3ccc02e81191e5a0c1c79c83011e6a0dac10982fb1e6e1f0c0e680d90112053c084802d0f4646ac8c9878323220b140d184690c7e0bca165c0bf05963cdc17a82f71e6a3ccc21587a30c2617d43b5461388561e8c05f82cb1e6e0bdc79982f51e6a184c44c8f3c8c2702fc1658f3705ee3ccc08c8f2d05f23ce417a8f3506d6046c32e910b258e3d147a3872b0bf236ca215c1191e5a02fc1658f3705f23ce417a8f3506d60bdc7998213039a03640a78109005a464c3c182c5034618fc32082f38a8610fc79f42cb85963a3c14b805902323cb43e181cd0112053c30987710f921f0c4ea8f46859702fc1658f33060603ccb1942cb9e32073405f81191e5a02240a782cb1e8a11cc33387c31e363cd417f94b31e710b2e30987c3039a0b2c1798f3886ff1a9c7a342f3839a0464796808909fe3cf42ff94b285971f0c1658f46839b02fc06c80c702323cb40a78021004a02bc05d81cd0382072c7a28f2f1e7243b4079939b06063d247478f371e660a04179906f1e790bce007814b90c63d1a05fc021004a003c0a58f3305e6036c06e842b1e9202fc79f87371e5e040c3d98f3706fe3bdc7a3437f804a008400782f301b61cdc797937f08563d243d98f3708ce1ad406e837f1e72052c79981191e5a02243f68efc8e6f10ac7a486130e6d1fb62158f490296199c799473782323cb40e0814b1e6610ac7a4866702963ccc08c8f2d0112053c0128021001e0bcc06d80dd0d6a45ca05fc42b1e921ad40128021001e0bcc06d80dd02963ccc08c8f2d029e11b405f8f3d0bfe1cdc79781c125891cde06e857581e641bc74740bf8aea1ca42158f4908da0094010800f05e6036c06e814b1e66017408c8f2d0112046c0a7910b1e8a073405f4575801e0dfc2ba8f388857003c1bf8f39085615d60af838e88570094010800f05e6036c06e837f1e72052c799805d02323cb4044811d0236053c01687290e6e1ce43728f45039a10ac79f846b017f151405f88370ae91ad601282f302963ccc2adc9f31e8d10ae325855a85e7052c7998e9f02963ccc35a82f31e6a117c02e81191e5a02240a787ed1e7a120c23e84851e8a3cfc7a481cd0a8a4b0c32087730eae203421547ed82963ccc35a82f31e6a117c02e81191e5a02240a787ed1e92121c2408f451e7e07348c8918f29291fb6109845f02323cb40a7945b0bfe1eac78d8805039a1fb47a283a308fe3cfa35ac37f1e72052c08c811d01de1fe47a0847908ea158435a8e8f01d2039c79b87c7872a3cba35acf2d01de3d0423a8f3f08f23d142a284771e9218640798f2f1e6603bc7a084771e7a17fc5b081f10936384a179c45f02963ccc08c8f2d029e0bcc0e681c11e8a3cbc243848301e63d2479e8e8f0bfe1ad2179c45f02963ccc02e81191e5a02240a787710ee620ec40682f31e921f1c23e84751e7a3d043fe863f25423d1a3fec02b05911fb622f83f28f8f04647968089029e117c0a58f3300ba)))) (q (q (ReplayFast.packedGroup 6 0x1cac2fb83a326d6200c41d86750c7e190479a821d0591047e17b826b068e3cac0b8811f1e7a09b42fa800f073a04847a4883d255a039c3e341218bea01940078f470242027c0368f40824303bc2318838823f0bdc13583471e560d0413687070bea0194005800f2aee0ec411e8f491e8e1c6c41e809f1d0e3a3c444803102e20a747a0803301de18f48f9875f0ec23cb4430881d252a124c7a1844108063cec223847d0aae10da08cd2e51e59043e89b8f2c817f3d1c04f8067001e02fc7a4806d056102fe05f8f3f00ce3ccc4da84011e763d1c04f840708ee003c08788890561043e7a38f330bf211b41cf82751d1e00e400780c710c63ce40878f3505ea0ac2087c00f042645d432087a322da464c4048757058a53ec038836b0a864e140d68f2c817f3ccc13a8e8f08023cec05f8f490212043c18e8f36821f3d1c13a8e8f0f864acc174875e8213100479d80391e8e027c23b80670916003c06d888923e203749bf8f372b1a01bc79786a70c7e1d5c3af88070f921d6c4528f38817f019c13a8f47013e100479d8e8f001e01b479b92b30eae45b408491f12b1a193c05f41099d1e3d1c2008f3b001e027c033806d1e6e4acc3ab916d04ea0c0405fd1fb1e6902d602d8f4508de3cf42038f2f1d1e05ac0a38f4303221674524406d820a094202dce8f016602ec05e806d2046003c02d82fb240d01b6032904680b73cbc7478f3700b6117c007881501b5016e18288871e65002e01681cd1e7a0464796811f0242002c22f847108de11a42318f491e8a3cfc7a08555087e10dc32586e50e6a127ca58400b82323cb405f8f2b029e04240108025001e002c7a280b5021e3d240b9848701b6016c7a0937f242e03fc7978f371d1e05aca50405b816a002c7a2810f1e9205cc0d180bf1e56053c084805b1e5e070c27e405b821e3d240058f4500da3ccc0a78021004a03ccbaa8e8f1e6e016c401880522aa1d84309405b839a3cf40878f4900163d140a680f31d1e02fc795814f00b602d40d18173249252541c98f3e829b043c7a4806d1e66002c7a28021004a053479780f32eaa3a3c1408f36829b02d40878f4902e6002c7a281a300da3ccc0e68f3d017e3cac02d814f0212070c8f5916123223a3c0b7918f04f9043e0058f45016a068c08c8f2d039a3cf405f8f2b029e042400d8021004a003c0878f37242e3d040a6827502a23cbc0e191eb1d1e406407e847f22d63cfc0b2808d22c1054605a800b1e8a043c79b80bf1e5601b479981a3029e073479e85ff21023d9a0a6c0b500163d140e68f3d00da3ccc2ff81a3017e3cac0a792c5038615d4797410f839a3cf40368f330bfe002c7a280b5034602fc795814f0042009478c92c503863cbc07992b51d1e3c3c7a040b580da3ccc0e68f3d017e3cac0a7810f016a05347a485ff21023ce417c82ff1e6e3cd478c907b22ea3d043d58805274a365c79f90d71e7502d60368f33039a3cf405f8f2b021202bc3e18f3705f60bd40a88f491e6a1df42ff80b4829b02fc795814f02120c1c1808f391e6a073c900410f80163d1408c8f2d017e3cac0a781090aaa3cfc046810f029a3d241838f39039e46920a6c10f02323cb40058f450aaa3cfc2a1806d1e66073479e80bf1e56053c2ff908123ee3ce432082ff1e69043e0058f45017e3cac08480af0f863cdc17d82f502a23d2479a877710120532036c06d05fa3cd4045814f05ee3cdc3e180bf1e560c0c79c81cf0212043c27e8f2e829b046479681cd1e7a150c2aa889f1e7d043e0798e8f00da0bdc79b87c3017e3cac1818f39039e0bf479a808b018e002c7a2814f021245840b2921f270901b60058f4502323cb409080bf1e56053c08481a300da3d240b991a5039e3e4479c406d80da002c7a281a3039a3cf405f8f2b0212096c74791eb1e5e043c2fa83f1100243f40b8814c862b05c48ef410f84b63a3c0e68f3d00420094015826d04ea3aec9d4810f272d096e0e68f3d017e00ac18a826b1e8e1c6c76a8f3680db002c7a281a3017e3cac0108025001e3d0495a84791e5e036c0e180ff1d1e05ac0e68f3d029e01b20d1c021004a003c06e80ef01b611e47a0400b80163ccc0d18303017e3cac0e881cd1e7a04647968121023e053c084802b29fa1dfc402825b234a022c046800d1e6a3cfc1f985f50e8a09cc32883490dc9096e0e68f3d0ff2096a0d1c00b1e66073479e8021004a003c0d180dd01de1f0c7a08f3704a20bdc12dcf4907ee14720d1cf39039a3cf408480bf1e5653f43bf880522f6002c79981d102323cb408f805b029e00ac8d28fe1001a3cd41f982fd0bea4c84139400b83463cdc0e68f3d04b63d242ff842b017e3cac0e8814f0212147400591a4885702fc795810905ea3cd421594fc84b7068c79b80bf1e5607440a7810905f61fe48d281738056022c04681731e69068e05f8f2b03a2053c08487c303463a3c0798f2f04b63d2427584fd82da458213ec27d1e8513ae015808b011a3cd479f82cb8c9e3ffa12dc7c3017e3cac0e881cd1e7a053c2ff8f192589068e3e180bf1e56053c0e891da8233046412d8f4909fa3ccc05f8f2b0392053c012800f05f61fe40d1901923b63a3a0d1c25b1e9202fc79581c90112073479e805b029e117c24087731e7e20149c141199e6e046427e8f33039a3cf405f8f2b0042009400784eb1e72) (q (ReplayFast.packedGroup 6 0x2ce0b680ef1e82102405b8f37001e3d1c04f80b3063a4062059cf3d04ea02dc79b82a71e620a94799800f1e8e027c030816d01de3d040368f490bf251743d58805016611d41be416d816e3cdc1538f31054a3ccc10780fd04ea3d1c04f8061001e05b480c845f03ea0bc41778f491e720f1c2ba90851e7a3cfc1d1946507e507d67a3809f001e02dc79b816d2032117c1528f3304ea03cc79781f51e920f1c2438f3d1e8a17ec0e392c483eb3d1c04f800f016e3cdc0b6901908be0a94799805d054e3cc413a80f31e5e17e4a2e91ab03ea46440e38f4508f23e8c2418f4104ae3d0a0facf471e6617e432e808d12e63cfc23e861882db02dc79b82a51e6609d47a380f31e5e0b7c17d82f905ea3d2479c8f350bf2071478d846708e23c1205bc0b71e82102405b8f4101fe1f0c13a8f47013e03cc79780610016003c79e816d03ea3d2423d80db060a0c041838f331e6a3ce40458213038a517c234846f1e7e3d14a5187a51e5907d679e80b71e8209d47a386a703ea103c31a41f5816e3d041518f111e6505b607f8f47013e018400785fb0bee3ccc7a48305236502de13a80f31e5e02dc79984291e56070c0b6825b03ea3cf212dcf470d561f0c0798f2f0ae607ec3cc87c92f6a229412d8f348ae703cc79785a1210d07d605b8f3301e63cbc2148f2b02da070c1518f310f8609d47a3809f00c23b540fa8f491e7215cc2cf8f4500fe43b22b9c46303f61e6c7b2442981e63cbc05b8f331e8e1aac13a800b001e0e4c040816308a60d1c79c82e5114a15cc3e58f3d103a118c7b240b79e8e1aac13a80f31e5e0b8c05b8f2b072605bc79e83190f9620744538ef886331f0c18c416f85c6118c2fd8f65102e463c8d59258816f0b8c3e182751e8e03cc79781c3016e3cf42319092816f18dc13a9087016e03cc79781c305c601747a386ab0f86027c03090551e8a40e4202816f08ce11847a48f3f21da10a479c97c1103505be171805d21b902de0798f2f03860b8c02e87c31e8e02dc2058f4302de40947b2463781e63cbc0e18f470b3e16847a28f430c6e02dc27794971e7918de0798f2f0b423d0c0e182e300ba3d1c35587c304ea102c18c8f3d24121f022d5c7c303f515d624082fb203115ce79780ef091613d427f8f431e8a16dc0c0846511b6235c8b2439381e63cbc2cf85a10725155e231923c8a3b03cc7978463090e18ea002cf3d1e660b8c077845f1e2a3d2424084871e7e3d1400284fda0364b12002c1c71e5e03cc7479495100620148aa876100090fae1848f4909023cfc2438f450746023402f80ef08be085410e8f311e6a0b8427e9191231e0faa27ec27b1f0913ae79b86ab0f86121423e8f491e7e13ac10a821d1e623cd4147937c89d711f479f808d09063d142428f490f86002c139826d04ea09ec2758e8f01e63cbc4418f251e5509ee0e881d304f513ae02c808d05ce117c31b91dd271200cc1d390f887630bac7a2846501de4ea479880370762121423e8f491e7e3d1c14a86a500de27943b08f3b103a12542cd906c85d7120c17583b1a046063a175c4ef1e86120c0328059001e3cdc27f8f2b270a0bac3ab91a70eea0ec49f38f2d0122036c26fc1e31e8d0ec6077830305fa0c1479c8f351e92073c0458572831f003c13e91a881cf05f422980e700b2002c007810b1e6e40140c78f411f9201cc23184651e863cf42778f44831f0414007845f204646a2085c309205d01a679b951502fa114c0f587c300d2002c1a3834906820ec4795818f02163f1445d826511d1042e00787570eea042c0a44493a45a1f121d8c29702fa114c0f587c300d2002c1a3834906823cac0c791830f921f741b483b11d363f14215c7570eea0fde8b7811887631f0cbda86271e8d09f60808f2f02fa3d1c0828f4102023cbc9d48f3101ba0a548ef875d0f2e1f6c13e8f2b23121e241c9cf4306f713c47a2427d81ba04147a093a91e620a548ef87570eea0404797803709be45bc79a837b04b708743fa8f3884a3411479a41e39e6e0a6c0f1875d0fb6060c8c441e381ba06b479893a91e6e060c33541cd88a607ea0d6c03701ba078c0378f2f051a040479b41a385c6469c8d58612831b3cac0e78a0482e717242f841518306477a058cef11d1d02be1a391cb1e71004676f8f2b013e1f0c79b80ef1e82003c034814f11123cf405980af016205447a2920708f2019479989f30bf6004481483f282a33b7c795809f0f863cdc0778f41001e01a40a788891e7a02cc0a8814707e201942fd8f3282a3200440290fd0ec252740018f208243027c3e18f3701de3d040078069029e222479e80e71e5e02cc1ca8f3902a204847994151853a17ec0c6918c829f3a3c3e18f3705f60bdc17a8f491e663cd42fc828922ea1eac402814f27423cf20a7ce8f0f863cdc17b8f3305120bec7a485f905ea3cd48ba87a7106e0be479c814f021f002c00784ff1e8a1cac3b687e90a86043a0a7cf2b0f863cdc17b8f3305120bec7a485f905ea3cd48ba916d0eae1e9c87e82f91e7205c494d800300e105360908f33013e1f0c79b80ef1e82037413a800f00c609447a485f9231a1eac402831d028f003c06e80ef1e82027c3e18f3704a23d2444480db1e7a11d49b583a31e7d048604f87c31e6e03bc7a080b101ba003c03282f723520944903888908ea3d247a28f3d1e7e) (ReplayFast.packedGroup 6 0x27c0028e8f001e0bc402f87ff01b63cd40a782f922ea3ce43d3916d106e1d5c05b8f3d08e21d1a05bc0051d1e477c0378039021e3cec201938480bf0bc404f80051d1e003c06c845f00be1d1c79e88891e821a943f882131e6a4e4c1078f3080bf051c401915504b1003604f80051d1e003c03682fb1e82036c077845f090a120479e8f3f23de200c8aa805f01664aec01b8f312752003479940b3800a3a3c14482951e664ea4798405f801e027c0368f41000a3a3c2408f3f090a3cf48f788050ec2200c8aa84871e8a117c077800d1e66183c02f8fc900dd017e0028e8f0016000c01c80371e763cc48a08215075a0d144f4400d800a1fdc7474005838a17d4006800503ea3cda002c00d038a17d40c58f3d016e3d247a3809f00c2003c0028f4108f6103c06d8f3b060a0c041ce8f331e6a0a0c8e69174800b00340e285f503163cf405b8f491e8e027c030800f08c61aac002830501b6120428e8f3f102e0e8c76e400d9e8e03f479b8299038a3d1c07e8f3701fe3d040c58f3d08c617d40068f2b0726017a006cf4701fa3cdc07f8f4103163cf423181c50bea003402fc16d1ec900360e280b71e92095c799860901fe3d0407e8f3701ba17d40c58f3d01663d1c0798f2f0b32167c7a2800d05c20b9479a8f392f5a531c1a0941e801b070c231805f04b61fec423800d07e5096e355919c84af062c79e8f4701fe3d0423180fd1e6e037406480c7038a17d404f80f31e5e27cc171825b02dd07160c58f3d1e8e027c0798f2f038a3ccc2fd8257018e032406e80fd01fe27cc79b8f4102de0b8c231825b87263db4962425783163cf47a381c51e6617ec05b8f49013e03cc7978061001e095c0028f3700da0bec2ba8f4101b63cfc231848707463d141f990df114d0016799818b016e3d247a3809f00c2003c141825b01b611ec0028f4084b73d1c141818b1e7a17ec05b8f4901e63cbc18083071e6a3ce48ba91031149095e0c58f3d1e8e071479985fb016e3d2404f80f300c2003c0fa8f370d563d0423d80db060e0e620fac18b1e7a02dc7a480b31e8e027c0798f2f00c2003c03682fb0aea3d0406d8f3f01de118c24383a31e8a0fcc0e3859f1002463c3cb881703f612440b29389009245aa0e2c0b71e9202cc7a3809f01e63cbc030800f060a448c9d896f11eb2114c79a801d1e62071406d916b08f605947a081f50d461aac7db41f581e63cbc05b8f4908f63d042438f450b3e03bc22f8f8709290716045818b1e7a017c7a380dd01fa03fc79b8f4105c20b3c14784632d4d062e05b8f49078e3cdc0c580ff1e8203cc8188f2e81a300c41d383af01a23cea0c5c0b71e9212147a3809f00c2003c06d80f31e5e02dc7a483071e720c0479a83c71e6e3d1c1828f33050610247a086ab0c72229205bc0b31e8e027c030800b016e17d42fc85f71e663cf49d88f3508123d0407784670d4a062c7988047042a00c41cd83a7075e3cec4e88f3e83173d1c05b85f71e7a17e479985f50166062c0638f6f04d9062e7a380b3016e17d42fb8f3d08123d04352846701de17e479993b11e6a0bb404f80f31e5e003c202840b1e763d0c2d0849510be206c23e87c923523cdc14782cf062d02de0e28f41016e3cf42388f470166103c79d839d07e6200c8aa818b1e6603fc030800f1e223cdc0fa8f35050e45d20fac7ff05ea07d20c5c18b12e602dc79e84711e8e02cc0e28f41081e3cec1ce83f3100a03fc02f809f01e63cbc00793b11e6a0bb412d84530ee61f0c12b8f3684b702cc9d88f351e8e537ca6e8f371e620a3c1678b94831702dc7a3865d013e018400586190316011c10a80310ba252aa0c5c65d016e186479e84711e8e02cc0e28f41081e3cec1ce83f3231e03fc02f80f31e5e01840078f312c96096c0c597ad2a1a3cdc24e87c30d4e0a3c497845305ce464212dcf47016607147a0840f0a3603fc04f800f1726095e8d482f703eb127419541c5838a3d0c05b8f3d1e8e3b5479b86a501de03cc79784111e76155c29c918f1e8a205c29080d0838b02dc79e8f470d4a03bc23880f31e5e274c0b6ced1102d03464de8f3e816f02dc1fd80b71e8e11dc7a086a501e63cbc2418f450b3e034471a840b0b6d034632e80b708ee1ada05bcf47016e420c05b8f47013e003c07e91a91d3e3cca05bcf47013e003c05b8f3301a23cdc07e91a881a302cc05b8f331ee203cc79780d11e8a05b479c81c508123d042338f470d4e0c2432e80b31e821aec497892d229505b67a386a706121974059809f01e63cbc181920504d63d0435d845310ba119c0fa40d19e8e1a9c184809f01a2197405980f31e5e01840078473038e05b479c830301b609ac07f885d1e821aec0fac92f229505b6239872b114a19cc40387c0816f3d1c04f80d101e63cbc05b8f45038e07d479c82571e6e1f0c353816d1149095e05b8f4501e63cbc0e384731e8e027c0688061001e03f43ff8f351e3603bc88e41f588e63d1c04f80f31e5e003c7858f3705f2406205bcf47013e03440798f2f001e02dc05d81c503823ce47968e870cdd02de7a3809f01a202dc79b87c30d4e0c640b6c05d1e8e027c030800b0f8a1f048d592c304aa517479f820d1e620ebc0238030816f3d1c04f8061001e03f43ff90191e6a0be479c91750f462024005800f0f4a3cb489b85430aaa3cfc2368f1f1145))) (q (ReplayFast.packedGroup 6 0x3f147ce817d1e8a3cbc237827b26fe49240008f68816301bc79e80051d1e3cdc007800b0022058c14b83471e720b9400180dd00b21fec7a380b103c63d0c2788f4508de09eca6d40b1801e002c0b18709000a3a3c2fa826501660dec82b406f800a3a3c007800b0022058c1a2800309ea13ec7a1823d09bd004679b800301ba031c06180c1000a3a3c005815b01623cf427a84fb0a0613fc7a1912f289a3d14139937b04ea0ffc7a480311e8e11cc01986a7002201ba058c15b02ca3cdc00180dd018e001474780b10eae148c798821504d6034613a91de81631fec0ad80b11e8a001400180c7016617d43b240b388de1fec1f840b18006031c002800b09f2140494b912f26fe09cc231905880df4dfc0cc400381de01bc79e800309063d140e880b11e5500360a88f428007034479c80ef016601bc79e8067000a3a3c00680031e660a0400780b11e5607240e88f2d1e8a0244876814a816302c47a080b300de3cf40018f33001a001474784f509fe3d0c7a2859b0346205c24b40d181de01bc0688f3c81df03c479a8093016601bc79e8067001a000c79982e3000a3a3c14087c300b2003c0779191011a3cfc23e80db06023d2407985f5139103ce0018f330cce25ca078c0b3001a000c79982e3000a3a3c3e1805901164644077c0051d1e003400181a31e6502de01c8f68816302cc0378f3d00ce00340018f3305c6001474787c300b2003c23b80b71e8e027c06d83011e6a022c0779191234e02c2077c0b700de3cf40338477001e3d1c04f80db060e3ce4068c1d31dde3d1205bcf49001a000c79980051d1e0a043e181a31e8e1f144ea40b380de3cf4033800d00063ccc17180051d1e0a043e1800f08be02cc05b818d270a3ce49ba8f3501a23d040778f4908023cec01c806b0eae3d1c8b685f922e903460688f45001a000c79982e30f8600147478281016602dc0c68f3900de3cf4033846708c23d2479f809521d903be0688f45001a000c79982e30f8600147478281016602dc0c68f3900de3cf4033902321d9034600680031e660b8c3e180051d1e0a0405980b7031a3ce40378f3d00ce003c232847308d63d047a48f3f060e45fa05bc06f1e7a02dc7a28465214102de03784ef1e7902ce0378f3d00ce0014747800d00063ccc140800f09fe3d14232847308d63d047a48f3f1e8e45fc1808f3523f645b43ab80b1a566253a037c0b1017601ba058c0031e66406c00682e3000a3a3c14087c30e8d01be0588063016611a40378f3e816700340018f3305c6001474782810f8613f2037c06f1e82003c8bf800d00063ccc17180051d1e0a043e1906f1e923d1c18085fb1e6a45d43d5916d100a1d5c1f780070ae102c600680031e660014058406f801a000c79982e3000a3a3c14087c308c6406c3a3400380060c147a4800d00de3d04354846705fa3cd404583031e720b7c06680650f86001474780b31e62085405b80ef1e7a03447a283fd05d503460028e8f00b2002c0e990c9108e00cc40980d081df0c240028e8f1d7603bc8ea8f6881df085403280051d1e002c019803900623cec1e79210816f00147478297001902be1758f4480df000c00680051d1e0a5c1828f4906fe0b7c1828f4905fa3cd41818f3900de03643e180051d1e02bc05b87c11ea102de04587c3000a3a3c02c800f0f5e1fcc4038847202a19c40e981cb1e5e1ca41bb8f451e5a16bc2cb82c52962150c00994fb1e7d02be1828f4905fa3cd40028e8f0f8611c479e8401015e3d1a037c0051d1e1f0c31f86411e7e3c3479d803900de1d7c3e4837f1ea102ce01b828d059e47f2057cf3b25661d7c3e48f50800700340028e8f00063cf414b80ae8007000c7a08065001e11dc81180da815f000c7a080651e8e00343e180051d1e003c04f80db08f63d241748ea88007019400687c3061200147478059001e3d1c04f829b0d56036c22f80af09d63cf476a8f4907d6121c24082731e8a3cfc13d808d00063cac1a392ab1e71000e1a6949500060482057cf47015e0fec79e40af8bea0014747800d1daa3d24240868b1e7e47bc40187c92fa21da2006cf37001a3d1a02fd0691e5d00462cd92811ed100360028e8f001e027c00685f5016600447998065031e4ea4798805f1e7a17dc7a4806d01e5017e0028e8f07620772008c00d013e003c2fc85fb1e923cf417d9672801b0034008899f001a0014747801100ca018c795834f02e227744734011801a019c03280630df2572c0068011000a3a3c0318f2b02e227744644011800a3a3c0328f3300c600447958f3905de03c2006c0051d1e0a740068f49013e0014747800f016e02bc799861905e2017c3ff80db1e6a053c17c91751e721e9c8b688370eae477c0878f2b270a073c74982f2815f02dc0068f49013e0014747800b001e46a422f83fb1e7a21bc0778f4108ea11e440c8f3f1e8a0e8c9b588050ec202bc8a08f31006e051c038801102ca058a057c0051d1e0e8c9b588010fd6023413d874d015e0042077c0051d1e027c00580ef028e3cc48a082150e0e0eb479d85570072048640287611ed102de04f80051d1e003c05b8f33031e0bdc9d48f310242051c79e888907623d02090c0051d1e003c008812102ca5ff40c183470e123d0c79c84ed029a05b6897826c828f0014747803725763cfc23a80f38f623d0205bc00d1e92) (q (ReplayFast.packedGroup 6 0xc00680051d1e0024797816b01ba0b02006c0051ebd00260008003000a3a3c0808f3705c60b947998f39001a004c14680091e610036000800302023cdc1728f3905c23cd41738f4905c63ccc05e80b9000a3a3c0068003000a3a3c0038f2b01ba0c52006d05f0ead00060038f2b000603740028e8f000202ec007800d00d24dfa007c0731e6e00147478281001e3cca006c001000a01cc001810700b63cfc797805f1e7a001c79580c71d1e003479980bf095a042405a8f4880b7001c795800508da11ac02d400d800e3cac0028e8f02d601cc79b800d0002017c79e800301ba02bc798821526f63d1c7a4849300d502be0038f2b000a3a3c0b580731e6e000c06e852304a21d7c3e480731e6e0034000805f1e7a000c06e90bd1429003e0398f3700020014747800f1dad01ce00080bb000e3cac00180dd000a3a3c0828f4100d301cc823400d800202ec0038f2b0006037406480c701820014747800d1e6601a40808f2f02d6156c3d4406980020034799806908ca3d1402f8f3d0176001c795800301ba00147478f3705021ea4277938480d3001c7958003000a3a3c7a0937f020a3cbc4438f36801b000c0028e8f001a3cc40398f4126fe04147978f37051a01a2039c05f1e7a0014747846508ce3d147a4861105d5003602f8f3d00060014747800f001a0a8413280731e5e4dfc23280ae80e700140348e8e80d7000c06e89d4801b000c063805f1e7a3d1c0078215000e0014747826d001a3cdc3088f4908ce1a9c7498f4126fe4e140c884af14a1017e0038f2b00060014231847108de3d049bf805b9e92016c7a2400f842a000c06380051d1e09d4136800d1e6e0a6c7a3400d8006031c0078105107a3d047a484630c223cf2004c003018e085413a826d0e0e030c06080051d1e002c1a083ad052e3cec08f8f368003000c06180c1000a3a3c005800100123ccc006827500260d041a4829705223cdc7988215007301cc08f8f3a802709d40028e8f22861fba006c0071e5600147478171001a001c79581c91e5a000400592e4801b000400680071e56000c06e80051d1e01643bc400d8016022408c4009800a3a3c0038f2b02e20004004800d0ead002674f8008801b1dd40038f2b00160fda004c00301ba00147704001800e3cac00180dd000a3a3c79c81cf00023cdc0808f2f02d6002479988730c3900260038f2b000a3a3c00180011e6e0404797816b001a3ce406e91411e6200dc00988ab00d600244ed4013800a3a3c8a08f31006e000c0038f2b02023cbc0b581051e82073c06e805904ea5eb479a8fe1234e18f2000c00d000a3a3c000828d050202c479882151e65000600180dd000a3a3c02c80071e563ce40e78001232246ac42387570026184c7994013801a001c7958f39039e001474780590006037400088470eae004c79d8039006600dc79882150006031c06180c1000a3a3c00582730bea00c483083a71e7e3cf489f8f468073001c7958f39039e0014747805900060374000918680270014747803900bd00060068f39000e3cac00180c3000a3a3c005808b011a00040048f351e7e004c79882172ef63cec058805f0eae1dd40b8929a8163000c06380051d1e09d4140826b1e65017e00180dd000a3a3c005800f016e01ac9bf805e80273ce40028e8f000e3cac0b880051d1e00240038f2b039e000c06e80b0801b3ce400680131e6502c60a4915b0a45004e00980891e5a002c00781a48027001c79581cf000603740028e8f00b246448bd8013000e3cac00180051d1e002c007937f1e5e46b47f84013800e3cac0e780051d1e004c8c28f3680e708541d64013800600460028e8f000e3cac08083ed1e5d0036003824f069d001e00180051d1e001c0808f2f02fa004c79980051d1e0a140098f33001a45b400891fb1e6a1c24001800702023cbc0828f41018e001474796f71dea083427682531e8602e4039406f89da1072009c0051d1e000c00381011e5e00441a38f3901ce3cd413e82672ded00460038003000a3a3c0088f3304fa1c140094011801e002c0b18003000e04040028011001a1fec0018007020a3d04231901b07e1004e007800b02c600343fd8003000e031c0028e8f04fa45042fa8f31006e004ca2684fb1e7a259c1f8401380060014747800704fa17d40828f41020209d495b8011833213d479e400d8006001c0808f2f01ba0014747800b001e1d5c0068f3304fa1c140088f4309da44bc00991b920d20342009c003000e04147a081011e5e00447a184f11e8a167c0068f330f2203740028e8f02fa0732008c003000a3a3c003800d1e6609f4382875702023cbc06e80c30182002c0bf81ad239e3cc479d9141042a0d141d6400d8eae001474782850006001c0808f2f01ba0014747817d23bd001e0038f3d09fe3d1427a8f43000a3a3c79b80111e66068c3ca8817001a3d04232859b092d00360038f3d09fe3d1427a8f431e6e0014747800302063cbc0bf81c70b3a16aa003cf3700223ccc17180051d1e0a0400387570ff645b480d825500260fba003c0051d1e3cdc0088f330502000c06e80071e8a13c4006400785c600147478281000611bc03781c71e5e4dfc7b48613000e4a443d5406f8006037427e40119e6e000c06e80c1000a3a3c02c800b001e00440b18709068e0d1479c82e5052e01bc79e80b10eae) (ReplayFast.packedGroup 6 0x11bc65184b30aee057c67184b519ae138cbd8813a88df01cc28884f1076f06b454083611756328c2398073076e3424237806b0c5a240c67c94892c4511be0d68a8106c22eac65184731a1a01cc2b183b708fa34220d6c1ad19ae01cc2bb8ce3096a11cca83846e835b081c0d6447d915242e41b98665069e09946804409879a13820d6c537035a317c65141ad8a6e02042398d0d0de201cc2b183b71a122eac31985b90916103cb12887b09c2340432e8409035911de13082650d3511ce2c0807288df1b9c2b18b2f08db32dc234c19f0a951196243869c88530ff4afa40738a5601ca079c6eb01e501ce03983eda1c6342a039c3f7085210ac54083b71a1234342328d01270e145c1f68cd719f23b3c039446588562cbc1fb842908ca3434a83846908d70ff438284bb0a0911a63788a8119ae145c9684465876e3424a83871d1a161b9c035862d19f2555c6638c2b08c75544a07445f8c5a555c67c4453a68a3c34973442b840e4d92214c48b0a5616c21ffc6eb2a0e1d3a1fbd41b19450fce23d800885e70bcc27043f1872e16d21dbc3b70a7e2a048718d0b246e0fbe192952c876f12ac1db85b082ff08fc0bf43ed8a2e3ab466b426384c611eca5543ebaa0e1b9c288851319ae53a498883b9024a2cbc04e940f0b4206f21e3c2010b690ede25583c71a160fac2d686bf076e0c945d543b786c20eda1f5c97712f20be42dc43c9841216e21e3c53d078e438468643c7a1d61ca425586b7090e47221dbd6bd15010ec69a684a113b20f5c2e68243009a11721d7c13509b50e9e09a81b6874708e49ad439d8bc64fac177439b9c52067c5c14393872639743348e62872719843328e5886ff3984734865f1ccd0df63328ae886f70abcb25827286ef1c14285434d86ae058a1a4d2930ab90d0604e90c305b90c7e34492b0863317249a643178b7a5514bc59490862b1984aa4941c85fb196432983010d3d01ce332807285f35fd435f425784ae23547a742f5a582527a179c5b121b616ca178c50b02225b42177c32f067d05b61a98355060605b2175c2a905d30c0c13942e186e6158cba142cd8b16571a162d74103850b060ad913d02125bccb9442a7af5a1952151c6650e3e1bac15142a58ac65512151c871249622b414d42a18b16130c97f429b8b36551214ad6eb22665bc2148c5bd0de61ab443e887f10962164c12428f8a5e3162146c6ed0a2a04bc14686ed025e4a1a146c6d5260d06b636d956e834706b40d1428986c218c454942878dc20cdc19a9596850b12f421997e509cd00462e4801302e6505410b804d00210a06ba997d925c509f637f858504f71a4c39d426b942e502c0af938c84b71bacac84259834a06ac0f0855884af025c46a900305aa402212ac94704aa04b409a8a7e84ab2b0c0958cd484a703d405542518e4a21c211ec6612d01087633c94e6831306241a742138dfe1cfa108c36b237901c614a85df00e24af41e4420f857a58d20fac74f0d9617820f1c1172ad90776108834e83a3080c89641cf84c20e04b7541cd8c8a4f441b641c98bd649ec2e5957c838f0fd438484bb07ba1014b799835225244bc01841c5a5d6449a0e1c531241d06ce2b29360835b0a1c4a441a392920a1413c8ee8832300bc16382cd060252ba0c7c43324f1063628992d0831759f42f1417fa5d217ba0bec48d0d5905ae1db843c82d314c4b4741518cf21cf20a7d251276e1434a31414d863e5fea0a5d1472c064ba4a039640829319f49314147877e1782090c5c72cb503c61fe811880eb01d407891e2823f1b1c361930680eb1bcc37886ef13ee385c6aa8e2113f233a408f8ad102b614b41ae8bf104ca4304ae2850b22520d3c2bf83ff2de601d4084819727360aa208fc6f106be33a208cc2650c3104260288047032903c607886f119d255c43788ce90de638846aa826502321be408441198de21bcc1fe8e20821344a41af8ad082030ff4a3540f181e204046a58109298e337c1af835d111623445f5410f88ba11641d4843e821303c4080941b1a95040634a86930b02506c9418581132a264c29583892eb65112078c6f301e103ce096930681e3353ca218e1281df1654b6f40e7805a007c09d40dd825a04bc59440d181a204b40978b3081a32d6c0958cd88187323c63e848d18c902fec029806817b025423f9394800f001c7c48f77059e3e0a05dcb810256343a05cc49f08b902de5588ab30a262aea05ac35d150502ce37692d281630b9c8bb40af958e0d6c5f340738c4216f435693fb0bc101ae68086271a1101a619782392fd60af4a7581b3067d017e25d97dc80b70274ad340398db24bc2019c65d13fd004e21986588023029c06380f922220b22007c7230dd64342006c6e10db20d42005c16902ea060c7534009860e4e62003c00720fe0b4c831400785aa0b4482e4005842a4ea415082452cca504a001c6970d3e120432c4001800e3cac0028e8f00123cbc0b5800100060374005800d1e6e0b9479c8f47085619aa006c00f1e6600040038f2b0006030c06080051d1e002c13e80111e72003479a882d05da3cc47a49141042a0a843078341007100360088f39001e3ccc00680071e56001474780091e5e05ac00180dd001608749728f2d23e600cc01b8f310542090a008c003020a3d0400780111e65003e000800b05de3ce408c80071e56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19dca88475f8a264f623adc30905651d6687882488e9b056c58a41d983b25f623a3d6f30062175ca10473996e2144c5af4737890210da395c58314391c6e1fe858e8d6b103c62f4685824a58ba33ac929144a2d7c0958cdc8ce700b400f81428ce3057c091466f82b6064c62f8045028519ae15a93b68ccf1a3495846518302449a327c0cd2de6193a189cc95166e04d468b41fb997a2d4c09a8d9281db03b4189876303f5193e38491530219192e25d84e0874f07ac1d3463d8c7a600c096812b19b518f65638a37026a2a12148c627052118ee1af8adc817702ec57b46398c7240ec353904c8c731aac35290408c6f1b8419b95968c6b145c6e0461d9c7e145470646138986162ca618701287d1846a2085588c1f1034200947e8c13209c19f460589e2154c9a845f98cf260ba2fbd6b119d517d62c993808ba304dc09c803087e7040c1f943178c420c5a0e1c705038505be141816e885f10bcc1945ab8de6181228dc51b116511f629d847c80eb166403a45a58c221d622bac0950ae9168e39c94888b43023c60c459f8b9e5f5a10dc21b2f79163e29497cc8b0b1c14b4b45738a4e4c622b8c4bb2f61156e37997568aaf0184bb34555890e526a2a5c7212b0d150e38f96908a731bac3e945238dce547a290c0ed255d147639096b28a3751c4b4642c3870e598a02ec05d0585140e37386ed19cd1256028911e80a704ec09f8053268911ce0ff839888db014409d445f8db653421fbc49d0d020fecad943ef893e5962181c30304e10fae1df851326610b16b21818c82171d4c0be40738772503a035c07319de0fac684897712f20b1428883ef19ae12ec9338cc7091a0fdc6858519150211f422f810b0e02542403583fd03865f340aa96a5067244bc37c406b8cba1b9c684806b2495042e08595bd0d2d117e162807319de0fdc685851915020fbc66b84bb0a22328ca73810b2b890ffe332924a87ef548416243ef858a01cc67785130a2a11ca162cb2f07de3434162856307ed0b161ff888d10820fbc686870100e633bc1f58d0922562a049af8d0b2ab63404651838502b60b121ffc3ff19ae54247d543ffa4ce12ec1f78d0d2a121c040398cef07d63424663848d07fe210443e85a30b52158c0f7873b150219749af852902fa342c28283fd00d50ffe43886e708d90fbe394807319de0fac68483ff26be342c085845f198e12341f793870aca34046718705098614c4add445f8de21b9c38f8d09236e117a1ffc3ff08da4cb442043ff80e633bc54081ef0e520fac68485a9091a331c9338cd70a5e342c378845f111e0ffa1f5cca312f225dc1f58cf9050e147466385031a1a4d4c685810b0dce146c32e807319de541c5978c2b10e2027445088ad0f1a5f2467187090986507ca208e7d0336154c0dc92f7092914761f58cf907634c3c1d8451b8a0634341f58cf91946146c68086f5263e2eac0398cef2a0e25dc4bc86b90d6e4d4c1908d0b0c56147429092c10a4617ac36f92e9031a4b44028960f19ad148e1f58cf90d6e30ac65193531a161b9c281848b2a0e2cbc1dc940f07ae331a290cbab07d633e42f9840f0345147613693a92e55146e98f94132902171c38380552382185a281c5030d0a25e44bb828109fb0ca4bf943eb80e633bc4bb897909fa14442978d0b0a26146466b8a8124ce12ec23e83eb0e02602428d82810652080c257807d015a041a28dc3eb0a07539c65143eb89fa14bc685807319de144c66b9267198e1ba4a8388a10f1a0fac61544fd80e633bc2978d0b12ee25e427e87013012542428185630b2a444cbb28841111a168cacf848b1a0219fc35d450387ee13f62978d0b2a0e343437884fd17564d54bb2888c89fb14bc6858d0d0de2541c19284fd03d60e641b99765115a4c8c39744fd864a541c0398cef0dd256ac9bc44eb8cfe539a26fc6f30c464b4224bc58f251511ce2398d0a892b07bc54044938f7a0b72237d2d10e261b2ca14410b8ac63434378810a88bf556c389845f1a010fbe3738d0900e633bca8381668217042c3848ca28217328c1f78a8102164d7c685846f0a2201cc677851319ae12ec23e897712f25f3424183f52de6056c0e1930b225205b40f3970506065a1a23ec13907ba1392237c3ef1502042c0398cef1a1a4d7c685846f06420c94651847d092656e485c4493975625dc4bc86310c5633e468085310582520223ec15b0e1225dc4bc926d2e825bac89981c304d911be23e81eb07320dcc35f848b11610fbe0858d0d00e633bc2978d0b0a3211bc1f7847d8b4a20fc85b88ea88df01cc67781ef165d042e0858cf90a5e342c6848d0d00e633bc4bb897908de3404035866521721444289851919ae2a0498c83db026e04e497485ea88df1c141fe83ed8b8e51ac30a830508c9042e684810b0c5a11b2085cd0907da3404237810b19ad11ce9af8a80821701cc6778d0d24ce331c2468473108221f445685a70d66042c87944738dd2541c438446faa0e11bc29792d11a1511be0398cef0a2a144c54096191a1511b62978d0a87db1ba4686950723325512039c07307d90ede3759306835b16ec2f04073835a2cbc0f584732a0e1b9c03985630aee338c23684b519ae32dc99e8125038906b60d68a8108de0edc388817503024002237c07308e6541c373856308de15dc236cb2f08da338a237c073035a) (q (ReplayFast.packedGroup 6 0x189c5f98e2d04ca1c1c2e786170d161a34675835f15a60204761832301b626f61c18157120526d626288f4936719840be49af891a503a179c4bb05e526ae1dc864b8a4a192a179d33d0a4a0bca4cfc5770f55266e25285b8847b0af411e443b8d161a3406d42138876594a0a8c679042605422c8c3292235125e381941b092e164444f88e8932b049498d45e78772179a4c9c7010b161cfa286c4210abd084e2868212931b08e41774979857a01aa4bbc323063a036a036c38529ce01b41cc496da0221cf24b3c84910ca5a024aec4bb11e90fce1f9873a929f067c85f494986e600324a3c48d249524d62c980da8f2f0e543cb492f870a005446b492d8b0e1a6c3a0427b8e02164c13d4929ae2e5f6489b491b8652246a140d64f0501246e44f88d52d69245e07b80aa922759d422b44dd84524d6a00bc01709b91fee00b87fa88c3005c23044c9802e13221f9c01707e51fde00b87f68997005c26547f5802e1fd22ebc0170bad1d1e00b8746892b005c24a4797802e1e5a2e8c0170ba11df600b877c8c9f005c3274637802e18da160c01705810be600b82f8921f005cadf41c7802e071a143c017050d02f600b80bc83c7005c0f1490d802e52e247ac0172d4909ae00b826a8293005c0a44281802e0a021d6c017075923c600b977a80db005c0364009802e0022086c017021923b600b970091d7005c97448b7802e22da474c0172f9d239e00b976291b7005c83848d9802e5fc246bc0172ea51c6600b871891ab005c971414b802e052a468c0172e49232600b96f29187005c8f848b9802e4bba458c01729ed22ae00b94069153005c9cb48a7802e4ad2452c01721d9228e00b9206913f005c889489d802e43ba06dc01701b5226600b90ba8063005c0184897802e42d2444c5630f551576210856085ff15ecbce96d90ab9063e33c8433031e51d411286d905fe0542443c2bd00cd220e11c839c84fb005c37f827d2ec521ee1df83eb0d8a1b1c9fe85e090df579ca8e485d896a563a41fc51701e51d563aa94829007213436885e28ecf445417747559006214a286c2ff044a1b6c7654213a4f2084c4cd431f927e143418f46db8db65c3c3b3927c8df704d43aa40138866004c32b85cf248d1916365959f0c4650a2306c6e506db005c30642138baa493a019c2b5006505fe344942481a7005c0bf40678dfe084c39d83730cba0db4369864480cb1c8c869406384ce5b02030cc0506be2e9a011c1052351008609d84e2802f14bc00b802100c204ec437806100ce019403180d311861beca34845f2eee1c2401185110a15034e00b802100c204ec1af80d300ca018c75a883f12b9008e032806300460d3c1b980d3064a0184033973110b921ce391940e90df018447880d300ca018c75a8395069e26aa431c57b0e7520fe1ca834e8047008c0308863126920ee36186cd0ea9179e86385e681a7008c06989af122d034e437802306be26bc4394061907e034c41d806090e7246c45c9469107e034a437c023135e24d2431c91706be22e2430d4f102fa158c42fc65d0e75217647888ed11ea5554473406180c614c446c402384ea019403080170046090c0d147898a2e04b43c4453d8a7a448241fc53f00c601841038196907b158c895483b8a4e3b0241cc7232685034e069806700c614c4a3994e2906f197c356482d8b9e1a24aaf48278b7a18842f0481f8dd2552a40ec84910a61f7c3df87d500d11b763798bbe8c371b8436e86e30c3659a4437481b8ca619641808ef490330cbc64e481787c2526240ac22913b1204e1af8a6289bb5b7426e8494901b0cdc985480b8b9a08542f64809871a5f62140c2812ea64a7a403cc25100b144c61146abac1a60620dac1b51d711a9635286ab212106d675981b5035e3d52401c7bf05ad200604e80008fff1cec1c74609875e04d430447678aa211fcb874491921a243c330891288c31c24285947f0dc61fda051c461088a12443b380a2811b022c043808d1ef91ff629a84e88ff742d427347f9877e50323fbd65f2e8d132e2e884e48993132c26447f583861314aae44c9899200c2050c51317c900ee01d81b501411fce1d483d713fe10e23f8d051208617fc81b4117822e527a3f7c5b903b616c217ec5c90cce0bf23f6c5c50cbe20ca3f5c4ab08290fce39f85b307e616c23eeccf305de368a3e9c71f0e4a36fa3e5c35f19f51f261af96cc8f8f1c942ad45d78baa175c2e847c38886190a3e0c7c1161a188c58547c18c4a18c45be459d8b3a412c2cdc59b21590a8e5ca8b91171e0a8c5cb459d8b3a42b23d8cbb1046608d461847af80920f9a3d5c4c30a110b460008fdb05a23f8a3d4d09b20f11e9e0688a35026a2a0a3d2cfd51fbe1aa47ec47a39d3200023ced62918611a9e85486a721191e6e7308e690c42395a3ccce110a2a390a3cbc73d2eaa1cfa3cacbbb178a144c5db437f87260dfa3c8c4a50d7e116407b87828f171bb43c581bc8f130efcacc81468f0f069ca5d84e28f071164a52845488a7114c973853b087210ee073843a8efb14fc25596bd05f216c23bdc5d7044d1de60f7851522311dde3918725195d1dd637482508ee71ba4b3f47718842207a3b6c1e103511da625a819f0e4a003c983859d03891d8e23486c725a119be24686b2822b14c40ad819318be19bc040802b098e04540e197088ec3) (ReplayFast.packedGroup 6 0x3bc27585550806013c1fe813d0f9603140648596827b089c02784f10aaa10442888403077203bc2758b4d0b2e076c5228061027a18c4af48a46969b013c077809f0192035c44e404f844e1c1c1fe804f2c9a141426287ae809f089c1fe80ef0e0e100c585816b0aaa0914275809f0a2210445a685850c325cc41f3865d0d061b7c02796df113e036c2a3810703d61c340d98a54969b03bc3838403161605ac04f8b4d07fa1c1c0778403161605ac244834509da0d4a244c707068a027cb6f889f091116263e583290d7d100e11380ef0aaa027c2018b5307fa130cb2685890b1a1f2c1bb87af113e03ecbdf858496a7100c1fe95c8969b0e0c525440381de027c2018b2f8b12163452544038986100c38386058c0a143a585c6770d6d139e25d84e691db0e0c1c089d0844f2c2c2aa80ef048a1c1c29393392696053c274809f079a0f7446488ed04ce018c866822683672cbc1af8ba303662e92597ca4703662922030c70b165e0d840304a4b913e1afa030c06114952cbec088a7c96171b7c29384e295631aac0da8b070c622d9a50ac3dd142a107a476c89711d928d61ee841f008a13a250ac04509c92816a67841893a3127425780da9383301c1ae8cfe8913270435d416b8d020fec244816b0c291226340848893372fa43188dfc82af055c1a74057a996091402b43458dc60d1428747cb883a562c8b544618956027c1fe852b083a1054ac587cb0f5e48640178585098a11841a288f48043243c010460b8dbe182c287490fae36138a3e5c09f094a570c17c899a8df31254273455581de099404f83fd01e21f2c37c867f0d0627442aa80db121e28522aac5830b1a15524e8c0f10d061a3436f82650f960ff404f95372dbe236c06d890f00f212bc156805508311f2e34087c987f618620e6c4bd13a103be0e686230c5a03bc3858ebd0f921a5604f811982b614c404081cf03a2317c0ff80db07f255a445395e481df073431680ef0c6204643858a350f950eb61e6803082330734316863101de1c2c3e5810587fa1c240ad8531038655a4a3f84c32e82531c30a40ef81de28141d640ef8d1a1b7c13283fd0df203c404f8b0b2e96046434a80ef11ea036c03c958b0836041455843c991320f2406d4a05870a506c27889028f931f2457549f386be2baa4f2d41b090e539a3e5ca0514a1175e678835f15b10d1e2eb82ae839b1c2c0e689e5068e3af43e582058a562d32004c20500110d1e4f281cd0a5628d41a38ae3161627ca4f2cb2f16a6189c4f24b53839a1c2c597852b1d7a2d36040820718bd2cbe0e68a350a560d1c585863314961c2c5024b1b82be118258ac58107e50d1e1fe852b25061604aac8507068e5cc2585c3fd0e12027c13296990d1a03c4b5185cf2e965564018846500f20bec20d8ab180aa0ab2540c5772b9128d60ad809f03860ff436f95692e62160c2bf826901b6226403e9760944b0c8c1cc4a1580fe3b0a502c35f26c528061af8ac093f30f342e849f7866e5d124f9c3611805277634a869301b50eb613285850e0e027c34683fd01e21b842e785d3001a168c3c0847b2a6e43e403c82af075a10624e8d5f724851a2e38f87211ca1175e08c969904ca1c1c03c807f11920d441aa838b250907362eb868b0c6607345ff8c010dce18cc5e48725113642dc38580611496274431989dd180e0e14b7549dd8e1a5e349a749498e42369a08cc3fb0d2604620e6c9dd04ca1a2c2eb8949169a2dcc4f48b79165619841af832f14620204761831d1636275415e85bb001a0dcc0e6494993ba1a2c2eb89e904ca36e438686e7129236b46598da706be2a9c4388081115a3b0c9a7831d06e600344ea494984ca1c3437389f300d6252467f49f384ca1c34373835f13e62b84573894990e222b43468949269d27ce19782650e0e020476182af063a08a43a7889b222a1f7c19f813513aa1b7c006924306e611f49268c6b057a37da4eac7070c2e2754b9849e98e0e0e14a0d8f1309fe240a4eec68b0c4e175c7168e450e42189c3738871115a1c3438889dd1c961984bbc97c90ac63864a7f89e595be0d7c67b49dd8e060e14a0d896d0ac60c74a8a84228d1736a42eb868b18060d7467d49d587f61a72345c6e70d16275404087cb8f962b8a4eac2650e4a393476182af061208a4b8e8c808d1739343738e470b8a275472a86690e4a1a2c72649db824a0bba4eace4d1c8e171437387251c9a539c32e868ba79232022ebc70b0d1618cc2eb8bff0b9e0ff4b9889d184d2099c1fe809f00c2292c298815b0e3655a43fa8115114e562a2ebc68b0c4e175c4e885cf19ed2746313868d19ed175e313835f0bae2b7c4e4c5cf0d1b0994b2345d7813e020434686df0bae0454298815b039e4be410181ff28fe120c06d468d8102027cb17853102b6073c0e88c5f03fe036c1fc858f02d25bbc4df468b939233ec72a868d0e1a1c441af835d15c6300c04089d50d161b842988c5f261607ac1b993568baf1b7c29d85d708fa06540a9836c8d17020404f89db0e0e09947618617063a0c8c34589d10706036a4edc08113b60ac41579393063a274a4edc2612196274a4eace550ac61594a7f8e1a93a7000c32a49c98e16027ca7386890d221a3c67d8ebd06be272457149d1813e0ac41a7832302ae036a4e4d41b0b2a14c40ad81d101b51a3604f8e2f0c66))) (q (ReplayFast.packedGroup 6 0x13a4fcc0d5018a0caa1abca4d0c4e29421a6ccaf0c4e11820d1c04f069a49ec1eb81a3013e0f3c1ef88c90c1d0d361f6812318220d34319862b13e6340a1a6c12307da3044027809f069a0f7c1e788c9156227e41ab4caf975a0d7c528434d9822048c1f6834d15630dcc558415382a617aa608c1a3013e14c4160434d93f20d3402741a393f2306409183ed009e068c608837313762ac2608c04f175700342f64ab18dce36e443888ad0e1a29543978c110c4e4d3c60449f993f208540278ab107be090a558c3ed13f20854b838ab1083e10641f6804f013e1c245d584f50c6e05b24fcc04f07da27e40278ab1195e202c04f83df079e2324b9c88aa995f107c20c85ef09ea5cd2645c6330c5630ae1ae8d029833013c60c85f298031bcc6454ab182460fb40278ab107ae2d3413685cd042a300260cc04f07da0f7c0a98c018bda013a558c48b07da048c027927b180208542f58ab118320fb49d483ed02465efc6dc81eb1856328e3198361016930ae373887126f222342eb955b17e9306602783ed013e18dcb844c0193b217bc2e6826d169b031c06c84b087db048c0278b4d07d92fc6a40804e87db171c383809f07fa51ac1338a051156101c1f69536940b28142f74bab89f65d025cac5c70e0e202c031848528d52d3602785c70e0e52042f5854907be51ac13382428247048c7518b4c972714acb264b4d809e048c25592372b5e13f45a68b93172a0fc624383f0972b471404f80db239208044dd9667227a15f421b4b9389fa48dc04f82870e0e52041fb816b070600141a848ed8ba25d622bec57d0b690f9600d83e5162e1be6b9d809f0bd61b7c36c86f88e5712ec292872a869b00342f54123809e3ab402781230699101e2e496ee83ab079c2cb4123813e052c1438325263e13f435f88ed080e0e6409f820b03ae0754ba08122970722ac5afc8eb0bd51b9633d94508c1f1c242e4927b0dca0f7cb3391c720d6120432a44ed813e0a1c0b6434d97062d7c027834d0c1e127406483f90f961c24960913d172613b45ca460f809e027c14385ed0c1e1b7c36c815f02d92e5604f90f10aae22ac20c460f813e17ccb9588aa869b013c5af860f09fa1c245c1809f050e4b045c981610416227c06d97bf07020d325c9c09f050e0d52307c09f0be617b44dd83df11d647240af860e965f0f6c29d8b2e9707013c5af809f16e70a1c4cd41578706055a5b8c62b16c30d746834153813e2ac40a988ea96bf013c1fb809f050e13f40b5838328260f7ca4087070486202c1a846838e0e1a0c134861696a7029c8ca907c969b4d3436c86df07ae49ec25089d92aae1adc8e48ee3090a54a2597d73b013e17ac36f85cd09952ac63708ab0962f027c2f985ed07ca23aa585c351064309b4b7883210d712ac636c835494973e7c2f6435586aa0d4c4fcc80b2e0d0f8604f973b07c2205c2f585cd0ba1266eb848975901644a23c8c703071a161e2c3873e8c2b570430a8790929328c455a809d14c91fdea028043083d1df621295b48e33144425996ac8c33533c20d46158cba50c2305c135076d181629d933913f24d122afcad30a262b022aac51317c103be683805786be2bba027c05701de3a8c02743c7840e5af202bc0ef00ae013c19286bf013e23b202bc057078e03bc027832507321afc081820b03b6075c1a797412196037cb6f44898e4a2522027c04f00ae0184311863108c32ea41af8a4c80af0f1c077809f08c20e0c4768057090a121cab44461878e03bc0278295080f0c94bc88399080e5fdc1828188880f027c35f871907310f1e1e380ef013e23b435b41b3836652f21e3c0ef078e1ada201cceb06ba2fca1e3c0ef0d720c9407786b90642013c04f89d10d720c840b0809f069e09b400e802f0219089e899826c844b089432b404f81de013c04f877d044d0d1629b9336844f04140274057813e292a027c04f027e015c1fe81610976149c1bb413d897a5f9202bc0ef027a015a0d9c47f097a52ec2af416b813e227cbf780da809f03bc02784a100af03bc8e286bf0652027c35b868101b60e0c38383fd02c25dc402b81db068a0d4a02bc55501de1afc1948b0b0d6e1a048e2809f01b60e0c1fe84eb1b72015c2b1816b14a9015e0d981612a6e2c5a027c04f01de12ac02b80ef09d61c1c0a78db9009e089c2aa86e707fa091409e8161036651fc28390d90c2a158c0f0865d29960f1c55888710a2622b4a3e899a829f4edc8658974827b127404f89d1113e5fba02bc04f01de13ac2aa8707013e1444203841311da103409e89d1036605840a780570ac643640f083c7848a389424586e7299647845584057aee2099c383809f068a182c02b87f68367130c2c696de827b09a43419512809f100c0778b0b09d636e4027855514aa04f42b1816b8dce21c445695b928f904f6585870702d606cc341813c8367027c35d83c7113d06ae5bc8c85013a3762027c04f2d2603bc2aa84eb009e100c5858e250e0e1b9c28883fd08321c3452a80610c6221c445681ab0ac613c4398947d06e61974b9a8614835713ac52a870d07fa2c2c383809f02d654dc230865d0d0606cc39781eb06e60e6480c81ab03d305840f444618e0e186430a86df0911100e201804f2d25100e077809f165e130c38383fd0c09013e077822708c2013a09ec3c7013e036c10485b4809f) (q (ReplayFast.packedGroup 6 0x325c64f8c1d077e4ccca07844f114210842458c9b104a5e5c94c8a71193a04b4a98431386260a240048b3916822d1458982392b590c4e0b5831303cf19fc459942703ce027c192838713a21aea189c28902d62bc4192831295e3002438887f70dce11ca3fbc71f0e4235e2239c1350e9e182c88a95d486270024114813506be3ff41598a8b027e50b43d0800085134c3c0b5c16b282652041ef8243042a0406382810082d705ac0048c3d0c622e220b5c16b15e2002438883130d0e1c84373874f104621341228009051211cc29d864706261fdc580431380120c4a3fbcb9d177a2ed4340c239013a3dd2323d4cb0fed0a26004828915fe2d0480b8b388513002414483138c620d7464f4289973a2ef45da83bf075d05ae578809f0a360c4ca88865d24620ca425080090dce226c432868102d60a2428883fd0f950a2600495110cba2bc4373809f0a360c4c44d88650d0205ac1448457ac0a2c82144c0092a22197457886e7013e146c189889b10ca1a040b584730e9e208c22b83b9075e0a245ce44578012544432e8af10dce027c28d831311362194340816b0942191c22b922907fa1062340c64724390c4e38f87212d2a1a2a0b5d5110d0248c4194816b03fe482c004870b08e60c4c3ca85130c62355a239c0091a7e18c45db431395e21c8437395110cba00245ca83b908e60c4a5cac6e715e21c8444d88652a22197425080090c8e1152578c0091aca18c45e04647884220ac32382bd1a392ac62bb82f295530d7c54a49f38012358a193c6d9064d275634080da9337310c69a940f168d0e6e1cd8dbc92e73294478c35f1531019e15e856300cd23b60048d6691cb160c179476794ae503c53a4687973a0d7c51f46379876503c6964619987a35945a08d2f0e42503a308c7250e4236d22acc1db01b513ee09f800089eb4a0c2c084a711ad13b66218b471a6a027426ac1350001130636684d4897f1304690806b097e2d12260c31308e6307458984bf865e1822239c2bd27721b4496e43138626096a1e8c09f064a1afc35c839908e623621aac7250e423152193c6df0af6184443141a387a217aa07ec9ff24a61a3c21b406f8c3251aa027c30506a100260048385013e013c03781a3013e013c07e83df079e043207ec06f009e00241c2809f01fa068e0af814a81fb1c0c04f85f3047e18dc1a9406f8012510c07e804f064e0f5c04f83df079e23240d1806f097e0024381838528360d544b684ff09e2031c5a687ca86ab1c0c1c2929f12da0c141ac432781fa01bc25f8009009e49ec381838528364a7c4b680c7060a17cc193835909fe13c49c7841a864f1b842f540fd897e03f400442958dc205b207ec385052a4a7a037c4bf00121c0c027809f1012593c1c5828701b62744bf9832701fa13041ef8355013e057c475958309f601ba260c5eb083e106436f84f509d912fe0048703009e027c2e383fd2dde51ac13388ab28250fb63b3874e87170e2c343944e82470f6c29a809f0be6048c27043aba61a17cc091c4bf09820d32004cab10011015e15e97eb2876191a004c057009e00241ab85590246189c66a4057809e00241ab83ab07da015c2ac81230c4e29fc405852b11ca157428b8ce1096a09541db412382461564688804f00120eac02b81230ab2183c1ab8d030a5623942ae86e71136219403585512b6115661af804f024600241ab83ab0ab2189c02b83ed0d2e2bbc57486610a561c4409f82551ff12396384809f0d2b054c0a5815f133d1566004804f02460eac02b83ed06ae1a5c4f987110ab1157694c958d150115661af8ac515f22bc4334852b027e1e9c7fc4057809e00241d583ed02460d5c373805700d6541c2ae8627017e33b468386f12a7a226c43890b72ef25f242b18ce109865f4c99484210ab115760358d030b8a34443348c2d2a0e1b9c96e82bd1971015e004804f07da0d5c34a8627017e015c027800906ae0eac313880b0dce1c9c43887e50e1a0d7c56a8ae914ce5de433085630aca2b342618aa9057a5fac994819b0ab91a56004804f02460eac1f683570d2a27cc1af85c515e1148640580bf12e61b9c44d8885216e21943a980570de20d7c55b8ad511ca2ba4533848d2d0615a4330934f29ea1ac415e852090171c7c3908e5a8d2b183c37389f306be2be45788a6b0cd24b7415e8aaa8c1f1c7c3908e648aab60046f7851915891546664806b084a33921d5c709013e17244dd927b080e580c1a688f10756206a1f6c69500110d5e2e3868c869b580c120803080132ac400440a1912e23b2004c123014218cc31580091855068e30789ba82a70f5c24f83ef24f6441c20a40098142048c0048ca28143048c1f6855502a6068c1f680a1009e1734b8440a1809e17ac05083570a7e081c1a6435785ea30621a6d7b30331068e027809f050d018e103819880132fc4050804f0246027ca0983cf00aa2324aab85c70e0e090c4058063172a068ca3583512cce10043038009086e154494e41a38e0e099c03189d5060e0d42050c12307da322c09183ed0aaa02840a9c35f06ad0286050834d008e0fb4027809f02a60f3c0d1415387da02841a6804702a6013a1a6c12307da3064651834c8aab2ea43138bac834723244cd40a182460fb402781a31d5a304405086270aaa2fd2050c0a117f13046319862b1c6a144c7004ab19d5a) (ReplayFast.packedGroup 6 0xdccb7f44738e220dec313811300121b9c239852116862c4c59c8b45167e059c44d8563166e13b63ef8865110d11ce00486e7026a13b4290847304b6183e11483b90be5148639287211a4113b630c837b82d600241bd8cd709d90f8624d8ce319c90dee0b5800919ae32940b58b4d07c2122c004872d0452148468086e713360ee41af85ef06f62a62290c6e70916592c1dc899a87cb00246b386231add0f860b5848b0012335c6c941138d1614841eb85eb0b9605ac24f89d92aae128c24580090dce183c40b805f07c21be41f28511014e55f408985631b7225cc31391e12c3633b2307c68b0a420f5c2f585bb13b208a40b5849f2aae0024373860f0c4e202c44d8865134a01ac68397d329e926965a186e71a82253c239460f8452183c652872d968e19ce3738d5d1a8a144c23945218d163ab429086730c4e532c0b5868b09160024373872d00d6541c44d8885216e1d4c29587fb0d2e58dc66a8d07165a30a4a9e8cc5269e1ac404e837306123e5c38a851714fd268e29f808100c51cb60b5868b0ff614843398627091600243fb8b431ada1cb46b947fbaca2040418287fa8e5b1b9c44287530c4e002433086b10e220c2437886e7113642dc9a783732c56158c432852b06be1cb4239860b09661b44ade94f5059e30fa396c715151914860b58b4d0ff619cc313868b00121484b288ca08a4305ac5a687fb0ce6189c34580092ca235044a78b4300121fdc0b586e71142209431384730c160ebc11486d10772592c2f78d010a420dee2e6808106f519ce004816b0e5a183c276c6e711422044a65848b188632946a28b471a6a35d4276809d0ce61134ac9842525323542396c60f2996122c37388a10f1a310c4cd8ca5134635746a28b471a6a26941dd83c106be144c09a8a19013a2a641ae8473260e55fc0f88531010208ac25c93711d411a2e345872d0c5a18cc3138cf88e5b1a2c30cc62d0c66189c24580090dce18645de8d6307724fe4b57468b8d16499c677468b99de00240b596cf0d16122c373889b114242dc408872d185a01ac6648cfb16623444a07809d0bbe113402d85510c824c5c229472d82d61b9c3458cef00125b3c4508811113642dc2458c431ace2d1c69a8d751afa08e404e805b089a1904212872d1aa2158c2294cef8d1605ac2458cef1b2700246b380090dce310c6638b4703ce34d26bcc0092afd3436b668cfa978700246b386311785342e319862d1779342631696ae9a0300246808d6f0c562f0a680c6270c6d33e600496af177a0f646b14cef82d600246b386310c4605ac0048bc31ade25cc1ecc70507b11fd61fe87050fe91ffe23c847b0ffd1fd673e95bd0a1e14c4b8c43d987fa027c0b496a307960f6401881550fe9339694192e123c5338e25683fd250616048f1852b2386141a670ccf10a26336266bc7211ae911d60cc8111032d114e973847508a5331e0048d450c5a34fa3fdc47b0d391a2e0b5860f0c5a1a2a2e8c3d508b9102644b8409027600c41e687fa881314ec271853b0812174246dc3fd11b532de675851319a5328e3798d628ecb1d941584c8b8b8a4f4a62ac281095e080c194807d020d30ae41485fb18333c5c7ab8eb720192356bec88d5253d05ae0b5809f179713f4140470d8e4a1c845e5463780121c345df41d98a620764b9743f19522145c69e416b82d618dc25586bf2b5e0fc48e44c119c0a145c57742f9a5b60be44854bf186be2ada5b8c7212d7e144c71e4b6b9bfa144c7194b539c0a144c71c49d5ab9a33524a7cd590a263502467c04d16a5157e5b5855e8ecf020434c472f896a253a31bc637064a00240b584fd263e1afc23d86a12e0a03541928699073202041054699864a0acc1588699060a1ae231bc16b1b72002437386370e1a2efc5e08bb327962e22386c0090c560d74650463780122dc45e3457d89021e0a262c70507fa149c25d82f12d3512fe0ac81c2889f00b426296d087a335842898d48875b08042be4313a85a2a2a0f3c3bf281d05ae0f394810452504c1dc809f0a36555cb0f816b04ea002498f83250cba1afc91b848b1b720c4cc0686e7075a2cea189cdb90dce18dc18983ad8a2612fa189cc37281e34a2144c081013e1c1425d83fd306a11f40b496a30759079e0f38bf103ce05ac189806b0512002464f87210dce1d3c42683d11d9e4e2a1e8c7110012307438687212eca210464e8c97064a1b9c04f82290bbe0acc15593330ece01e412f8421084a44ac44b97931935079e0f3831302d600245a0800916262d1439082390dce2214427938b077200241af8a2d010214ec9fb41e782d6079c0b583130512113c192800907a25aba386c325013e12ac29a890b0fde5cfc35d820913a9113e2278009064a0d7c1e88a58889f00243fb844f00120c941af8a9707a3020429d83d11ffa0ac412f91f50212092a227c2390dce2214427938b07721c9c3ea889b0fbe1ef403488a1102221c4456832500121c341af8d15013a016c2278373119e20ac3978425153a35545fcc53b2689233e32e8641119d113e1e88a8886270c4c22780091931113e1898009167605ac0f38313001234fc189828900125a14b5f80090dce30dc6948d4300b60af468b43138626113c5f8c0091641113e004816b05120c4c227806a972b5abc578c3251ff91d9e1928ffd2b561d9a227c7210dce)))) (q (q (ReplayFast.packedGroup 6 0x2696c078adc933707ac50c48b98aee4a6426188b892ff0c1439e4935826e04e44754907abc234fa478d3f9176d0716446888f10960712476c5632bd923962f086d109b122e6ac69566911708a44db488787d2105a43dca770a2629ea41fcdc3091a37aa3d3cc3727b230e22ecc5d92b0503463d380d1158916562ca893485ef0bdc139481793a21afa1dac49f261a11541da92da902b1ba47d346d78dda1b5a403c70116291cb6289887a8e57068c45c46f98e562392302d0210c0917d638085f48347172c0d146c18dda576a234c72508d10b1639092dc83eb144c16241c58dd207d2038c725038900de01b8070823f1b0408f46a7860a275a352c721279919ce26197e48c3309e448341b38c565e020a2c13d0872035c0a281b289df13bc39d45938e0a0ff425d85272da1098e1fe870504c65e5a276c6e710e22234a0b92d10d8e2a746a4883f16950ebe37f83fd09860eba214c3fd0dfe106c20a807f09621a4c23c842888e719749ea43558e4a1c841aa8e77169e02746c1446b87fa1c1425d82f12635118e94f859311ad114e35286a6889b36bc3118da887c30d7c545437b86be32720d0d57f194905ae72a86231cbd05a6293846a8227058c016843880cf351428b8a98807300e4033800906f5019e033811302d22e4c08094cf290105a601c800902d218b464f4169807205a2091c53f266d00e6004844d0c4e18cc01c8bbf00721134316862702d6044c00481231ac500e6226862d02d6044c29a8067146a00241f096091da6171c01c81a0889b002422983e182d6044c29a8067266d05ae226800902d6189c6a0862700120d7c54a86370c4e044c03380092d722d0c3138009077235b409a87210e22096a0b5c16b00120f84abf444d88c61134319811300ce00245808bb7178204d439087112d860ee412d4463801205acabf844d889a555c09080ad0012118cb02813f06be5aa4189800088c70204089853f089a0484103806308ea050a090c24102411136004844d1a1605ac6bc844d80120f84316844c88af081c905445382d623c21f0c00902d6019c38884ec82270f8408986270012115c65043e188a6044c319862700ce002422b8473177e0f6c1f08aa888af114cb0f847288a7044c313800908a6328408984530c5a002422b9557193d115e08984530012115c2318b208aa32e942898ba088c7002464e8c1d192e123423144578226114c3168009193d114e22b861908a5115e22995570aa1114e089862700ce05ac00484531a0235045a1894f1ada0d7c09a8721152a096c040853112fd114e08986330012114c38586e717762ed45e08b010f2a2edc246872106be47843058a3f0ac612cc29895bc88a7019c00484532f2e0fc61f885130a322a32229c0670012114cbcb845688a719cc1dc806700120d7cbcb8a8d08a62a5a339d41308e7044c23985518012044c319862d177a113603397972d5d044e089844d02d60024652800902d61544308cd5d0a2635122a8c06702d600242a88d0109db13b41af83b925fa2a622a8c11300ce05ac00485c707fa040450283b909db35145a38d7508a704d4390825a822700240b5811319490f8629d92fa82270f84089816b0dce00246ba87210e9e21345e1806706be2a6429d92fb07724e2c11c8c4287c305ac476411382d200240b58d670e22044a1d7c58b2f0a4d42089c16b0012335c00486e70e9e208c6a28b470ce6177c1d7406780ce044c04f816b07c10dee0b48627194105a60b580091949019e388806702d200241bd86270e5a499c24586e711422d0c6ac8d31187e35b440891e12c2e158c21284531a9d11ce316862713e50dee033837b02d21136004816b165e25ca1bdc16b07c9019e0b492670e2205a4b0f816b02d2019c1bd862d00d61c8408986e7198633ac6138167113632cc2b184ec86f701ac390848b0dce33246168b310df202742b188a108a620442a8844c80cf1c440b4961f06f618b408980090dce122444d8d2f187a35946ab8d1d0fbe2194033816686f705ac0048b4702d2587c0b5861102d60024373874f113622146b38c431aea44543ef87bd00d2348a0b4c16b02d2127c239880706f627543138ce0900f11cc035872102d2128c24f84990226122c0b586e7013e201cb6688150c4e33dc67691e107ae17ac2b186d911cd205603587210946127c24c8113091605ac04f8d0d07ae17ac36c86f90ac6239a403c47300d61c840b484a3093e1264089848b02d61b9c04f95570dfe239c2b186f90c5a478467546f98dce4784678447382d2127c239861980121864313862d0df21cb63908d6c8df3269440a8d628c3305ac0048cd71ade1cb4311822913b2359a239c16906f71264251809f02261bfc47388d72ebe16544614169813e05ac08983e106f618cc3138113091611cc035861913aa201c0b48b270a262ca20b4c7210dce228440886f9198233445d2940f0a2e0ee41fe816911151be62888513197e585ca998425199d1a2e64e8513193118662398009164211cc035872102d62d341bd86270916002437386191a0233b46628c29110a4de404e87bd03de29fc04087652fa64fca30cc47300d61c841bd862d00121b9c30c446380d61c8437384628c33122c64f8c1d08c6325a239c71108e60dec089862700121b9c6948d431a8234f461b87210dfe059c2b1873f1a2e) (q (ReplayFast.packedGroup 6 0x16404082b306123944330865f1d6e2d4a02cc0750a2226ec0359509136e019c09082751d661b9c1f8816501020acc1578309064600543a28e5126861974233866309165794ac6808d165e016407591df0eae211c0df85f5235101d64dd8eb308b626eca8480671d6622e2033c9bb136e3acc03a8beb1bce144442f80669bcf148c6be4beb82424ef469a86fb168e027462146fb827e03440004121815a0484714407597d61bec03a85110c8e26ec4db835f10be28b4546813f062613525f5c6fb00ea14444dd89b71d661b9ca84806b10e222b442f8ebb0cc258ac9258b638ac6122c2d8485f840e020498a84751d6e0bdc00e81428df701d428883f38e02160400a83f2864f14447d4880680eb0c9c4dd89b71d66217c03a432796c626ec4db8eb30df60c9c2f64b6393763acc22d9509084b4b443798c97194214aca998424940b122c99b472f967234a4699813507a91bde37392d110e21b1c3778e6d0c1634f2321c6430dce4b44438889b0d8e1bbc420887d10621cbc5f588610ded1cbe3978d1a91731b9c96888710dde325c7368c9c90bf1fdc27692d12c6e14b445c445baa0e542c9684075937638944db8eb325a258dc37880752c96116c6a446fb8c864b4421286c71a521bde3058b388c871c8c36186cd0e42379c37d8b62884b1b9c96888850dee1b1436386ef00ea21ac86a84250ac6217c321414da9024c9c192814d2c06281275dd62719510b961118ecb2dee0e62076c2e501d93ae626387012db6560a260c4c110e134062898d0094d3299c0d98a689d6f1fecb2645a18a2e2bd2087c5a1021d293e5278a3b149a29441078a409d6b290c7228a4c9d6726ec01c4ea985160b62753c6772b5d181e303841a9d4b2fec529851517cd3a7e1b9944e9d371e848928c5e98d7144c6354221844223ac066826c8a8f024c04f808f000e151c48a46db8db6494a74cd8310d1d3a4e12994cb0b713a3e294931a8e8311ec23c874097ff2c345ec809d1731167e2cf8bfe8f932e345cb817d17211a4e34987c892cf259ca41468f8d221a3c06d4e879c6e18a471f4e3d9c7a393a736c84110fa21826aec5192e252fae6a288611a51291e51d8a4f14864f5c5234b09870e5d7a582c51715491fd65828b76822709ec1fe87010986162c39f817f0fea143c1c48112960b38c470e8dfb0ef22b92581cb09160e2c143968b028e5f2cfc6ad8d2d1a7a1cbc6a544818e02130c2c5982f0e7e0c1c34d85f509025f6a5edcbdb031a2faa1b8c19f06e2190496443eb9aba17e41f54e658842494a72dc895108a3b32728c6e7279d359601c8d651a86356c3968d329c8b0efc8134bc98e4a2f22720d127037a027454f4abf82fa2afa626c7230e4a313271ece590c4a304a551d27b007124b606a80d7071224b2161c2c32219265e391872515450e36261958282bb06a40ae899683d3036c2ca838d03d12e4e5c98d829c571ba49174da791422214412884f0bca1b442de84d91c0525fe6d38e4e8bb342cc00342e9898e1762139c27305d225fa714d5b7122e1e8405580ad055a031c00e82729c4337ec28a8e309c331c943908db69c2f32343b98c828e874334126873c8a130efc3b941a7ae2e069c3a141df8352077c0f0873e83c700c40f181110a11383e32e954c9c170b9c8ab4e07af065e249ac4e058b760c026c7c83722724b2a1f5c6c30e4a0fac6d44d85adca346a39dcd670c4e358a30bd12f055d17e62938612889b1bfc344861682a319e438085f902a21cea1f5cd851b42363c22683ea9bef0af45794def8cee37ae2e796489b8f1c7c3918e2a89b74f6426d83bf1b95174625085d09b8758d47044dc1877e55840a34dbd957a2b243968adc8c2f173c32a90cb0c2d36d6adb89ef015536ce9d382b29b4f36ac15e8c8287970fd429583ca9b332bb43328afa940b09cc155479b9c1228146c844d18f3655047034431910a096c9dc884f09a106462ea81910861338e06380c90d3d105620e8ce305650f2e24f83cb08291e6e707952b1c15194e38f965685ef0acc17b82ae8603196418086528b2f515c2cb416b82d61e6a6cbc83b13ad36562de8d9286db07dc0a4836c9b271ba4ac24d83adf2194a6bcc621191135d6380868f2d1535be39187251b3535b639187251b29357639187251b312dc638f8b70885f10bc76380309a9f383c2898e409a4737442898dc682d705ac313862d1c95348616389d29a1b0c7424848d38a32144c469443188621962685c527079a0fd420d4d018a2e2b7267cc661105533be5768e030a2a38da3ccc79915f5187630e8af6886b10d49524c858e4a36b262dcc850eea316a671c47b274d160e2db85831139338606c80c9065527b604e82dc888f111c4f68fea9257173c4954cd7887651525e1c72321ed2e4ebca843689232d3c1cc41b183621242180c301058d0db632a8657012a0db2070c0e122c92d3e06380d504151da63758768965f3c8c78386411e5100d676c80351d492c5622990af211e1aa48534aa997b210945f74a3f857a0b1251ac09d05b1281615e8c6e90c703648d1480385f61a6a3f5c725076d157637582330e9e200c07944f78a5615721eac72113ad0eae1ed83aa86931384bcc84f70fd50bfe3c887030af6218c1a4848108720bfc01681a4876b0f541da49f38de61bc45a949d7823e4b421a3c265068d) (ReplayFast.packedGroup 6 0x163c23e816d07ea232203ac39700e90d6663f8c670e5a31c2193c30d0cdd0c8659a809d19990bfe3558233046a2012176c58d29c50b9ec1b87b685a7245ca6586be859331ac63b42a38956608a072c70902be131cb3540a381ca028a076c1d301d909b632e8924849b12ec29492de83e312ec29484ca80cf172432c86e513fd01663738059111a1c4c361964280b32084260403da90226dc033839100b2019c1c18385070200f44dd8eb303e21a5c136824d027e02fc1648554849b3ff412680590e12056c2f882958dbe0a52126c05900ce0e1401e826d13e61c2c1c0838303e226ec6dc83731d661b9c1269405000e2d6415193c706ba1d44035426d80b2019c1c289bb1b723acc373826d04ef46dc077426d80b2019c1c08385070607c401e89bb1d660e142c5811483e317ccb9593270d7e0c844e8840f0a8d019e4db9481007a26ec02c806704ee5f640f884fd04da082c98e41f193ca539c38180d192da200c248406783e200f44dd8eb301a204fc05f8067264e155434b82c98592419c7fd817b067a21ea164c4d10cca197c2d04067807a07c406889bb1d66019c385855516e21b9c517889b0dee2914432830d0a2e293a068c1f10a220164068808102b6587440689bf0bdd0846b759133295107c6a408211007a26ec02c8eb303e2539c4f282d305920c9417342d39006124434d42c9a8361c0c2f683272e560e2c370832105920d64278866283e3084401e89bb1d660b4c99381f105cf0bfc48d42d38422217a033c06700b108464dd80590422520413bd4e70e0609dcb95826d0bea3ff213bd011019a0c14006835113ee17c419a88aa84db17b4b9585ac8423520402c803d13763acc03380d11ffa07c61848db90dce21c4968852310fa190a0d4c1430331034602c96eb02b644cc985973504da0cdc2f880cd1155019e2f6972b264e16b201ec9b72902019c1c88059137609dc2888067070a0ea409f81f10d2e0dcc75985db049a034413a82ab0c8e001c8fa89f11f423fec0008fdd1f9a3f940ba82e7007a1e7c3a88a6e81a336e4373870f148a29544388517115a02d49a7952f00d5019e033948104ee26ec02c873304221b7413b8eb300b214441088587122e26ec399972306121d1413a8db90d2e04fc2ed86e709ee21c444d887d10ca29a410081a901a23944268851705a630445378af5041e2aba169ce510eae0df2068c13f01a21bec7ee8fb11f9a3fec169803d05da1e7c3a8839a94d30c7418497370b72058424588990d663a723a2cdb90def1b9c5228a551136145c43280b5149e1d5c37b421180b2510c02c8715027e09dc28889bb1d6629a413a82b30c8e0aac3a285ed0be6001cb9a840f13e2154c0008fe51fba3fd47d88fcd1fd203941084a6984ee016438a89bb0e663acc3738db9148a295444d851710ca02d4527835d14d201ac18687568fd3171451f47338a22510c0f8427780ce14ac13b45ad8dc21b6458541f1a9024c9c27e84ab2b5e07c48e4427784ee245c4dd8eb30b0e5c8c3314587840e4cdc2f9840f0242018a13bc27700b2161c1c2941b0b5a0e622c3c2770a7e3acc22d82ff8e660aca13bc9bb00b2161c91b9481070a1c5409f82ff29ce1c0c394896d0e86077c06383050156416c4f88fdb1fc63f2c7f38faf1fa209dc3f4458793762cbc6dc824d1d665204749905b0b0d2cbe38a8eb31376217c48dc2ab0c8e1d14331485f9d66116a1d4c20702290516bf39339268a0ea40a247578cc23942397c58f0b4a5634bf346f786ba01aa321c6f30c86580236ec70329ce0bec4b64663827e42248328f951fee0b4c4f845efae6a17ba321ce390cde397a2fac3850e06539c17d9011064a5bc45d545a5897614a4384815b2cd506260c482a88b1736e437381eb0a464b4437996011c725a0c72f45878a46300496844ed8b16506a243c7452e220d420c4c189073103bea0b942301dd119e52285170a26604c43d445b8a46295205ac0b514a110565d2818d174106ce39187251a31016602c89b7036606fec0a8c98836726dc02c8eb30e161b9c0df89bb034206cc3438b0117822e7409a872107aa14443ca93bd178e1984502924a836706fc4dd805903423acc1ae836100d629c420a8513011a4ef465481b32902328220ac35d06c229c4a84845b277a22e20dfc0591d6652044dd84150d0e2f0436e8721031a02349de8bc7037e148a20ac9bb00b20d740358721290232843798eb3031a02340df835d06c229c47598523277a32a216dcea905b506fe28881be864f13f495f85f284c7027461241bfa90212ac91b85ed09fa471435b86d903e21a844978015037d07c62558485090e1f2c10395d8837f161c48d414d83e207b48a6412188ea26fa075c2511959034e1938776811b606c5dd40758d7a16e43f782090291019e1ed970d261901660a689b713763acc090806700b232943088d35011a4b446a28b47026a047a02cc0590a2226dc03389bb1d660fc404082b3061201d4b28894f05ee0074013802b01a626fc98a8395253e2dc41e886651ca101d615785a50829016602c89b7024226ec759872f011a4b4403a84ed2c6e171c13140759d6626ec09089b700b2019c397808d0dce190c03a808105660c2437b9343091a2cfa046c7211cee310404e8b4480eb044c2404059936e019c4dd8eb32a1201ac03a851107e2))) (q (ReplayFast.packedGroup 6 0x1b745418a57147a29d45158727061a08cc04e87bf05b91b76522851708b5142601194430a11185e11c947b1b260ee436995ef0ff9162657583a314d514b61848fb48a1300f40118009024204fc2848b570a5a0d7c4a48ae70002148c12994cb0a2216e2296ccd314fa33fc28b85228a13008c090813f05d60024373852b09960d7c232850915de19d45648a6f157a08e473c8e448a130024373871f0e9e213428444659f6a0ff434680f1063a173c23295588a1314b42848a5d156e241455c452d958a297c4828ac28a130efc722947b14cd132e004831519ba2a1c66683bf0a2e016218ac0090dce1c7c29188a10e9e1e34426831514ea29dc722814714fe0f9e2dd868c862b145c0c0817b184632fcaf18b2685d7008ca218023007a3a8c004812100c2295438f86e7148a116c28b85110e9e213425582eb07fa1622175c6e703c60d7475a41e3947a29fca708a56832f28e456486e515a1048629a87090c961be42b89311079a04ec01580250222078c327857f079100a61928fb4804700a437b803d004601dc31681a0804700a404f86f7007a048403183452ea211e404082af05661be4011412180521bdc01e8063040e0bac29f803480c734244b9403581024c5409093f880531bdc01e803500c6065c01481a1068a122c03b92d70c960ee41f384cb06ba2f1c18a8bc08997205403543e7868a192c200861b125500a6031803d005201deb038c9e8053018c0cb8035007a4ef4014835d09962ed45c48bb70e3e57ca014d3bd1932325c65483bf0a5a081c373871f0a4622843a78617104a21341fe85e121ee1b4457f84d9024a064c0cc81552aa61e8403b8f5d07ce186c01441978d0e018e37b803d00c6065c1a297510916158c96b864b15620ee436e8d670a1235aa36ec6e70dba1c542848c47169634e44398d548a131b9c37885088e2b310c6a8823917851b76373950b084a14246188ccd166a21cc67445098e3e1cc49a1844f86e60c2438a4425966233246168d110e3e503a0cbc035098a018e37b803d032e1b9c2128d67187a2d040318d2e884b065c9de86f7032e10943a886e70a12113c6a445098dee065c21287510a1234e45a586dd188d1d466a28d35168e310c36ec3bf026a08e4ad0947a884b1bdc01e81970dce10946b38c2719862cac031c09d1ffa14fc48b8e7700c510960cb93bd0dba10940cb86e72a163374666886f0a22185c3cf80628dbb10940cb85098dce113e38f85230a22018e1038ffd01020c240318475268626fc24592fa884b1bdc0cb8035185a33645988cc9013a4ef4688871f0dba079e040848b2ec1065e0f3803d2d5e065c1af8a9715161424546419783ce00f401a9509032e005421283f38a22201a0f3c0350b9e1bdc4b9803d2d5e04fc0f3835f15162a3451683bf026a016428883fd2c921c1473d8fef089e19743d7875b1ca1079e01e8035032e1a248f14197ad5e3aec3a8871f0a2216043828a7714ea28ac52b83bf013a079c32383fd1f16122c227958b07cd00d601a8687007a0fcc29b8e93032e0d745c48bb5177a1fe658087b784721df604e8f76832f00d434383f30dee06849de97510ac614dc10381970efa0c0e38f96f4832f065c373839906e60c0c3988fb917611d5e3668dc087e700d401e86e707e60d745c48bb7176a2efc5de82391d0a39121f9c6f7006a0fcc288803d03421a1c10386e70c2e1e7c3be83990eae0c0c7dc8ba68f3f1c7c39180d319d11df618486e7140a4d0a3abc20707320c0c3bb8fb917522e847228b9e8c2f144410385d98aee16ca1f9d5cf0e26223434386e710e214fc7464197a5ae58da01ac6f7007a0fcc01a851102b2081cba88081032e140427c861705ed056696b85111d761c7c0ac85d9153106b699c934500a60ee40d696dc8bb31c7cb5786e72d36192c55882f30df215c42bf81250772158c09d8891004a0dcc1e4831d073207ac393881f0f1e28cc5338e4115990566373818106be05ec5908c1d2b52325a01ac3f304ea14d474985d902ca081c040819708ea05643258ab1226e00d48198f9524ba413a2ecc523090b4b5c75d43f3807a121428882eb2d5e0fcc2c08a8d0dce3aec38f8a951c8a2a2a2c0c35f0a2e3262242c2eb0a561d443ab877d040208242c0928323c624bc24285d88efb16042db4757893612b4497928285d7081c040853f05d51d462918eba80f701ec19182b28bb359dcaac8eb902c50bae0318475032e050c4df801d0032543c0f284ff082e226418e82eb0e290ab62ec82ac8e8b0c8c18e801501b51cce017802d003e22c237bcea30ded1bee49d835d13111bde1e38687aa321a1c1b08a708b37122c2cd42ed82b20bb223fc7210ef9084e23f82128dcb1c8c42e41c7838e163a360c6230d8100a601489b483cf1bac0f3459b8ac6166a36ec6eb0ff10bf606c82fc8b3b158c2ce46a781921a9a331c2030731167e380968a854f1c2c004803902a23af42cf86890b9e0a9a321c6792b5d17d698d8be48bdf2fd4605817d17a9042e44688930216162a2d6ce2d1c8e05f46ea45a18dce22342c5872d19820efc0e244c1898233222c5c2511955161e6128c210e5a308a2a3c725128d13de186834089e32fa43968bfc89970d745e3449199a2124453d44c199e21cb466c44918a2e21ba1cdc1ef03790df666283bf19a905b625d870902b6) (q (ReplayFast.packedGroup 6 0xb66373874f1b26445436985bd067e1a1469842c9829a03bc28886e714ba2a2c3a7823908ca21349ad8ab681db03bc076826b029a144438f86e710e221f416482d91ffa0abc323830904ca19bc5a387b718850b66164871f0dce1d3c426911501de09ac28880b705b20c5c61f894d07cf071ca7443178e3e168216cc71f09210b26076826b029a03bc288835f0e3e0b2432382d908ca296216cc2390f6e364c1f38a2c85931c7c373874f109a21c443e88a11022162424689b302fa588432e8a6714662ba411c961700b6364c21082b50b76196a076c26b029a03bc28880b7004603b46e882c91a5a27340e792f30b1e056c2b183e90906074418b80db137a373a076c02304ea1dbc135814d06be1c7c373874f109a0b6420e8c7b187603b431a8c7881db1b9c38f887110fa22843c6889b216e1994b10881f0d82548caa28e51089203b40de441d847210741a042d986be1b9c56c961b14c608e4a7c83410a5a2b52135c14d01de02dc38f86e704d6146416c8cc914ea3ff418493431ca2122c332979719890b6613586e70e3e21c443e851105b21b9c38f887110fa3ff4184831d0cde25ec25d86171a0656f4bcb84bf1145185e38f86e70b431d3c42684f39d9e404a20ec3091ff90b6628c8a571506150c246817d00d6588432e8deb14fd09ae01186e70e3e1c9c3df88a10f1a144413a8cc10ede3094678809d0a8601ac0f38a7b01023ff418493431ca20b64245865d0cca0ad467682af0b9e097c20e865b0c0a4dca0f3c18102f606f20a6c02301de05340f383251ba614647fe8abc83cf053401180ef03ce0c94288826b0a323ff4265ca6f147211c611c809d0c8e3dda135c32506be3ff456e41e7864a33d428c8ffd150d05360f386f10e3e0c940778511016e09d4373889b114222141af88550f1a213c27984cb1ffa0acc15588c11452296445f88bd00f2093c12e84bb0e1200a413581ad14ce296c3c38a610b7a1b042d58603033e449c238866d029a40b2279c1e706be008c19284cb1ffa298a265c71f0dce221442787270faa03bc28880b703ce124611c947b1b260ee43698995067d079e0778491064a03bc28c81e71ffa295a0f3c1e701dd12460118c2503cf0c94288864709220aaa077c0ef0c4618b4004803903ce132c69a803915e24fd45f844cb99924fd466241e781de188c3168009016e00f40f3841315e201ec5a38c43015614ec3404413801200e4279806283cf00e400480b7007a079c0318289303d079e19293f50d7e0aac1598db5185242cc209905a81df148c07781e718ce07b611c93b483cf148c01e802301de09d426593b50472324463f8b1f12aa255c0f381ed18b6210443e866f02fa5e9c70544cb864a4ed411c835f1ffa29ba164c35f156503be05b80230a4633d46668b3501de34440f381eb03de2a1c16487230d8633a40e2c713038a0d661dc8bf885934b443a6950a83cf1b9cb418ecd0d86443a077d6f525a21bcca8580291a0d02de011803d016e03bc0f382c90e2200246b5871f00121b9c438888d1ace34bc6ab955b2d06358c0f580358a6200d2164c1e7004600f41ac8b6b007a0d640f38023059203bc05b870b010232dc28886e70e3e1c9c442878f0ea6241c62f846503d637d42d08513099637322d0cdf9107e5882265c51314322d9a1acc35903ce00f42918b791bfa04d46cb435983ce00f42918cfe83cf03bc01e81e706b21c4431680091afa34d4373871f110a2284663884f104a0efcab544258b7a391409a875686b303bc1ac851103ce1c2c01180b70dce185c442884f084a2d641e88d4f04721194a7c8b52884b008c05b81e706b203bc30b85a106121b9c442884f084a348c2658e511a5219946e2863584ca0aba212c6e7110a1d4c4278275084a1b743378c6d0c6a2d6a36ec76f18d218d611c83408c2f1c2c38f86cb0d9e2d641e882392c5e178c09295a28b433ff405b44cb8a22144c6968c5d08ca08e49ad8dce884b1b9c28983bf1c8a051ca3d85bb18761a3463c435983ce008c1ac437d877e01621acd3b50a4608e41ac41e781de02dc01e86e706fa607c3168cd919920efc0f3842486fb03bc01180b705d6148c38f84c10dce21c443e8ffd061255349a1866509165e5c4ea42eb99ea33743968ccc81df2bc405bc023007a0bac00480ef016e157c2d040b78e16008c1be80ef05d60024373835f1b7a1c7c29188850a22155405b875308ca02fc3328e45157d0df607782eb0012008c01e870b09960df42d0c35f0a462b9a265c32505560b4c5178491a196001a1bec0ef05d60024011835f0a4636f2077c2eb0012008c01e80ef06fa33ac65b8cff19f629f46618b2b03de396ca0b437d89960baa077c02305d6002401e86e700520df465b8cff01de1c7c8db437d85d600a4011800901d603bc4f9887b0c6a146424840eb8dce22342d080ea85d700f41be806305d50df601e837d05d600e4279d31f0cee1c2c1af8b1086fb0c9417580390d7e4c7c33b867d027e00f4b5787650556188c20790b318520df412a84f285d7008c75d83f10a45008e17582070046185c35ac3450a6e1ad4325461785d60ea401145098a46574c9da42af81020aba175c023007a0bac284944300c200243738a550e3e1b741ae835f1476290c11c874f21ee445442683bf0c2e291236ec0610012048452a871f0dce) (ReplayFast.packedGroup 6 0x197465887250eea409c925885701020ee424588870c0106b63798b290a221b9c6588725103239144509027057633443c683b909662fe42728cdf024a067c0dd40ed842603ac288803700461b9c155870329ce197407685130a320d640d68ab714ba2a7c1bec5bd06ab08e41aa41ad86fa12340be924b10fa1c944cb884b035a2a821bec5891556213ca764359950629d42a38a7281db008c01b872901da204c11c835f134a0d1c55243558e4a364a076c023006e03ac1558703070a3434a0d8a7b184a03b44b7859509760c8c5128ef50306094c07d87e285570aac157851914b208e45448a95068f1c946ca42af8556146453842abac363272109c3251ffa0c9401b8023083a03ac288803704260aac28c864702a20ab6373835511361c9c3ef87bf0faa29645168a8900d22a5a155c2130046586a109c0eb006e084c28c88c5050201fc34c421380460c942888037184a25bc140807f0c8e0ab2075c037007a03ac01c80090c5a05440e286ff0d1205fc49f873d09060e243a28ffd12e5071631683e481d700dc10982ab038a03ac9da8239055e0d6461a42af84be4ed411c86ff0dce0abc1328c330e4a21c47368c4281d700dc10981c504be0aac01186e701d61b0c4388347192e0d660ad8385120507161558213006e008c1ac837d0dce4ed411c81c518c63184aad888d04a231220e2d3b504721cb4237941b0ac612fc39286c3189a071462544bf8dce4b440b386f3190d11be9da823908de1c94619446fa5a21bcc61f437d8dce03ac36186ef0de621c46628e6d1a0503ae38992d108de0ee40758bf90eed0aae1098023007a0aac31a837c85570d64155802303da31ec63c87c7189d0df648f93b486b32bc410942ab8046084c01b8cc106b233b4155825f864a097a1acc37d09be3344391864506b2337a248c385073f00343464213842600dc0118491073e12fca0d856309961b9c9da823906be29ac52d852d8e4a059a248c213006e1b9c1928491097e0e14a0d83990ac607ac21186c32af5132e9da835f0472297225fd3b504725a7a248c325042600dc011961b083b0e14a0d839903b60f9e4f7820a873f4ed411c8812842700dc0118213062e0aac1f387250d861c4c44a8845073e32aa1f3c023006e0aac373887110820d1c53a8b25192e21b489543478dfe39b44bd834719490aae4b78cf105560d1c45c43178dce0c5c1f3941b29ce158c32e841d0216108c22181ef14e9042e37387250d8632e4085871288871b9c96881670de6340a20ec6e716622cb4085955a87cf1b9cae7871325a2223444a8725108a162c1cfcb2314e607bc7668cb8862f33c4676855b05571c946584213806e0c94109825f89d62c2433f88b30d760e2400a89d08427008c01b86e704be084c15586c30de6573c4388a7f165a506c420883c85574b4439082a582a201aa109c325006e008c6608b2912de309404e82a5070a1c0ca0d94e70716087465883990e86084c32e806b04a6229c15e8f7f1efa110cabc42a58046327212fc3250dce03b412f8385283608741cc85632a125a8212fd5cf01d61c4a0d5cb270e5a2c92076ccc1165233446768a7b0b7a1e2201bc03d01da06ac0048d6b03561c4401b40b780121cea03dca7d0a3233aa01bc71f03560024011803d01da02dc26686e704be22840318d671022059403d80810a7602ac15983091a5e355c61e8b41091a585c04e940f06820e7c01b8ea084bf06ac004803d01da2e520d5c023007a03b405b825f1c660a94288851915ce12ec23e81ab015a00f46ec8e3315e2395424686e705560c249a18e751ad64e9c23c92f28557284c6b59791038e4d142d242a5807a33fc6ec8e330dce0d7c57382a51caa12346b58dad0e4a272c8f042a5990a4b443798d6b0052392a12fc03d01da097c4e780231b9a1bc438f80b725a2146469783e71569097e12f86f10e3e008c01e80ed0dce0a9443892d110fa0aac7fe82af061209946b3866f1aad0aae28884652d5d0a9612f803d01da0c940148ffd2d5d097e12f86f10e3e008c01e80ed016e1b9c43892d110fa22b415282ab062e1234b108a0707ce358a18bca0b07ce359a135ccfb04d633da155c71f0de24b4415285111c5a38bca91954506e6158cba18d56854b17dc28c8adf15c609ae246962084bf0c9401e80ed15e20b4c15590cb000e03be613835f14c903b6077871101d9053628884bb27d2164c08d892a81db03bc05b8023029a03b4152825f1ba6146455e8ffd02d25e5c23c93a684bf0a940a680ed004603bc05b86e704d63ff41578309122e099412f8605062e311c3db8b4a862f344467a8ce9091a20e2135c51104d614642658a86854b03b41528ccd1bbe16f463382391b261c946c442a5862e03bc15280ed0046144405b8321083a112639184bb08fa02b4224895918ea4d140e38c46889308e4b0a441d963e08e474243218dce0c8450d83e71ae50c863a7884d204e4d6c1dc8239268a311c3a681ff0b490c5e15280ed016e1b9c68384bb08fa0b2661880ad064239dc2d042a5829a03b401180ef04d614645438af915de12342de8a3914de08e404e8d931cde532c740426b8c7633d2076c26b029a1c7c01180b706be03b416482a5055e099412f8c350c0a59bc25d870507fa05a469984bf0b2d0a9638f86e711360b6485b823918c6318461a82a525e5))))) (q (q (q (ReplayFast.packedGroup 6 0xd747758c1d276621f419341e383c61c945d941e38342087c0ec86ff011a18b4396848d0dce1d3c438924b109a39b432e851103c61dccb3683b9044e08e45c44227a9d2326210fc08d091a18b4373871f0a461d3c438924b0a22213443e865d0cc2078c1ae83271839078e5c4862d0e5a078ca3d8ecf176d078e3438c9900d612ec1fe93e91256173cac08155043e0ce20bfc0bd000e05fc37f8b090cfe22cc1c4801513a21aec44f83fb0d2623bca26417f800e05fc6f7803882ff02f40ec86f1015a008c0468007007a1cb40bf85110c8e078c1ae8eeb16421df460e41e397121fe43438919193212ec1fe93e908fa186c0aa895c822722b443e829b2c4103ae2de884d10b2558c9ad40ad992e0d745da4007817a008c01e86e701d60a9c00394e70cba02b41ae835f0226078c3928e8504722e2a0f1c74f10e2213443e87c9074617ba089d4e7070a1b9c33c838b0e1a226c43284ed0426291c52040ada9ce19741c282a70dce02b408985110e1e14640f183590c8e089c3928e77183e2c8c04e8caa844f1b9c3a78871109a12fc12f896502d9078ea7383850cf20e2ca84874f109a084c0f14113a9ce19741c28113043a1a441098316822701aca8486a525a21bccbe940ad8d56044c5d28ced184a330459488490de616f404e88552276062a003c0bd004603ac01e82a70d0e001c1ae8bb5171208e420e93b4800f03ac01180bd011a1a1c01e82a70dce325c3968c990e0212ec23e826f015a089c0d085f9091a1ddc92593430cba0c2439e8fb91d96001c5c34227802a31520eac15b25e6163c25d83f507f211f4327821329d2075481081c68427089cb7541898a461ec49da40eb81d602f4011803d0dce0624004821306ba142428882610a260a4442788850e3e1bec0b68be8852307dc5f083a3171d0986373811317fa213ca7742138012084c38783030012084c28886e70e9e213412f81f78b1e12ec0ad81f707ea11f439780cb070604320fbc70902b605b414a81f684bf27542c394e10829084e0bf85232c79062605e81890e3e07665e3835d1951062601180bd2c6e06240bf80eb03b20d745da841d1711076605e8023011a1b9cb1b818902fe144c64c94e90772409c65041898c4618da0bfc5230a125bd496840eb817a008c01e86e701d6002452a871f0a461d3c42681130a32078c1ae8a3b07462932089c6ab26b6042e5fa835d19d903ae34380bd806e02f4584803d01d6097c0858113001209941c294e713ca055c0c4865d0d120c2419184891ca2282c06d4113806e02f4089810b806e02f44f4817e817b008c01e80eb006e042c0ec8af1017a13b46b640bd807a539c32e89e528360e1400486e70e9e21c442c887d0b5a1bcc05e830906460c743578a0b0b2902f632e81890732093c13090cb08ee080c30180bd2f8d076601e80eb0046042c01b81d915e2355c28982130e4a35b42fc8d8c84271b9c45089071a5e30f45a08d67102212347678ebe83b300f40758ca303b202dc96887251a390766578810b804600f407580370dce05fc004838529ce1974085807b09da5f646b681d910e221f42fb835f156a05f457141d9864a0f9c1cc410b806e05fca73865d2836158c0048023007a03ac37381d90bee042c0a8835f15c614b4553410b9986042c22141d9806e506c2b18385004600f40758325043a0e6424481eb124617da0bfc0eb007a5aba0a8c35f156903b62b1817e81d700dc07689e901d50536132839e81d700dc07680eb02273ff4040827b03b21d12075c023006e03ac076825f022600e4316814d0aa9044e07580ed006e008c12f81130a22191cb0d85192a660c7c15641138a2210a408983b9063e1dcc03540ed806e00f407680390c5a05441f240ed81d6144401b8023007a084c076837d0a26020415484f305220fac11c82d887d7506c4a284ca85b33a1416c4291a9ce19744f2941b070a0fac11c829129da216c3a9817d08de321a148c94118a6315c24681cf18be22a414843eb8dce4ecc43e817d07d61c9419787271b2643dc3ea85bd07720cfc26f8e0087d736bc2de83eb1b2513ce15480ed09e6151e61a823905b21c9468a44f386fa0aa4075851301da008c20e8c3329da213c61b84f3187d10763738239083a1c9419787271b2643dc3ea85bd07720cfc4a784df824a3a3a20ecd851a3e2cdc25d85bd013a11f46c980ad1cdd0aa6076803701d60df428982130a220aa41c2941b29ce197420e89650997073c0ad81d10b29107637384bf10e21c9420e44bf90ae21f40be8d0308df1bcc2de8603049e5baa154c02301da00dc075837d0102144c1098425184233144b28cc9197e1474380983503b212ec035847d1aea18343a28339043e0aa2212cc1d0a261b9c20e8725084a27545968d03091a3b3ca0744258dce1c948138ecf0d15107665a8cad0bf21ddc2d0437d81da084c0758037004606b420e8c5d1b9e0df46c0441d804603ac109803701da06b420e85110dce11bc63c8b19189e1bcc392832f0576109481384b325ea31a2237c03729ce1974a0d8563070a03ac28880230dce08e438793b308de1c946c990f70da216f41dc83bf16d237b49a284691c2511be43e88571b42367c35785bd0c060c241278188883b008c1a3cc3b047235641a38d1a835b14443738cf1184a33b46608b290de616f404e81ad29ce) (q (ReplayFast.packedGroup 6 0x83401186d31b2508361a297510916158c359844f21e5008e00382290dce008c943417f81a600d4003822902fe06b659c8d33186a34540c5c81d290505fe00380e902b34fd412240e981a600d4003822907c234c468a86f30b7a4d6c1ce8849024a05fc01140d3806a325a031c3b91d1d00d6069862d01d200e4003815900c655fc1f280350315056601c824508264fd43b340e981a6188c01c8007048a03a40ac96cd00c6062e0408deb2ec20a2423d82a682b34fd465040e99d465b340318035840e0a2401a40d384d6097c003824501a603a40ac818b000e08a4b368015010206b422682911ac906b611493b50a221b9c1a3872d035a1c946c990f70e9e16f41dc91151a82276c98d41ad9a2e1c0425d847d2485062e0038229276a59b41af8a97089a0aaa0acd3bd000e08a4751835d06be1b9c4b997870a22056454440e981a60d741af8ebb035a35843968d49000e08a49da84bb08fa020428895b7188e092c921809d041a08543828d73064216f47358e71031603a48ef82e3251106b61ae835f000e08a43738ea31afa5e1c2888d2702b31c94197874f21ee364c88a83b9077e16f415640d381a6001c0ac8687011a07643968c990e0212ec23e875882b3034c0ac800704520a94b3693b500d60abc226842503590a960698159000e08a4b3682a482b3001c37382eb1d7612ec23e92430e0a0b2468340d3800e091475182d901a6001c11493b502b24ef42624159a77a0562069c00704524ed406990f7077e326216cc00704523aecadb8c31013a0b641a2848b1356605a16cc22919ba484c1df8e7321ed09ae38f800704521b9c135835f06ba4ed487b8d930e9e14441dc83bf0da616f488a82ad867e049427482a9951a23c46a042a7806a080c258426b8e3e001c11490f7077e3b3c64c425f84be09ac01c425f9642097c00382a706be0d745a58a2d160223ec0408701097660d423e90f108110a9e1af8b4b054e4ef451642a796761cb459f425f800e08a412f80392cda2d1214dd66d00d5097e12f826b8c5a188c318826b1601097e38f829b000e08a487b8d93077216f412f8b428537001c11495f116750a4625d8d0b306a1c14878847d006109ae5a193f5168d098621091d284bf24ac29384e7043211ac02893f90491089e38f8c84843f097489441c7838e192a0f1c99b0229075619d8d92835702740f3417f8dae12ccbac40bd813a53aa011cb39026a34a2003c007007a02f40bf802303560d740ea8cb3007a0d746618ceb19f6123403080090dce1c94128924b10fa1974a738cff0a4609ac38d8cb683ab008c01e817f000e02f40d5835d19862cac613809d00c200243738cb30e4a1c9c3df82db056a0af4035821d276e33fc291851103ee32da0d5c007007a02f40bf806100462fcc5e981d5180612345e480090dce492c0d5865d29ce301a0eac0bd007a001c493817f00c2008c0ea871f0e46301c24b8bec83ab249c0d58c07070a539c474821d09d62354b7591330d4d06ae5f980090e521bc40c68bdf0e3607520bfc007017a00f403b4007817a008c373800702fe002410f835d06c206ac148887110fa097c0f18a751992089c29193b5199a0a2c70794e6844f144c113425f817a008c0bf821f06ba06ac003829106c200f400486e704c2097a148c71f0e4a1c8403597e1197909be3928a7284c30024373887110fa098438d84c1064e161a130ca57064e2a0a12fcb2919e21aac612830d013a062c3658340835702f410f836106ba008c0bf8009000e13ac181818903561c3c0f18a75031a089e38d8cbe835705fc00480bd043e0d7400384eb0606089c373874f109a0d840c4851104be191c38d80bd043e0d740bf8009004600f40d5858705fe1df212fca572bbe37bc0354227817a087c1ae817f0046001c2758009060600f43738b290d563094b36805b0cd601aa10fc21f017a008c0bf8007007a089c12f8b9f171a2f5c1af823914860984bc3425f807a008c05e800702fe087c11380090dce097c137829b05220a9ca7386890e190a9e01e8023017a001c0bf821f044e097c13786e700120a6c1488725054e1444587844909e10a9e9da823918a10a46004872d0e0e1b9c43882a70a220a42153c87d10824ed4284823910c22e5a14dcbb1175a539c246865d0d121c34925426f80121b9c52a94e70cba1a24386887110fa05f4657425f80121cb4373871f0a4621c445085110a3221f4408826f04be0a46148871b171d0a4637388a1102221c443e874f109a445439682392cde51ec6c983b90b761b4c19f81250bea05f432e84e90dce2c0c5f196172872016a137c71f0dce28ec51e8a51144e150c11c805b02fa585ca9782b50cba1084a2c422780121b9c3558bd1174a59b41af8bf71492089cbf08bfc844f1c7c3a78d9321ee445436983b9077e0cfc26f8bdc843f05fc00384eb017a008c004803d043e089c5cf835f0a12290c130c5130e362f3a113c0bd000e05fc00484eb044e2e6c5d8966f1bde3052113c17f001200f401180bd000e13ac10f85230a32089c38d8023017a001c0bf8009007a13ac10f872d0a461464113825f0a222e3c2388b0284bf1c6c5d04227947628f4b378def2a5d087e37386ab17222f445fe8b070e3e016cb3682b5276e2fda0f1ccc106ba2f420bfc0bd0046001c01e817f034218b4056808d03c6) (ReplayFast.packedGroup 6 0x144448793390132176c029802b04964d1c00341cd84ca572a0c4d61300d504a693380990012176c0038229039a57dc377824b005604ec2f3932e8133176c04c8129048a05fe22b8006825302640948511021f081c2d9933702b6073c62f920503b903b61c284eb0716084a04cc099063e176c00486e9021e14443848189045a3674442884f01da03a42a8811505fe07fc101966d26b601ac4ea83fd19ad03a6374889b106205fc456870f06ba0bac5ed833d2cda43dc6c984d30b761b445f180e917b903b6076835d05c508b60ad94e7070a44ccb7597412aee5f2a0c4c15b0e121c3c28885db048a001c00486e909861eacbe5856307d2062438f86531122221432e8373109e216cb759735049e51d42d5825706ba0bac1168b8f026a2bf212bc1c313a908b61ae82eb28f659bc2698be28313144426197cb07d2056c38487ab0b1a0c2c27686e9022a070c1018b53116e0e0498596eb25b2093cbd185ab16e25dfa087c0990bb6091400380090312539c1c289e509da44ccb7597d92de22774344820300da043c1cc41d1847206ea028c0510495026e0e7822c81330c7c094851101321ca4190870902b6073c0e8962f0e9a02040ff966b01ca036c08b89bf07f2001c461841681330c8428886e902b6073c0e880990b2a506a04cc1cf043e0b1c0ad87090a2209d40b2870b0e9a2d646ce8739010258bc0f581ff1142049474d966b0f1a06f4ba08117036e026c04c83950fc647cc12b43218a2208ee0ad81cf09865f2c50b81d10e9a120c2ac41298012148c18f827502ca00240e78129045b0e14a0d859504062892094d3b5064233744c3898518620d8c59a8cbd00b208ec11687d90e4a0ef43a4812913ad0c869da81ed06420cf408f8c70864307b40fd8c70863f176c084431784720c0eb09969d03750bae2ed835d03761aac11c8513171d06ee37481ba85c733d42898cdc831314240c442d9893e115405c8421012e019447681bc859315c499e813b00560afe12582ae843f0cd410f4109a4ce12ec294815b0e12001c08492428577128488842afa4ce001a156c4c70ce10aae230836106ba29fa154c70904520f2c4648e06816b02d41b0835f17590926013801904910a2647b835f131109f606a80d70d4109b64b7851312d107ee96893b5067a20ea0eac71f0e4a07ec73c41d38b9e10ecb2441c59a0237ca0ddc74f2c16364a0d6c87b0a2e146466840d39aba2c146c5402381a618b401185db035a06844b983d9038906b60698623004600e498787610c6d03b65f4851317f9034e011926703a6034c0ea81650dd21a2c6c28725065e22143a7884f222a1a2c1ae85db01da144c61b823928f64d6c1dc82a881db2cfc69e891f0359034e0dd81d30dd209b40d980ed01a64ed4968874f0d8a1b1c364882304fa06cc37488a1106a1c9c3f2806b1642257c4ad8c951932326c6528c9d06e211a4162854b249639442b382bf05165df2069c0d304da00540d986e9276a4b443a7882304fa146cae740ed81a609b40d986e9276a4b443a7882301da09f611c833d0f4d03b63638b21192a573c64d80ed08d109b606981d50a62184a069c0d319522d2c6938d490e4a04d44eb41d583a6008c0ea926707e10756011926703aa06cc14441d581a63aec0ea852125a21b1c379827d075e2a520eac0d31d760a8401141d38046034c0ea81d308ae0ed42c088cd04d9074e069802303a6115c24241d383a606cc011845705134b44363827d151a29c43058a2c84fb0d7c59080f3193109b61f98eba83ab008c22b802327fe034c0d78eba83a7034c136802303a6115c01141d39d7615ec7d484a704fa0a0424041bf83aa0aea069c0d30377499c01141598e3e228441a87270fca1e3c43888ad033e11a4038836f0a9e06ec0e9837501c1034e14480d302b206fc289808c82b3505c446871f2ec9034e14485230dd21c7c0ac88a1106a2094442884f0e4e1f540bf88410b0209d40698d850d1651ec11c82ef07724d6c26982a8854f067c9e042898a461604011871f0dd21c9c3ea845714e22a345448a59145a0cbc11c81ad826a0cfa0cac27f26b105661538289054e008c0ac85230a224d1a0acc1ad02b2148c0ca86110d1610841558cf918810aae37885430472356ca5b8d42835b008c21981ad032b148c28883f10ce61ed4040855303290a9e0118523054b1444148c5772ac909b699a802282b3008c136868702b20a2638f808d0de20634011870b25a214449a38795050b0d7464c4159894a056410393370cba16d4288982884db4c3c01141adafce06b4288959a84d73de42ff8f8c84bf1ba411c90c4842b12e43a541af9aea13d20d6c4bd08660a14be183b9005638142f0417f8dd221c49d98777047231320acc4a5075a4f7c2c886bd0f0610b444f40e9af9209b48e940d3962630ec61b8c390a261d7c9e081af2675008e2ed8022806b14d41a4402381a600d4011862d0c4618c469a8039000e05645ea835f0ece2ada011c02301a600d40748007045234b44c78d35015a0f84bc38513010234a4148854707c103a60698035000e08a4b368d3301d24fd405640e9815a1d9c1f04023804618b401a8d350c62188c01c8d3127ea2ed2011c0d3006a001c11481ad02fe034c01a800701d234d40118d39041b2c2488697e880470f8400382290e3e1bc4bb2887d115a))) (q (ReplayFast.packedGroup 6 0x46400b822529ce0e14a0d97d90d121a3c51280f502064d4c31e8d6f04ba1c240c880a508b20434464815f09f252b41a84225805e046400b93531392371c112863d04b90b1e374811f1b4e5ffc1df8dda84bb1ba44508825039e136c163861d0c4233ba112c9c904ba371c31e86e90bb6073c43888ad058e05ac164837307022db432e8224859318f41cc8a25063a089434f847b0af90b1e374874f222a075c4508825023e093c9ec9503047228ba12ec9c922022d3c31e869f044b371c37485db039e089412e88a10e9e10840b5823b106a44540eb953b159e31cc157c239051909766e386e90e9e44544508835104a093c0e781d7044a12d49ec842123a61e620edc16103b65d04992402fa6a600bc08c825d261e0c94157838b057f202440b42af828a0c9414480e58a4e12ec1cc80e503b62872144c3810706205a12ec02f0232005c12e426f9c762bcc733953522562dfa12ed2671c32051409e825d04db1c0c068d4e7070a2794068425d8bb61ba41bf8871113621f4456886504ba0dcc5b68e671cd239846f2816b0b7e1dcc3e1883684bb149c25d870901ca031406b81610962142c1fa8a150219039629384bb01ca00820a2c5270289088e6498e671cd21474730402fa4ce00ba0ebccf318fa08e43ee40d598fa29b40f78b1c805f0464111826d070600bc192978f03ae5d041a7973504ba432c6c18733172500be1c1826f2fb2035c06a869f044a10dc01785d51a4109be1c18161120509b61118247070a12ec384852701ca59ac1a1890f0c19088e1118383048d088e25e824707021c2421a822301b6176ca74807f07225e6c1594269b04e38aa131c52b01cd095e6498e67170a344c0c58dbe84470cd412e90f104461dea127cce71c3e366c63985bd1105091e29384bb29d2243c1e6810d02be1d1a09ec2650d1a03c40b485cf0b46003208cd35f0232005c4e38095004a0064374874d2c5e07ac4888125028604f403889f4831708e40c5423b9a1e1884682421f8dd243dc3a7833d109a208c472421b813604a20e7ce031c1a336c6378d910b7a18841aa4129825202040e7962f0e9a14c40ff82030476039406d89bf07f255a44538416842704d417741fb8dd2332c65d87251c8907b638f83fe837f16f40df41e9809a1e120f3d197104d0756219881a839710c436586cd27fa17920cbc239067a31bc6e08c648313030c24696c682ff1ba4442874f109e208c0c4882702fd0626687956b1c1905fe701956b1a09043e29b810e825358bc09c8137043e163c1fa8030817f1dcc2ed80bf1c2d047e3748885109e4d6c0dd8d0481d31ba40749027191103a63749613204e341205fce190311026629d8316802f005c04c85db0032009c12593ff000d026600b80bf001202640748523023e0a2427688c512d225bc47c89630ef225aa074c8d311ba06b205fc0170032009c2ed80bf048e05fc2ed8017017e002409493e1032e03a41168511276903a600c80250286176c0138247000e04a49f086fb03aa10bc29180e904d9065e05f801701964084294822d0b4904a648a835d1279037638f81d0817f026400b8019004a014a04cc0170bb6006401382be80a7050cb174017802e026400486e90bb6037402985110e1e065c1228129148a001c28b9443093e500405f8a550b621fbc104871f0ac615fc06d8d930ca616ec2de865d055609a430f419780a60374374819703960d7c0c0817b0a2e2c9c66780711959072e00b80530a22037404c8197288609d437481e706c628ac53c8a8714ee1f5c25a83150fce127ca0085b10fde08242b1857f01b62244007846905be072c1bc41e7802e014c06e8099032e510c38780090dd2079c38f88a10e9e20940f48a6113e2297c25a81bb09b20cec2ee887483d31ba4442884f001208e4b0981bb1b264d6c26985bb0d1a2b0a0f3c79d0cea2b4411c87230375065e0298511002e039e38497270aa6267a029c0dd002e026400480e72886065c1af94430012014a0cbc6e90a46065c12740e7802e50f407380dd802e02642ed82c8817f08e4b3d401781321c2c00b80dd08ce06b451780d304721c9405f40dd802e02640f38009023e07b40f48cd11962037439289d683db29ec0f4c4ed03d1047e1af81ed14be27c408f81fa83cf005c04c870b03ce119c0d68a2f038a08e438f80bf801206ec6c986c10b761a3405f41e7802e039e04c80090426014e29186751b2e337200bc09903ce014c28887032622039c93394e9000e086c00b405383ce506c2b1805300121ba412b877703d22ca466f8763196107a6381877703be506c2b189e5070a539c00486e923c2108c9da92d10e9e122c0f582290d8a21341cc80070bc20bec1dc845d01ee07a212bd41b0ac60264004835f132e1ba40f692d11452298452d86c708d1079e02980990dd2095c38782af04de33d45948a7b0e3e22843c6926703ce098c660426f80121ba42ed8519150e29e413785650e9e499c329884d000e1974114824501e24d6c53f42af84ae1c3c029809900121ba41af82af0f3a04a45308a630e3e15943a78653109a197493380f1000e137453342af86be14440048239055e1c7c18142af8472144456887230605095e00493b504520aba127c523150d084e0f685230f39077653d8361174904a60948a5706c22e1a094c35d06be28ea029c4bd0252) (q (ReplayFast.packedGroup 6 0x8400b80f506b629b431e80dd023103ee00993530042005c37480fb023e0d6c11a8625053229b457684eb15f61c7c51b872706821efc55d82dd012e174208fca5317322c3411c86e90256047c60d94e7043a19746098bcd0b7e0af4a1982ee823f1c7c39387d505de2f3207dc02100264d4c00b80f506b608d405d8a6d01f6046657d821d005300a455640fb8dd21c7c06e88a12cde584c6c98125106a2bcc1dc86d10b7a4cbc5768acf04c2494207aca5317322c3409580dd18360874027cc1303162f32010d353002e0084027813f0c7a005c9a98013175e176c9b18245185e08cc7e6404f809e4d4c00b802100262ccc5d785db26c60914617823301ea344c381943d19ce077c65d819f203d03d600b935300262ebc61785db26c61c7c11989ab21ed03ae5d780bb19b6540c5428b33027e18f40f78fbd1f962d3c88093911d5e002c14b87b31fc5028e2b28468809f005c9a980211a1e004c5d780bb150a176c9b186e9185e0c340328d13009e1c7c66d9503023d0196a73865d01d632ea027c01726a6008468780131a261c7c5d78c2f061a08cc3748b3300930d049338cca804301249a98017002602fc31782350bb60914010813f0c7a39e40dd4021a6a601241ad801714da019405f8119004203ec57d87030f222794a738385009e0f22032c049002e4d4c05f835b01ea2b1c0328a6d0c5e08d418693b310fa1abc32e94e715f61c7c051961281eb005c9a98049017e04649a9835b002e29b431786e901f62beca73865d01e903ee317871f062d01269a98013002e294c08c85db048a2e6411c814717ce04bc0b58bfb027e2c347e58e79030606047558fb3245203ec8b58049000202740dd8bd92d8a3af20b5c5151d060a320a3c12126a6004c00b8b990472046408184bb26a6004c00b8c1717f6294c37485db028e3af4ade9131161a158c5ec81ef13f9051e60b8bfb14a61ba48988bd9114206ec422817b02ee3b3208cc52b0a22004c9a980170a4e046405d80bf00ca2a1466d8161028e344a0b0c4ed19ce32ec3bc8b32828f005c9a98c2f19b62a1431785110e3e047e2ae8b3280cb005c9a980bb017e0d6c5638a6d046a18bc374830d2cde072c9d98af307720efc43e8abb0d5e1acc32e848b29ce444457d8d99159e4ac425a85650842019208ccbe7175e294c5fd8103055e2e62081c71f0e46306c2768bee81eb0d6c5368aad061a03ae12894e481d3332ca3a8ce6817f343c1ad8af6817733cc1ad8ada814b18bc37a866501d621fc357828b0329028e26981ba80431b8c19b8020810f0e0c0b0834e8027005c2ed811900260064012935311e6260c4e38911027604ac04780190126009c048879312a6092c0da8fc31f4a1e8c1b583951f8d00a6579818b146d004e0148ea3002501e658e912718e500be0cf8ce680534d4c08c80132886005c37480a52caa226c4328029005e01e405d812b170a2d445bf823d163901e600b811926a6176c0099443014a5954374874f222a03d404380a3027e22844128079017e08e4aa78511031102fe62c82ef045214ac2324079802e0464009944326a659542ed86e911362194014874f222a0dfc34b816b02fe01040c182391d620bbc7e782c700f236ec1548db081475954374874f222a021c450878d0b32095c05f80e9077e0f0c58e8c8d191e3194330924b280220ac0f580a3037903a6b2a86e91136219412b81d100d6343c11e8cba814b4d4c00b811900260294092933d0c7902964e4801700264d4c07a94430dd21f4c450874f0f1a4454043852b01ce03a411d97f9014a010411c82c71b4e0bbc1dc84cf05b2366a074c6e90fa622843c680e9023e093c1dc96cb096a040c0fd82d91665040e11c81bf0dea324a07ac01302320482020cd79191d00be0358d0f1a2632ec11e8c2e80532bcc57d8aad15ee08f4536401381ea0c942ed801304ca00a47618047049600ac46d4013805e046400b80f526a60c94009930f0c7a04fc70c86a30dd20b4c3a78001222a075c04380412a061454517823901c70bbc55640418dd21d3c88a8041076e096c36a981d0bbe0cfa043ccdb1b2226346374041810e09d47f28103023e038cc0e85dd00820b5418d8197045e31bc4a887c50742085207ac013005e046400b814701ea27a407a91171c321ba443888a11136210441288650322176c0c441918c7a0994288868d01e21b7c0069775288219742d185530ac209bc26d879b2d0103d613693530c7a595407a417f814a5ffa0a3c013005e051c132849102fd0626b4c87070d1a03c41fe84650dbe1b842e9974b2f36155c303417f84ca5a6434680f107fa174c00697752e9e1e040af91c321f201e4b3c4147823209b408c801726a618f409f86e90d2e59541bf82230e9e21c44268859115a051c7fc861d19de28bc31094f92a4616f437a8603047218620a3c01702324d4c1bf96550d2e04fc31e8511039e02947fd41038dd2096c3b990271bfd004e00980df864a1c2435f931f095e19f40a4838302c25e3cba0834f03b63bd406f40f58dd2040a052c23b0dd21d3c88a88a1104a05fc2ef954e802700bc08c8017014a4d4c276863d09861c240a3843325fe03d4be181fd0025051e4e486e90fa6040e3a7911503ae21340e782c72d965aec2de86210312051c0f68de481eb5e8c97f855303c24b641a940a5805e) (ReplayFast.packedGroup 6 0x47e73396fb023e39820a8c1dd06ba0d7c524414f96c2303a0a4cbdf06ba334a0a3d60307c6068c01841318b92274a093c4332f8501260248cfe82474d4c0098e312826520402a812317f6248412189750175048e132858511925d241a6411f8b8a0b1208cd30b0dc2292a084cb990dda2f340848c13057a226c30596e710ca1b440cd850d0c9104262e481d481f718f409f82d081eb433432682cb260103b672e8c8f1cc60e4c2e28a3f1b7503ae4bf8e4f0b8a19a416240e987160c9415f40dd9c861c7c1868e43218a21c415a887d2cc2197433089ff1c7502f6617835b14d9029667e835b15c9015ea0b888d10ce1f8402b409995aa0d7c6764057ac6219842b18056812f148c71c8da50de65d72042c01302120182036ce8b249501960a88dd680932b9c1af8e56807f1724a3a40358cca00869dd9660802f06d413c8c1880274d4c00980170bb600840488019004a023c49c898304920d6c11a88f3006a081c48881b50d6a050a01ad3530042005c4c180131272271c1ad88f3046a027c01a895300ca4f0c0244035802e004c9a98021130624e450189c70e4a08d445a809f010a288c488803529ce4ecc0dd8d9321ee197443e8135024e04c42e085c302fa0f1201ad3530042005c5118983002624e44e3872506b623cc11a809f122200d401f404980922882032c983138e1c9449c8235013e00d40324069afbe0662014c791040e01b40914021805200840e383a8809f1ad41d44029a6a6004c00b85db0052013c9b18baf0c4a34142759353009e005c0148013175e0a641498d130e3e2ebc3128d050bb64d8c37480ea809f013c014802126a6004c2ed80ed0145013e00b801326a6008401485db01461f4c374804f0e4e1efc3ea87e5013218940828e3d012e32240348db081330264586404f809e05b408a81ff0406052435c83950421028e0828ebc81332e645e680691825025e586862516f90126aef82bd1092259c3ef865d1d3e4932014c02900424d4c009801700922ebc0768c2f1a2608cc38f8c2f19e61ba4599966d1142364c03588350b761b442de8d0524a24edc33b8421056a474c02d80e8809300a401093530026005c076804900cb5b243e9966d0376364c2de80651bde2dfc09a8e0880cb380c09a8b7c80931334b6485db048a05940ad92f30a52401c8328787203e45bc3bf882f0a3d00fe9a980170dd222144278013007e012411a81bb26b604d4701815b0986070a024d353002e1ba4393878f02ca004c1b48933126e2f9c5e687d9043e04d41e183bd037608bc3a48115033a0e9a01fc6e9114220d4442884f007e08d49ed81bb0da204d46f88e111b22028c6f4403f97f6306c5f38bef054e2f32014d353002e00a46879353002e30bc0098049175d00a600b801326a65b2401f802102ca0194a73865d00524ecc43e80992cc236eca9380968133316403180978e4a06ea032c01726a6004c0b2806480eb04d45f34065ad921ba43e981bb005259b44428d930f7a16ec03195272c7e0194a8d879a80cb22143a987bd2c7e0c3415a970b0d5d018e6378135163900fe00b9353002600fc5d78c2f1a1e0126186802102ca1ba403283671a261f5c3ed871f014a45b43ae8c2f04660c34374887121ee4d0c86287ad30161dac14f403f802e4d4c0098021007e5b242ed82451d0a026201fd6c918b21c9401ac1bb21ee04940314029ad920da4499893717322f3458687d90e4a584c0dd8d93007e049c2e085c30e9100869a98013002e00840148baf009201d43128293053230bc6828ea700d65bf465d85bf05ae1eec3dc884d10ca4e2c32483b9084200d4939981c80eb0124014802100ea005c9a98013175e30bc11985db048a32ec04b806b2dfa1d5413f813f0c7a3f0c8658fc0812f4d4c00b8cbb002630bc2ed8245150a2ccc09f863d1d4e2ebc1198d0529c221443c6852b05463f2c3288ce680eb4d4c00b8029166601246178013175e008403a806b2dfa16fcaef884910a621943df864905b6108404b809d27ba332a03ac0750093005c9a9801300522ebc01086e90bb602f4312829305320a741228d050e0e13ac689871f00920372075cc2f1976013c4bc90c481bb33cc66d9503150a2ccc09f863d01d607bc2118fb3076e3aac2b184b3081643942874049985e2ccc38f8048817b4d4c0148017017a004c5d78c2f0466176c122813f0c7a3f3205ec0290042005c9a98013175e30bc119829b26a6005c65d872500262ebc61782331b2616f46828707276e12ec1728b4f1de900a6010801326a6005c06e8029017a0d6c11a8625053229b45768ea715e62ab416b87bb222a2134177938b077200d431e40bd94a603d45f3812f017a190c60d8b9904722f3402782ef181a1f3425595af246e16f437a867b0dae227c25a83ad17dd02f66098bcd17320af42df8239161a04ac17787d10f7a21ac05e861517b103d625582f8809f1c1c0a7402981ba4d4c0108017009e0d6c11a802901f618f407a8aac81f7037403ac021095614d403a890a805300a453640f5873a16f47538aec809f4d4c0098017161a2e64529812b009e2e6411c8bcd073a16f47538c0c81bb00840099353002e03ec06e80f506b6189414c8a6d15da13ac57d871f04be0ad49db8df7155903d62ed8245173208e45fd8a5317ce04bc09f8e790519037607d801326a6)))) (q (q (ReplayFast.packedGroup 6 0x31946f0832f19150196adb82b280c7028c536403586fe1a5c7fc402d80c600d401680130806026c0a8406380ca00d4004802d00c6026c2338a45010a506c276856300b20ee4a0982ab0de64b44abd883b02ee265a04dc531014a0b0401e40858012119c22d4063802601840a48531045a144c0314065806a00b4756808480c7004c0048523138100d60169353002600d4718809b02462dca01ac0350e1200b4031815b0a620b0403280d1052a17b2032c02d00c601949a98531045a1f4c0098c05290e33f46418ee51b5637ec1f6813516ed0196298822d24ce1c6c0fb4063806a00b49a98013012e02f427e82810fa6018c1d8806519965494450878d150a2ccc31e809d0735019605e80af09fa0194051cabb027e18f40558801146d019637688a1104a0a3428a860f28ed018e4db8573258211b201ac02d26a6028c01a8cf318fa38fc5fd809b0dda08c403280dd020a3a1a01ad353005a028c0318baf185e343c18680351996123406a80650fa601e4126952481ab343c665848d185e2ebc1868a851d5a549466d81610fa601e69a188850c521d4c68280eb0d6100d69a98c2f005a2ebc9339557014a549466d8d05150a18a40b080990fa600d2031d353005a028c37680d501be038c298806505821f4c4508727110a1e343ea875301d2018c11887d30dda04540f5807901da28645c28b81061a123419386b10c52198408289bb1cb103b65aa82131b0d01e67068dc909ee2d72031d353005a035406f80e30146019437687d311421e3442280c318b214c40ad8709022a018c0f585a7111201e2074cb9917b22f9c0f18b0c81c74d4c06a86ed005a028c05e80e9017e0d6c186982b01c622149a187530c521ac457680eb8cba5942074d353005a02f406f80af01aa1bb40518c1714a62f640818515051a04bc12d816704520ee42b1964b02e6506c6068c13013205ec5e640dfa6a600b475680a281ab4d4c01680a3014a499c05e80af0c7a0354118835b01be038e3928aac81bf1bb439387d501c503563848a53161a040c28a80f3096612d40848bee817b02f45cc40a587ae555c384815b0a620a5416085f08147004c602948719fa320c7728e53012e0c3429880a31b560294116872529da395c8628753056a1abc32e86650caa173c72440698f42094c03440d38b8a20ca068c4fd07ee5204a0985c725821a0c45580db04ce055a05dd2f1126a23f2052ce19180a320c772897f2189026e05d8bfa8133306c689835b15f5025e0528c0480cb0e1408c402d812e019406a8013043600b42fb40978436026c0bf870900ca035406f80090dce4d4c06880990bae3ab46dc8885012e21ac0d68a2f01a60d7c1078ad68137019406a801319d60d7c10d8ad280cb0194074806501da019406a801329ce0e14a0d89e5013613b4bec85631ada25dc1cc81eb169e082c03f8ec30d36091c2af892280cb0194016806501aa002437380df02fe04a46dc8ead01d6071413b40eb81d606b429140eb8de236e41af818d158a2b0c03dc6e700f5039638988930ea6363a06fc7072d32555ca3682650b8e047401e407b8a4621c4089406580ca035400493530026089c094804901de1bc40c680df00f6148a06fc12901be4c3c19286e700260d7c5538ae115820cbc92d8373028a0392032c0d500124d4c009812900920194132813d0d1a03c42af88790019019600986f10e3e0024032807b25a10196378871f0dce0d7c5718adf031a2b049338065091a07b206ac0eb01d203ac9a9801301aa38c4076c35702fe03b2075d35300260354718802d26a603547218c7d19e6004c7188e3f06ae05fc71b83931c76368c2e286f50e3e1bb4197820f27a621a4435819b10ea22bc75684b32c764c24aa240d581aa03a406a80eb005b052c00d802d02be047c08640eb81aa4d4c009948719fa004c6418e5701be393c6d580eb065e496c72483730299047e192828881ab035408f809b26a6004c67e835702fe09b208fc0d526a6004c67e83571a0a05fc6898d0f04ea1bd4035865f185e25f44c083652dfa32ec3eb963510d6219c457887d2bd64e742b4856b06ea211c187818a81ab4d4c0b6817f06ae0354076c09b04d90356094935302da05fc1bf86ed01aa03b473440d582fe1f4c37688710e4e221408f88ad0f1e1f9443580d502d636c472c82bd2fd64c0c9b3819b084215142b18e7d1c3d05ae376888510d621c4456887d02fe1bd49ce95450ad215ac756816b031227144e18aad1b6e1454146812f281258d41db823704560e9415c82cf0972459c0c5c48f0d6106263768871115a55142b586f50ad21c9c3f2817f29e605ec1ba8af3143e27ac146812f076e08a411b822b096e12e44ec91671bc207ccb4140d59912323462c939d2a8a5024b1a85630aca10841b58c7325ce18f458e80d5036d05fe93d89bb080e0f3c1a6417b8b8a1994762416d8dda004c729817b02da05fc3a685312c5e07ac16681251b562ddc0388e1c82ff1c24009838509da36ac06882470fe905ee00986ed0d1a272407885bb1c9e19744bf82c482db004c72b871f0dda3924ac4866502da14c432982e1278d05b60098e491cae1bb457280eb0026392433295890e3e194c9e388710ac615941b9887d1c3a130c97f8dd7091a1ac4184839903d6091c710937882d71e6c6e1411d839a0d441a6811d0695) (q (ReplayFast.packedGroup 6 0x3dac002868701a900b61c680fd0d363394a73803f0d0e00b201fc2ab014900d62ec8035162a38d46058b7b15d607bc01f402d9af600b458a80dd030260ac06540dd8c523a9422940db98562e043148b0c81ab0dfc01d80af016a02fc37e84450b323e3c0b78f7a80771fc4065909f1ff600ec7cc40d18072032c0d081d9015a19942228f98819741d485585ff212d02d605a80af017e12346bd40bfa0ee17ec84c40bda1563e642228d36817300e40d081d9015a4d7404640b59d0e2fea058c6650cc23022057cbd90c52378a022c111008a061c0a04061937610cc0304077800a008c03b40a78d3e3a6434d40a5800a35c2051c2b51cca1532050c6b30d5a02c4228409b800a351a04cc6f51afd025e5a481351a8d025600296ae812708ec67e4087800a359a042cddd1bc655146f240639dce018c77296c9185d01e61978b9c80c730147728c82807f40f482782832069009e01383f11a8e14546af402b800a008a008c0111af610cc0318d69007e494c07a802b0986049a031cc45002235ec0c78d7f0e3e10cc9288d710b7a013471583b90575004600882a11afd004621984c325fe00442b183b900c60ad4bd1819b1a4a5b9c6534063a4a619646b485cf1ae2079caa24011af464bfc0f08563033610cc4d6963900224444a0a8d69091603e406d86671ae249fc6bf8691194e195c15a96e71a49018692982fd2219014e3768884809f1bac442404d8472329a024c23924e100de1fe870505e100d628885d9000a0fc2013c3f11535006627c850121e1004e44b84e4800b001401a801900263a5c01a8019000a033c06680cb018250bc0ad804f2dd6117c1c288b725f1004e00c8005002625c4493835d0a82284200cc01906ae00640fc8004803308149a98005019e033401398311202056c00c94e7070a506c9e2869b26165cd4ba08563064a1afc19685ed0bd60e6411483b9080207ac87d858f0a2200dc491896f13be182448440379306279c30489108033009400c803700a5009e9a98005012a009c00989b9140e521c0ad804929ce0e144a5865d2e6a0c043f48a08809300140099353142227ec50386f313721c9404f8037031a278201bc0cb2042169201ac005006e4d4c0248357006900de002803726a60126024804d06c20d74462404d91e60d6c4c14049923222ec1af8938806f001401a9831013e033c0668095004a00640499353006e1a8498f8049024204ec47f852b1ff63f747f98ff706fe13443208e88809300140128019027600dc01a8005019e60c406686a1263e15cc04f80cb0182023c048820b11fe3efc0008ffb03623ec201bc005006a60c406780cd01960304a73838528361a6c19286bf24be0e6201ac013000a238c4b8835f062100b631c904b20a21aa481f401faa2e17aa00ece371c7e3854b1d87ed1c75002e4ec803c801314dc050889707a61382002c005009e00b2002c02d2886002c00f801d005a00d40038a550012148c28884ab246e13f400287cb010e0fe444f40358026002c00f80610762007600f800b016a2954378871f0026018400486e7005a4b442888035055600741fe8473298100d638f86f125a214443738871115a07b45b19544805314ac148401f805a098c0058029005a007c090813f0e12052c14384c702ba028a00fc0372b6e002438580130092148c090801f027e2d5c28b8949000100a60148263005900a6016809b0052002c01680130e16012437884cd00121b9c2cc8b570a46145c53e88df11c228c456584b5154e0cbc0ac4029805a026c005802d0026048400fca0119a5002e0169443001600a4042802d0a56555c1fe8a81003a12ac3fd849b2cce514493d401d8202099c1fe96932b162c6c455400b805200b4005824d07510036053801b009a1caa005c02d0016003429584ab09fa160a006c02d024204fc04b863d010a02f401482090762094c0318001001a0d6cae88cca801700b40908097010a0264014800b280214ac09f863d2a4a1c7c05e8e930b72000424584ad001a018c05f835b061a01e2006cb0d013a2f62005c085012e00b405e812100520294104806304a60804104800d07020e5c005400da88e036a005c52b04120804090813f0c7a002c44c849b0b5e00349c88426801b04fc31e801f0a9217342e4800d2de20dfc00e8034803f04fc31e87090a0a5ba483593b1060a0bf407d837f003b060c758400b8a561c242d8857700164e448b585ed0f46007400f83df0dc217249278447090e1a5c3d28de28017002c27f87ca814b14ac24f83ef07ae02e414885b1244615fc00f804d02e610fa051c3370559025e29e802c809f081c0274029805a021400980a30266521c67e8c83180a025c118845700522ddc6eb822709ee0f1c72940a3805a021412280130a7a33f46418c05012e08c422b853f16ee01a46eb809d078e3af47bb409b8a561c2434a405f8a4a017a042c02d2886438c04d852b07560d5c0bf80e72a4a0814751837f0d2e054c31e813f1ff2028c3238001010a2df45c28b5508fe2dfa042c37f014a02746c3819f01090296536828f030201c2051c37f1c46387c63987e91b35026e01690e328861664009948719fa395c5bb809b1bf614ac0738dab1c3a067c25a81350e3e320c5068a0f001e1facb7392ed00e215b42b782b70302038204dc10f024102166658d871bba) (ReplayFast.packedGroup 6 0x9c022806500c200141af89ad0296006c054800506be311404281ef0256027404c888b0f15018602180270a5e01949f88045000a01846538ca50dce1464246805f80be3252030c045000a1bb41af8c451af61234692872511421e3404281ab2ee5017ebb98084808b001464b835f1a6d009e0228043005200141eb955713b249ec2f582290db21c5c933802700be0d7c01c89732b9e01ac0728ca080bf001404d8ca71aee1c84146404580860114987806480af555c05240438086001402b8a9b00463ab45494057a44e010e00280430a5e2a6a021c005151a00a45488023152629c40218a9900ae2a8c1eb8a2d027e0c4ca0284d480af008c54985130dd6148c02c8a9d077249ec54b872110e2063437786f31cda2a54aab8a8a80871c2c036800500462a4c0148a91151a144c46684fd0086148c1408a9c80870c9435f800500722a8c2e483b327ea103c3b24029800a00a402190e31535010e3858005004600a40368095010623340218007151656dca1683ab145a04fc26a8a8c8087020c0148005145a232c4638023012a1c2c03686e70b324c3c544832f00862a743788057151e017c54684b5026a056202bca8914b22a640308a9700720a9402b4043800a00a4466870b00da008c04a81470036580c0488043151d02460148005010629645448a2d119a067cb7382bd035e2a5a041c005005229c2021c4c90af213d2014c00521c60214014835f008604fc04180910126001a048c00500520d7c0488c9b008632642c090e3010a020c99a803907aa01aa048d0e3010a00a41af8005008632642c08c950e4a1b9c98284d680870244014d0e3000a329c00290e3188a02140958d2500861e84053809d1a6e02c46b4805f013602bc01481c91aa60ee4207819f0ee21162057c5110522054a053c0051a4a02140008099220a0bcc55885250eda354c0cf8f6302ea3d2a021c00521c631140328085016a02bc053809d04120c8c1cc8043228a4b5c04c40b5800a438c6928725010a04ac3768c4500ca02c46b49603016a0bdc11483ec816b438c0428005188a04ac69280b12aae35a2058c7250dda08e41f640a7800a311404280ab015e027404c80a7267a1be40ba818324723a42057c0051a6d029e0028099267a149437c92391d4205c47a940998c7a13ea032c0050d0e05e400286871789010e02180648127307464b95b7100102461af800500461a1c64f89610755023e73b92d0810b00145a4835f1641020e096812b193101b600286871535019e0028ca480c700140d0405d82c6046c1744047800a29c2022c7170db24d32016cce1005900fec0f809280772204a764035800a34f2019c6ed0462008401990c4805b0cac46b96d4803f09c437f944c803301dc0314017abf62f9a001c0030be617b420283df082251fc00b88eb02aa13f48b54017800617cc1ef84110bda1014a3f8083136e52044ec803d0a5e0244012808f1272088402280171221000e023926f0032000c96094cf0202011c29788eb170617ac9a692f1042e103c202841109fa1afc8b582c1078e007c1b682ed00cd007e14091c50cba09f4350889d0aea141c02285071f76549402181a5254a007c01c9637011a07642ce8652803f02945a48829183231142fe8d531a4a329c6bb832f2869006600192c1008e02c447585eb081e1ada001c04724de01742f483cf07b60f5c016807d2582533c080852f1156000c00c801d88c648ea00cc2170caa14c403e840f080a086400e8039008e533c00f8019019600d4ab485b70f52166c0464035a57e533cbd48f6b000a034200cc80b007e16dc00c81430325007e02380830582141cb1b8563040e02e4405803e803b195495f8047299e029400e837f003e020c16085072f52081c01a401f808e533c0a1801e806b02d401a401f86fe029400f8f6b2c2210e44688ce110c60e6200fc03b015e02fc2228f8f0bf63dea00ec0a5299e1c04a629583087a3dac036801f034e007200fc0470106007a036c187003f118c283401d81b6032c01d826b088a378c32f8de0800701741ed852f25825494016807d07ae4afc45582170bd2101429894cf0202197400e88a51f260c1c2839569014e000c0228fbb1aea53149de892913c6007c05280db13c635ec442886b2496030c0108c131552502200fc039034202b44a3808c803b4b0402e88ab0432085ca67865d07b614bca92802d07ae17a4202840f077214c4080806d014a021438094c52b064a0c36d873f13c612cc08b85630032007c0f5801d1cc6378c0698e26803b029400e8c6517b202bc010401d93fa0072042c0a5042e44cc32e804700061a5c04c87d301b25c7c17e906b0732108487893370106141c44d88a10ac642dc4088653010a112c874848d1cd101b610c821722661974a9281a1015a01b4001869703b20bf438f8421266e21dc046406d815a5314ac192830db6278c0468039091a01b202ec05d0163011c937405da582011c5af403faa4a029401c887110fa053c29189d5000a042c0d080ad06ba02c40be4035817a4292016d2c1008e45ac06088eb0bd64b04023916b018223ac07f80c9018a031c9c89109299e0404297840507ae0f6c1e788ab0822086410b972d005a338c09887f3007e029401c803504aa3fcc89b82551ff63f747f28fbf1fa63ec40e0805c807f45ac67180ff2452))) (q (ReplayFast.packedGroup 6 0x360028013001e00342518499125e037a009c013001e015c01e8701002a01b4b2c4015801e03242be859e801b004c007801500aa00f4380805d001a031c06483d72aae01fc34d841f09de1062006c05d0026003c00a8057007a1c0400e83d7269a1b84006891280bb004c007805707ae002c0f481c880ab4fc4254828080970344516403d801e0c64009400f807a0e241c3800f000a0244014403da506003e0028013009600f4007823f002a015401e85cb0bd207c400d405580964bc4009404b800a003c009804b007a090411f8701002a006c0408531009e1e5c10182b100c25d84139404f88ea06a2025c00f000a0c9400a97f30501003e0078057002600f4161913d01fa278c01c8701000a1b9c001808d015a018c05388711cd9004e002801300ae008c013804f0096001c122820d19461d9c02a8511120e1c04038404b802600540138531018a499c03e8203094601dc191819908ea012c083404fa77a009a009c0270e020174002802300ae01e465180390e52004c3918531009e4b4202ec07900ba0014013876700ed01760028079125a33942959677277a0172027c90724ce12ec027800680f301e41c28389002a09ec03b802712ee01147fe40798dfe1cf432e88b300ae077c01c872900261c8c866807713d2008c03c86e72496122cbcb802680f32dd470d8da91c9a403c64040718976013a036c2e7087d015e309853100350156394802b00261c8c9688039089a02da007d64f09fa24bc0074051800a00545e5404fa1e2015402884e4808b1c149fc83fd2d465e6a019c0890e9100b63ef8831033e028c96740218aee10aa001c021000a0344023800326be329a001c00500422c8413a86e700ee000c033802d007a02b41148c1d09ee1c9464a402d800a00840169267193100b6002802101a2011c13a8457012a01dcaab95cf0006019c31985130e26223400280210dce094464a400384ea01dc002802116420344023896100be02ec04a8c99183a144c01684a107ae14c4001402d804209d403b84fd00e2001401e80ad01560274047827500ee035c01c8aa307be034a010c35d0a5e00146228005005a03746928b49033e02cc6bb80211af608c406d86ed0e9e5b9c88a884d056a01b49db8125012e02942b9808b1ad100b6002835b153601e4118804501b601b437687ce804300140278d5f061a08c406d86ed110a1ef416e80210c5e18a46b480a52aae34dc04e8b4880431bb41868231218a0ad4438887d0e9e213401083270cba34dc0168655006616ec9ed8d68805b00846bb802d00ae0362027c005169203846a3805f010a0d6c54d80db08ae34dc02787bd188a08c406140e180be02140028b4901b60d6c54d86ed068a127c69b8c45110a0274118830d092501e6002807901b71c9403540798dda5db42938bf91ad24ce41dc8235024a38acb05874e80e3001437895cf128602ba021c0231a99004e01d804328de01c406d8d9b1ade31cc5b280790a06006c04094ed0e9e1ef488a8013137627641598e231b960c2415e8a34802727d4114823f04820bbc09281351bd2149c1ed801281b701c4281800b0452001468c8b3d03661d3c88a82ef024a04d42b98d3a80f3037403ac00506ba2ee2038c071000a3532038c0050046354a021c005193500ee0028d54805f01dc5e2402d8cbe35da00bc075175d003e0078563002d003e00780178e021cfa007d46f01be01ac4c98d6f01b6021400292831abe1db401681eb072e00bc5f78baf161a1bb40cf846900e2003c21184b3002d00be6b7800501ba00bc3768b4908d201c421184b3024a57e4022402f9ade30bc599802f061a003c73f8cdb08d201c438c8422805b51bc4c980430eda037c0358d6f000a005406d808507320c244fc8ce1253e197439a82fb005a406407b803b194e00143768c45169208c43a78021222a0a7474a806c807735bc5f78baf161a2e6403c86ed033e003c01d846917ce12cc368852909c2138cafe98352f76301424a8b1681bf4a0c4c980df01b6018c380929f0e7e158c05380e10072189c3448636814f023403b85131d5a029a070c0050dce2ee45808bb303661d8a06fc00506ba30744c9800506ba326c39180db00c618cc37380210cba4a7a06dd46f0086001400a80db050103760028d5281b70ca433140d9acda35a206bc62b0c6d02a60548bc50c4e2efa06ac0d1000a2a6a069d3f5238e4eda045c6252b290226002895f000a022404596e7131503460b2801a805f00bc65d40cb8caa1cdc32c40c59aea1c04473801d0d221652061c30d13d9030664f8135168102fe0538005050902f631680a480ab015492140b9987a008c62240b5800a35a2058c52f0085000e001841e815f00140ec406f80de592a054c063182d029e0028bb6813307fc46c408d800a023204ac0051939024e37688a081234ef41c74085800a35ea041c0051a3501b6177806b800a3492032c441000d01865a684b101ae1ffc3a0405f92625af40144045812e329a021c06d02ca019200dc029000a010c00d80450a5e357a022c00506f500460088d528037006c002852f004e35a4653948700863494392832f0e4e1f5402f8045067d017e0958084809b35a4022c04d1889009e00280232d5d006e030801b0e2e1c7436c840d0bd5006e030848b0086006c0028ca70a321b9c02f401b8086) (q (ReplayFast.packedGroup 6 0x149c9f481e5001637bc1fe800500a204440c291051216593420d849d1e1a09648eb400f801e489c013400fa44e0094005d227001e3ab4010800f1d5a192cb4d852724ce489c00284bb006e5f7c0098019048a4cdc014800b1eed004e25d8527000a5a6c01b8137001e4fa42b883fd0e0a5a8c2998408801f149c007870507fa004c1ed806e80275a6c29380050976003c01b93e9220a05a493380152f2e01140098db2802b5a6c29380050976003c01b813702720ff400a809f0c3623d200ac4bb000a003c913801900f20ff400a8b09003e20b4b368008802b489ca7483b900da43da007d22700e6005475680791d7a16f491380790dd2006412285e31d0a43d2001c003001d0056756852709761384b4d83b9244e0494933800500f201cc01c8047003a00544138851109e212c408887d004608e4a76803c804709d401780231d7e028201cc07f00e601e42de85e510a61f5403d4031afd60022017c09500b6019a014c00300e1008603c80270052008400a820500550086002807300aa01e42de8017000a0082013c003005d008603c804d073a00ea00bc0170042049487189a300d1005e01090e30006005c02c4021824a4cf2005c00b081a0f741e68401013e12ec3828377262204444868031225e5912005d22700160f6c03c803f09160ee400a92671bb601cc02b80210081002e005922700e6122c0288039009e0ee493383db008601e4024885110223afc013402180ba0122005c71f244e01cc24583b9099a103c1ed80790dd21894041800b0042503c3e0408380e601e42de80150e3e020c00e8e2a810701e42de871f064a09a2017c005005d018e001806281035204039405b891a016a03fc00500a901f61148239137601e203dc33f00bf0cbc01d404780b608e402f4025800a1d9c023400b8016499c012400180022dba03cc00101690046000801080ef000404d406b800201aa00bc001002d0136000804c80eb000404b407380020292038c00117fd0106000804080db00043e94069800218f2032c0011351018e000836880c3000469b405f8002319202dc001199501660008b0c80af00045c040558002329a029c0011a8d013e0008c92809700046af40438002379201ec00118b100ee0008d2480730004689403580023112015c0011af5009e0008b84804b00045ec4023800230ba010c0011731003e0008bc4801b00045a4400b80022f9a004c001000a35da003c021007500060028001004e01dc00383251ffa01143b3400780560014000800d1ad61bc438f8077004e02040048531001e066423a800724ce241c4df93f9016e4b42003c005000201dc013802b001a00246ab8d671ad61c7c64f8d2f000e12340298753008a58846b14009800a003401580011ad61c7c03b870b004e020401e86e708ae081c29f8d2f000e11d498a80b90086527a000cead00960014000801b0102002c120823f007a00343738023186e264464c8d451a92002438f803500a621c4450880f10821e34298804f03d60094694809d091a585c4fe81b921ce10842b1819b1cfa00ea012c00d000a352438f955707ae3504551807a8047012c0028001003602040058241047e08a401e800d0dce0094004802300721c4455183190772015409a86090d9e096a02acca9183a329404a8c970e3e26ba011c005007a000400d80810016090411f800d009600940048229004649ec1dc805719521c7c02a4057800a0034373813500b214e41e8933f2b39008e002804b007a000400d80810016090411f800d004a00243fb802300ab00140068ca9012a1bc40c64023800a00343fb804b007a000400d80810016090411f8025001208a437381350e9e008c88a851305de020a012c025019a033c04f9831134225844d389b1293e1a74330954680970014000801b0102002c120800d0ece017c9f8931f2826587c9fa840d077200e43fb804f013226640fa8990800300f40068005000624740588b9d1712012c05d805709fa02fc0568007015604d404e80008097000c0028b89007a2e7400680af0de21c7c058870b1d5a02fc09a8fab111a14c40258bb52aae115c05487950e25012e2208065013a01a4000c2f5000100f600288fb009600ac5a080031602002c11f8241010200240068b4b0ede2c8401e80bb167500f6006800516961b9c38f8003160200ac5a0874f10464454005823f04521bc404088fb0a260634aa78aa3024a22ac29897a08013081c29f8009009d008e373874f111e00e400680052dc61fecbb0400f840e008c01e9267000e003c03b80450ece02dc0438d571ac635ac38f807a807b008c6ab807703fe080c011800d03d6241c4ce8d3f1ad600f402a8767016e365a02ac5132f2e122c0e985a9007254144214047804e035201dc0050a5e00ec6a94043868a192c24580728077010c006803b0e3e14bc2818055001a00ec38f86f100c214bc281804300b64b4400180d10a2201b45d18063008d01b6006803b0e3e1bc496885110a5e140c06880610086016c03a8a8f00c7002c04082070482013a02dc6f10e3e016c02ac03915463acc2e483d7079e08a406582b500a90186756804280bb504475f405b9a7606346a5405793b212849a6955707ae1724467845c80ab2cf461c805b1a5500f60608d3e803b00acb5d40158c4202f2009c47909065792008c0111aed) (ReplayFast.packedGroup 3 0x14bc005807f00d60014006801b00120cbc37687250e4e1f540018001067e001444d8053006a013400e80068013000c0094001802e0002001c077000a0034376872500061c9c3ea888510d60cbc09a833f000a003c00480190069003e3928005026a1da400780348007001400a805100da01fc00182292a4a017c03a92868007000c0088014803b1f7c25a819f005a00c200cc229041e02040264015800a00aa009c0050095000e002800280232bc400d400f81262094005863f00fa1bb43a79115067e0344198833300ca014c008806300c256743ec83c1077600ca005cead0a4e4c4400781690976)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42366 : (runProg 6 (evenMask 217) (s42366,get4 s42366 0) p42366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 23] [57] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h64 h94 h96 h100 h107 h116
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s42366 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R Z7200 u116 116),(R u1 Z4 1)⟩,⟨(R u96 Z794 96),Z4666,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1845 100),Z5179,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2634,Z5780,Z2634,Z2634⟩⟩,⟨⟨(R u100 Z187 100),Z3829,Z7642,(R u100 Z187 100)⟩,⟨Z976,(R Z4795 u90 90),Z976,Z976⟩,⟨(R u71 Z2019 71),(R Z5300 u86 86),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2857,Z6383,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z368 71),(R Z4092 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R (R Z4906 u27 27) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2234 107),(R Z5408 u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6823,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4307 u90 90),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 Z1584 96),(R Z5054 u78 78),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u107 Z2433 107),(R Z5535 u93 93),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3441,Z6978,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,Z7328,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z4716,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R (R Z5197 u86 86) u90 90),Z1871,Z1871⟩,⟨Z2667,Z5831,Z2667,Z2667⟩⟩,⟨⟨Z269,Z3876,Z7833,Z269⟩,⟨Z997,(R Z4816 u93 93),Z997,Z997⟩,⟨(R u100 Z2068 100),(R (R Z5322 u27 27) u90 90),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2877,Z6727,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z431 65),Z4148,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1217 96),(R (R (R Z4937 u27 27) u78 78) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2267 u36 36) u43 43),(R (R Z5427 u27 27) u93 93),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6871,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z620,(R Z4356 u27 27),Z620,Z620⟩,⟨(R u1 Z1668 1),(R Z5078 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2472,(R Z5569 u93 93),Z2472,Z2472⟩,⟨Z3498,(R Z7051 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7443,(R u1 Z45 1)⟩,⟨Z906,(R Z4754 u93 93),Z906,Z906⟩,⟨Z1924,(R (R Z5218 u27 27) u86 86),Z1924,Z1924⟩,⟨Z2735,Z5851,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),(R Z3984 u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1044,Z4862,Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R Z5366 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2933 57),Z6764,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4200 u86 86) u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1378,(R (R Z4960 u27 27) u78 78),Z1378,Z1378⟩,⟨(R u100 Z2288 100),(R Z5468 u27 27),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6896,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4412 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1730,(R Z5098 u27 27),Z1730,Z1730⟩,⟨(R u57 Z2515 57),Z5710,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,Z7082,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3799,Z7518,(R u71 (R u65 Z115 65) 71)⟩,⟨Z948,(R Z4776 u86 86),Z948,Z948⟩,⟨(R u7 Z1981 7),(R Z5263 u86 86),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2827,Z5868,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z336 7),Z4027,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z4890,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5392 u90 90),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z2962 121),Z6797,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4256 u27 27) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u28 Z1414 28),(R Z5031 u78 78),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2347 u125 125),(R Z5493 u27 27),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3359,Z6926,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z746 71),Z4568,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,Z5152,Z1755,Z1755⟩,⟨(R Z2581 u54 54),Z5748,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3591,Z7120,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,Z7227,(R u1 Z12 1)⟩,⟨(R u96 Z804 96),Z4680,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1851 100),Z5183,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2652,Z5784,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R Z7683 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z980,(R (R Z4799 u27 27) u93 93),Z980,Z980⟩,⟨Z2024,(R Z5305 u86 86),Z2024,Z2024⟩,⟨Z2862,Z6677,Z2862,Z2862⟩⟩,⟨⟨Z387,(R Z4096 u78 78),Z387,Z387⟩,⟨Z1182,(R Z4915 u78 78),Z1182,Z1182⟩,⟨(R u107 Z2238 107),(R Z5412 u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6828,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z577,(R Z4312 u90 90),Z577,Z577⟩,⟨(R u96 Z1589 96),(R (R Z5058 u27 27) u86 86),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u107 Z2438 107),(R Z5541 u93 93),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3451,(R Z6990 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,Z7342,(R u65 Z30 65)⟩,⟨Z864,(R (R Z4734 u78 78) u86 86),Z864,Z864⟩,⟨Z1894,(R (R Z5203 u86 86) u90 90),Z1894,Z1894⟩,⟨Z2673,Z5836,Z2673,Z2673⟩⟩,⟨⟨(R Z295 u78 78),Z3880,Z7845,(R Z295 u78 78)⟩,⟨(R Z1017 u92 92),(R Z4821 u93 93),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2072,(R (R Z5326 u27 27) u90 90),Z2072,Z2072⟩,⟨Z2888,Z6733,Z2888,Z2888⟩⟩,⟨⟨Z447,Z4172,Z447,Z447⟩,⟨(R u96 Z1228 96),(R (R Z4945 u78 78) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u107 Z2272 107),(R Z5454 u27 27),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3211,(R Z6883 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4361 u27 27),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5083 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5574 u93 93),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3505,Z7056,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,Z7476,(R u65 Z65 65)⟩,⟨(R Z914 u90 90),Z4761,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1937,(R (R Z5224 u86 86) u93 93),Z1937,Z1937⟩,⟨(R Z2744 u54 54),Z5855,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3990 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1072 u86 86),Z4867,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2126 121),(R Z5370 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2941 57),Z6768,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4224 u86 86),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1385,(R (R Z4964 u27 27) u78 78),Z1385,Z1385⟩,⟨(R Z2316 u46 46),(R Z5472 u27 27),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3319,Z6900,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R Z4420 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1736 u36 36),(R Z5109 u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2538 121),Z5715,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,Z7087,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3805,Z7577,Z141⟩,⟨Z961,(R Z4780 u86 86),Z961,Z961⟩,⟨(R u7 Z1990 7),(R Z5270 u86 86),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,Z5872,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),Z4032,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z4894,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5396 u90 90),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6804 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4276 u90 90),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u32 32),(R Z5037 u78 78),(R (R u28 (R Z1419 u27 27) 28) u32 32),(R (R u28 (R Z1419 u27 27) 28) u32 32)⟩,⟨Z2409,(R Z5497 u27 27),Z2409,Z2409⟩,⟨Z3382,Z6934,Z3382,Z3382⟩⟩,⟨⟨Z754,Z4622,Z754,Z754⟩,⟨Z1765,Z5156,Z1765,Z1765⟩,⟨Z2596,Z5766,Z2596,Z2596⟩,⟨Z3609,(R Z7143 u116 116),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,Z7299,(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4688,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1859 100),Z5187,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2658,Z5788,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,Z7729,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z984 28),(R Z4806 u27 27),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2052 u36 36),(R Z5311 u86 86),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2866,Z6714,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z415 65),(R Z4116 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1201,(R (R (R Z4921 u78 78) u86 86) u90 90),Z1201,Z1201⟩,⟨Z2242,(R Z5416 u90 90),Z2242,Z2242⟩,⟨(R u28 Z3091 28),Z6852,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z594,(R Z4332 u27 27),Z594,Z594⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5066 u86 86),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2443,(R Z5549 u93 93),Z2443,Z2443⟩,⟨Z3469,Z7023,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z7389,(R u65 Z34 65)⟩,⟨Z875,(R Z4745 u78 78),Z875,Z875⟩,⟨Z1903,(R (R Z5207 u86 86) u90 90),Z1903,Z1903⟩,⟨Z2681,Z5841,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z305 7),Z3885,(R Z7852 u116 116),(R u7 Z305 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z4849,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2080,(R (R Z5333 u90 90) u93 93),Z2080,Z2080⟩,⟨(R (R Z2902 u54 54) u64 64),Z6747,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z457,Z4180,Z457,Z457⟩,⟨(R u57 Z1244 57),(R (R Z4949 u78 78) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 (R u100 Z2277 100) 107),(R Z5459 u27 27),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨(R Z3234 u64 64),Z6887,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z654,(R Z4368 u27 27),Z654,Z654⟩,⟨(R u65 Z1700 65),(R Z5087 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5579 u93 93),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3519,(R Z7066 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3782,(R Z7488 u116 116),(R u65 Z69 65)⟩,⟨Z924,Z4765,Z924,Z924⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5229 u86 86) u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2764,Z5859,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z327 71),Z4008,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,Z4882,Z1079,Z1079⟩,⟨Z2145,(R Z5375 u90 90),Z2145,Z2145⟩,⟨(R u57 Z2945 57),Z6775,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4245 u86 86),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1389 u92 92),(R (R Z4977 u78 78) u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2332,(R Z5485 u27 27),Z2332,Z2332⟩,⟨Z3326,Z6906,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),Z4536,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,Z5141,Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z5735,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z7103,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3818,(R Z7621 u116 116),(R Z165 u36 36)⟩,⟨Z968,(R (R Z4784 u27 27) u90 90),Z968,Z968⟩,⟨(R u7 Z1996 7),(R Z5276 u86 86),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2849,Z6051,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z344 7),Z4042,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z4898,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2222 107),(R Z5400 u90 90),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z3019 57),Z6811,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4292 u90 90),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1472 u30 30),(R Z5041 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2423 u43 43),(R Z5501 u27 27),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3388,Z6942,Z3388,Z3388⟩⟩,⟨⟨Z773,Z4636,Z773,Z773⟩,⟨(R (R Z1790 u36 36) u43 43),Z5171,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5772,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3613,Z7158,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,Z7308,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z4704,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5191,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2662 u116 116),Z5823,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z261,Z3868,Z7826,Z261⟩,⟨(R u28 Z988 28),(R Z4810 u27 27),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u100 Z2057 100),(R (R Z5317 u27 27) u90 90),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2873,Z6719,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z424 65),(R Z4128 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u32 32),(R (R Z4930 u78 78) u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2261,(R (R Z5423 u27 27) u93 93),Z2261,Z2261⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6866,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4344 u27 27),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5071 u86 86),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2454,(R Z5563 u93 93),Z2454,Z2454⟩,⟨Z3473,(R Z7036 u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3755,Z7433,(R u1 Z39 1)⟩,⟨Z882,(R Z4750 u78 78),Z882,Z882⟩,⟨Z1920,(R (R Z5214 u27 27) u86 86),Z1920,Z1920⟩,⟨(R Z2690 u36 36),Z5846,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z314 7),Z3978,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1027,Z4856,Z1027,Z1027⟩,⟨(R u57 Z2093 57),(R (R Z5337 u90 90) u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6756,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z481,Z4184,Z481,Z481⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z4955 u27 27) u78 78),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u100 Z2282 100),(R Z5463 u27 27),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3257,Z6892,Z3257,Z3257⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4400 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1712,(R Z5094 u27 27),Z1712,Z1712⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5583 u93 93),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3527,Z7075,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,Z7506,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u27 27),(R (R Z4769 u27 27) u86 86),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5233 u86 86) u93 93),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5864,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4022,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4886,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2161 u46 46),(R Z5379 u90 90),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2955 121),(R Z6791 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4252 u86 86),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1393,(R Z5016 u78 78),Z1393,Z1393⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5489 u27 27),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3352,Z6920,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),Z4548,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1751 100),Z5146,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2556,Z5742,Z2556,Z2556⟩,⟨Z3582,Z7113,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3825,(R Z7630 u116 116),(R u100 Z183 100)⟩,⟨(R u28 Z972 28),(R Z4791 u90 90),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2012 71),(R Z5293 u86 86),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2853,Z6115,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4060 u78 78) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z4902,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2228 107),(R Z5404 u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z3046 121),(R Z6816 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4300 u90 90),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5046 u78 78),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2429,(R Z5505 u27 27),Z2429,Z2429⟩,⟨Z3425,(R Z6969 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z782 u32 32),Z4648,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z5175,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2620,Z5776,Z2620,Z2620⟩,⟨Z3635,Z7169,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7203,(R u1 Z5 1)⟩,⟨(R u96 Z801 96),Z4668,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1846 100),Z5180,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2635,Z5781,Z2635,Z2635⟩⟩,⟨⟨Z188,Z3830,Z7663,Z188⟩,⟨Z977,(R Z4796 u90 90),Z977,Z977⟩,⟨(R u71 Z2021 71),(R Z5301 u86 86),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2858,Z6387,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z369 71),(R Z4093 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R Z4910 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2235 107),(R Z5409 u90 90),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 Z3057 121),Z6825,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4308 u90 90),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 Z1585 96),(R Z5055 u78 78),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u107 Z2434 107),(R Z5538 u93 93),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3443,(R Z6980 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,Z7337,(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4724,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,(R (R Z5198 u86 86) u90 90),Z1876,Z1876⟩,⟨Z2668,Z5833,Z2668,Z2668⟩⟩,⟨⟨Z270,Z3877,Z7837,Z270⟩,⟨Z999,(R Z4818 u93 93),Z999,Z999⟩,⟨(R u100 Z2069 100),(R (R Z5323 u27 27) u90 90),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2878,Z6728,Z2878,Z2878⟩⟩,⟨⟨Z436,Z4160,Z436,Z436⟩,⟨(R u96 Z1225 96),(R (R (R Z4938 u78 78) u90 90) u93 93),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R Z2268 u36 36),(R (R Z5428 u27 27) u93 93),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6872 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z625,(R Z4357 u27 27),Z625,Z625⟩,⟨(R u1 Z1672 1),(R Z5080 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5570 u93 93),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3500,Z7053,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R Z7472 u116 116),(R u65 Z62 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z4757,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1925,(R (R Z5219 u27 27) u86 86),Z1925,Z1925⟩,⟨(R Z2740 u54 54),Z5852,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3986 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1046,Z4863,Z1046,Z1046⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5367 u90 90),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2938 57),Z6765,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4210 u86 86),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1379,(R (R Z4961 u27 27) u78 78),Z1379,Z1379⟩,⟨Z2295,(R Z5469 u27 27),Z2295,Z2295⟩,⟨(R Z3263 u125 125),Z6897,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4413 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1732,(R Z5099 u27 27),Z1732,Z1732⟩,⟨(R u57 Z2516 57),Z5711,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3546,Z7083,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3800,(R Z7520 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,(R Z4777 u86 86),Z950,Z950⟩,⟨(R u7 Z1984 7),(R Z5265 u86 86),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2829,Z5869,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z337 7),Z4028,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z4891,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5393 u90 90),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z2963 121),Z6799,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z540,(R (R Z4260 u90 90) u93 93),Z540,Z540⟩,⟨(R (R u28 (R Z1415 u27 27) 28) u32 32),(R Z5032 u78 78),(R (R u28 (R Z1415 u27 27) 28) u32 32),(R (R u28 (R Z1415 u27 27) 28) u32 32)⟩,⟨Z2401,(R Z5494 u27 27),Z2401,Z2401⟩,⟨Z3373,Z6928,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),Z4576,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z5153,Z1757,Z1757⟩,⟨(R Z2582 u54 54),Z5750,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3594,Z7124,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,Z7293,(R u1 Z13 1)⟩,⟨(R Z806 u78 78),Z4684,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z1853 100),Z5184,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2655,Z5785,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,Z7717,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z981 28),(R Z4802 u27 27),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2030,(R Z5306 u86 86),Z2030,Z2030⟩,⟨Z2863,(R Z6681 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z389 1),(R Z4104 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1194,(R Z4916 u78 78),Z1194,Z1194⟩,⟨(R u107 Z2239 107),(R Z5413 u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3071,Z6833,Z3071,Z3071⟩⟩,⟨⟨Z581,(R (R Z4315 u27 27) u93 93),Z581,Z581⟩,⟨Z1597,(R (R Z5059 u86 86) u93 93),Z1597,Z1597⟩,⟨(R u107 Z2439 107),(R Z5544 u93 93),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3454,(R Z7014 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,Z7349,(R u65 Z31 65)⟩,⟨Z869,(R (R Z4735 u78 78) u90 90),Z869,Z869⟩,⟨Z1897,(R (R Z5204 u86 86) u90 90),Z1897,Z1897⟩,⟨Z2675,Z5837,Z2675,Z2675⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3881,(R Z7848 u116 116),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z4823 u93 93),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u100 Z2073 100),(R (R Z5329 u90 90) u93 93),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2897,Z6734,Z2897,Z2897⟩⟩,⟨⟨Z452,Z4176,Z452,Z452⟩,⟨(R Z1231 u86 86),(R (R Z4946 u78 78) u90 90),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u107 (R u100 Z2273 100) 107),(R Z5456 u27 27),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3231,Z6884,Z3231,Z3231⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4362 u27 27),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1694 65),(R Z5084 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,(R Z5575 u93 93),Z2485,Z2485⟩,⟨Z3506,Z7061,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R Z7481 u116 116),(R u65 Z66 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4762,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5225 u86 86) u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2757,Z5856,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z324 71),(R Z3991 u27 27),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4877,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2128 121),(R Z5371 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2942 57),Z6770,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4232 u86 86),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1386,(R (R Z4965 u27 27) u78 78),Z1386,Z1386⟩,⟨(R Z2318 u46 46),(R Z5481 u27 27),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3321,Z6901,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),Z4524,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1739 100),(R Z5111 u93 93),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2541 121),Z5730,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3551,Z7091,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z162,Z3806,(R Z7586 u116 116),Z162⟩,⟨Z964,(R Z4781 u86 86),Z964,Z964⟩,⟨(R u7 Z1992 7),(R Z5271 u86 86),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2838,Z5955,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z341 7),Z4036,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z4895,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2217 107),(R Z5397 u90 90),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6805,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z551,(R Z4284 u90 90),Z551,Z551⟩,⟨Z1461,(R Z5038 u78 78),Z1461,Z1461⟩,⟨Z2411,(R Z5498 u27 27),Z2411,Z2411⟩,⟨Z3384,Z6938,Z3384,Z3384⟩⟩,⟨⟨Z758,Z4624,Z758,Z758⟩,⟨(R (R Z1787 u36 36) u43 43),Z5165,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5768,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3610,Z7146,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,Z7300,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4692,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1862 100),Z5188,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2659,Z5818,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R Z7821 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z985 28),(R Z4807 u27 27),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2053 u36 36),(R Z5312 u86 86),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2868,Z6715,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z418 65),(R Z4120 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z4922 u27 27) u78 78) u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2254,(R Z5417 u90 90),Z2254,Z2254⟩,⟨(R Z3092 u64 64),Z6856,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4338 u27 27),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5067 u86 86),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u107 Z2444 107),(R Z5550 u93 93),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3470,Z7028,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3738,(R Z7393 u116 116),Z35⟩,⟨Z877,(R Z4746 u78 78),Z877,Z877⟩,⟨Z1905,(R (R (R Z5208 u27 27) u86 86) u93 93),Z1905,Z1905⟩,⟨Z2684,Z5842,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z306 7),(R Z3914 u27 27),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z4852,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2083,(R (R Z5334 u90 90) u93 93),Z2083,Z2083⟩,⟨(R (R Z2904 u54 54) u64 64),Z6748,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z458,Z4181,Z458,Z458⟩,⟨(R u57 Z1245 57),(R (R Z4950 u78 78) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2278 107),(R Z5460 u27 27),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3235 u64 64),Z6888,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z657,(R Z4380 u93 93),Z657,Z657⟩,⟨(R u65 Z1701 65),(R (R Z5088 u27 27) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5580 u93 93),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3521,Z7068,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3783,Z7489,(R u65 Z70 65)⟩,⟨(R Z938 u27 27),Z4766,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1951,(R (R Z5230 u86 86) u93 93),Z1951,Z1951⟩,⟨(R (R Z2766 u118 118) u125 125),Z5860,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4012,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,Z4883,Z1082,Z1082⟩,⟨Z2151,(R Z5376 u90 90),Z2151,Z2151⟩,⟨(R u57 Z2946 57),(R Z6777 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z522,(R Z4248 u86 86),Z522,Z522⟩,⟨(R Z1390 u92 92),(R (R Z4978 u78 78) u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2334,(R Z5486 u27 27),Z2334,Z2334⟩,⟨Z3335,Z6913,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z725 7),Z4540,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,Z5142,Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z5737,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,(R Z7105 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3822,Z7622,(R Z166 u36 36)⟩,⟨Z969,(R (R Z4785 u90 90) u93 93),Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z5290 u86 86),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2850,Z6071,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z361 71),Z4044,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z4899,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2223 107),(R Z5401 u90 90),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z3020 57),Z6812,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z555,(R Z4295 u90 90),Z555,Z555⟩,⟨Z1553,(R Z5043 u78 78),Z1553,Z1553⟩,⟨(R Z2426 u43 43),(R Z5502 u27 27),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3390,Z6947,Z3390,Z3390⟩⟩,⟨⟨Z776,Z4640,Z776,Z776⟩,⟨(R Z1791 u43 43),Z5172,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5773,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3620,(R Z7161 u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,Z7309,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z4708,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5192,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2663 u116 116),Z5825,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z264,Z3873,(R Z7830 u116 116),Z264⟩,⟨Z989,(R Z4811 u27 27),Z989,Z989⟩,⟨(R u100 Z2061 100),(R (R Z5319 u27 27) u90 90),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2874,Z6720,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z427 65),(R Z4130 u27 27),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1208 u32 32),(R (R Z4931 u78 78) u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2263 u36 36) u43 43),(R (R Z5424 u27 27) u93 93),(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),Z6868,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z599,(R Z4346 u27 27),Z599,Z599⟩,⟨Z1659,(R Z5072 u86 86),Z1659,Z1659⟩,⟨Z2459,(R Z5564 u93 93),Z2459,Z2459⟩,⟨Z3475,Z7038,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,Z7439,(R u1 Z40 1)⟩,⟨Z883,(R Z4751 u86 86),Z883,Z883⟩,⟨Z1921,(R (R Z5215 u27 27) u86 86),Z1921,Z1921⟩,⟨(R Z2691 u36 36),Z5848,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z315 7),Z3980,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1028,Z4857,Z1028,Z1028⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5338 u90 90) u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6758,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4188,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 Z1290 28),(R (R Z4956 u27 27) u78 78),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u100 Z2283 100),(R Z5465 u27 27),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6893,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4403 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1717,(R Z5095 u27 27),Z1717,Z1717⟩,⟨Z2507,(R Z5584 u93 93),Z2507,Z2507⟩,⟨Z3530,Z7076,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,Z7508,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z943 u27 27),(R (R Z4770 u86 86) u93 93),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5234 u86 86) u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),Z5865,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4023,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4887,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2162 u46 46),(R Z5380 u90 90),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2956 121),Z6793,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4253 u27 27) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u28 Z1408 28),(R Z5018 u78 78),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5490 u27 27),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3353,Z6921,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),Z4560,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1752 100),Z5149,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2560,Z5744,Z2560,Z2560⟩,⟨Z3585,Z7114,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z184,Z3826,Z7637,Z184⟩,⟨Z973,(R Z4792 u90 90),Z973,Z973⟩,⟨(R u71 Z2013 71),(R Z5295 u86 86),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2854,(R Z6163 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4064 u27 27) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),Z4903,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2230 107),(R Z5405 u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6818,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4304 u90 90),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1576 u27 27) u32 32),(R Z5048 u78 78),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2430,(R Z5506 u27 27),Z2430,Z2430⟩,⟨Z3427,Z6970,Z3427,Z3427⟩⟩,⟨⟨(R Z783 u32 32),Z4652,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1797 100),Z5176,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2623,Z5777,Z2623,Z2623⟩,⟨Z3642,(R Z7172 u116 116),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,Z7204,(R u1 Z6 1)⟩,⟨Z802,Z4670,Z802,Z802⟩,⟨(R u100 Z1848 100),Z5181,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2637,Z5782,Z2637,Z2637⟩⟩,⟨⟨Z194,Z3833,Z7672,Z194⟩,⟨(R u28 Z978 28),(R Z4797 u90 90),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2022 71),(R Z5302 u86 86),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2859,(R Z6395 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z370 71),(R Z4094 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R Z4911 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2236 107),(R Z5410 u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6826,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z573,(R Z4309 u90 90),Z573,Z573⟩,⟨(R u96 Z1586 96),(R Z5056 u78 78),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2435,(R Z5539 u93 93),Z2435,Z2435⟩,⟨Z3446,Z6981,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,Z7339,(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z4732,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R (R Z5201 u86 86) u90 90),Z1879,Z1879⟩,⟨Z2670,Z5834,Z2670,Z2670⟩⟩,⟨⟨Z286,Z3878,(R Z7842 u116 116),Z286⟩,⟨Z1002,(R Z4819 u93 93),Z1002,Z1002⟩,⟨Z2070,(R (R Z5324 u27 27) u90 90),Z2070,Z2070⟩,⟨Z2884,(R Z6729 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z440,Z4162,Z440,Z440⟩,⟨(R u96 Z1226 96),(R (R Z4941 u78 78) u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u107 Z2269 107),(R (R Z5429 u27 27) u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6879 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4359 u27 27),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1677 1),(R Z5081 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5571 u93 93),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3501,Z7054,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,Z7474,(R u65 Z63 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z4758,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1928,(R (R Z5220 u27 27) u86 86),Z1928,Z1928⟩,⟨(R Z2741 u54 54),Z5853,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3988 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1049,Z4865,Z1049,Z1049⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5368 u90 90),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2939 57),Z6766,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4212 u86 86),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1381,(R (R Z4962 u27 27) u78 78),Z1381,Z1381⟩,⟨Z2310,(R Z5470 u27 27),Z2310,Z2310⟩,⟨Z3317,Z6898,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),(R Z4415 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1734 u36 36),(R Z5100 u27 27),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2518 57),Z5712,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z7084,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R Z7562 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,(R Z4778 u86 86),Z952,Z952⟩,⟨(R u7 Z1986 7),(R Z5266 u86 86),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2830,Z5870,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z338 7),Z4029,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z4892,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2186 u122 122),(R Z5394 u90 90),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6800,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z546,(R Z4272 u90 90),Z546,Z546⟩,⟨(R (R u28 (R Z1416 u27 27) 28) u32 32),(R Z5034 u78 78),(R (R u28 (R Z1416 u27 27) 28) u32 32),(R (R u28 (R Z1416 u27 27) 28) u32 32)⟩,⟨Z2404,(R Z5495 u27 27),Z2404,Z2404⟩,⟨Z3375,Z6932,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z749 71),Z4580,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,Z5154,Z1758,Z1758⟩,⟨(R Z2585 u54 54),Z5752,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3596,(R Z7126 u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,Z7294,(R u1 Z14 1)⟩,⟨Z811,Z4685,Z811,Z811⟩,⟨(R u100 Z1855 100),Z5185,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2656,Z5786,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,Z7723,(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,(R Z4803 u27 27),Z982,Z982⟩,⟨Z2044,(R Z5308 u86 86),Z2044,Z2044⟩,⟨Z2864,(R Z6695 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u1 Z392 1),(R Z4108 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,(R Z4919 u78 78),Z1195,Z1195⟩,⟨(R u107 Z2240 107),(R Z5414 u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u28 Z3080 28),(R Z6837 u116 116),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z590,(R (R Z4316 u27 27) u93 93),Z590,Z590⟩,⟨Z1598,(R Z5062 u86 86),Z1598,Z1598⟩,⟨(R u107 Z2440 107),(R Z5545 u93 93),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3456,(R Z7020 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R Z7351 u116 116),(R u65 Z32 65)⟩,⟨Z871,(R (R Z4736 u27 27) u78 78),Z871,Z871⟩,⟨Z1899,(R (R Z5205 u86 86) u90 90),Z1899,Z1899⟩,⟨Z2677,Z5838,Z2677,Z2677⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3882,(R Z7849 u116 116),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1019 u116 116),(R Z4824 u93 93),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u100 Z2074 100),(R (R Z5330 u90 90) u93 93),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6736,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z453,Z4177,Z453,Z453⟩,⟨Z1235,(R (R Z4947 u78 78) u90 90),Z1235,Z1235⟩,⟨(R u107 Z2275 107),(R Z5457 u27 27),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3232 u64 64),Z6885,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4364 u27 27),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),(R Z5085 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,(R Z5576 u93 93),Z2487,Z2487⟩,⟨Z3509,Z7062,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,Z7482,(R u65 Z67 65)⟩,⟨(R (R Z916 u86 86) u90 90),Z4763,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5227 u86 86) u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2758,Z5857,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z325 71),(R Z3992 u27 27),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4878,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2136,(R Z5372 u90 90),Z2136,Z2136⟩,⟨(R u57 Z2943 57),Z6772,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4236 u86 86),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1387,(R (R Z4973 u78 78) u93 93),Z1387,Z1387⟩,⟨(R Z2320 u46 46),(R Z5482 u27 27),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3322,Z6903,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),Z4528,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1740 100),(R Z5113 u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2542 121),Z5732,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,(R Z7093 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3808,Z7587,(R Z163 u36 36)⟩,⟨Z966,(R Z4782 u86 86),Z966,Z966⟩,⟨(R u7 Z1993 7),(R Z5274 u86 86),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2843,Z6031,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z342 7),Z4038,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z4896,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2219 107),(R Z5398 u90 90),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6806,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4286 u90 90),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1469 u30 30),(R Z5039 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2415,(R Z5499 u27 27),Z2415,Z2415⟩,⟨Z3385,Z6939,Z3385,Z3385⟩⟩,⟨⟨Z762,Z4628,Z762,Z762⟩,⟨(R Z1788 u36 36),Z5166,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5769,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3611,Z7147,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,Z7301,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z4696,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5189,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R Z2660 u116 116),Z5821,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,Z7822,(R u71 (R u65 Z233 65) 71)⟩,⟨Z986,(R Z4808 u27 27),Z986,Z986⟩,⟨(R Z2055 u36 36),(R (R (R Z5313 u27 27) u90 90) u93 93),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2869,Z6716,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z421 65),(R Z4124 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1204 u32 32),(R (R Z4926 u78 78) u86 86),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2255,(R (R Z5420 u27 27) u93 93),Z2255,Z2255⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6863,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4340 u27 27),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 Z1640 96),(R Z5068 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u107 Z2446 107),(R Z5560 u93 93),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3471,(R Z7032 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,Z7419,(R u1 Z36 1)⟩,⟨Z879,(R Z4748 u78 78),Z879,Z879⟩,⟨Z1911,(R (R Z5211 u27 27) u86 86),Z1911,Z1911⟩,⟨(R Z2687 u36 36),Z5844,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u7 Z309 7),Z3966,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1023,Z4853,Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R (R Z5335 u90 90) u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2914,Z6749,Z2914,Z2914⟩⟩,⟨⟨Z459,Z4182,Z459,Z459⟩,⟨(R u121 Z1276 121),(R (R Z4951 u78 78) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2279 100),(R Z5461 u27 27),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3254,Z6889,Z3254,Z3254⟩⟩,⟨⟨Z663,(R Z4384 u93 93),Z663,Z663⟩,⟨(R u65 Z1703 65),(R Z5091 u27 27),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5581 u93 93),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3522,Z7069,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,Z7490,(R u65 Z71 65)⟩,⟨Z940,Z4767,Z940,Z940⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5231 u86 86) u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5861,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4020,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,Z4884,Z1088,Z1088⟩,⟨(R Z2157 u46 46),(R Z5377 u90 90),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2947 57),Z6787,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4249 u86 86),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1391 u92 92),(R Z5010 u78 78),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2336,(R Z5487 u27 27),Z2336,Z2336⟩,⟨Z3337,Z6918,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z733 71),Z4541,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1749 100),Z5143,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2550 121),Z5738,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,Z7107,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z181,Z3823,(R Z7625 u116 116),Z181⟩,⟨Z970,(R Z4788 u90 90),Z970,Z970⟩,⟨(R u71 Z2007 71),(R Z5291 u86 86),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2851,Z6083,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z362 71),Z4046,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),Z4900,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2224 107),(R Z5402 u90 90),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 Z3029 57),Z6814,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4296 u90 90),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1568,(R Z5044 u78 78),Z1568,Z1568⟩,⟨(R Z2427 u43 43),(R Z5503 u27 27),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3422,Z6955,Z3422,Z3422⟩⟩,⟨⟨(R Z779 u32 32),Z4644,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z5173,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2613,Z5774,Z2613,Z2613⟩,⟨Z3632,(R Z7165 u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,Z7316,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4712,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R (R Z5193 u27 27) u86 86) u90 90),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2664 u116 116),Z5826,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z267,Z3874,Z7831,Z267⟩,⟨(R u28 Z990 28),(R Z4812 u27 27),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u100 Z2062 100),(R (R Z5320 u27 27) u90 90),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2875,Z6724,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z428 65),(R Z4132 u27 27),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1213 96),(R (R Z4935 u78 78) u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2264 u36 36) u43 43),(R (R Z5425 u27 27) u93 93),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z6869,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z605,(R Z4348 u27 27),Z605,Z605⟩,⟨(R u1 Z1663 1),(R (R Z5073 u27 27) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,(R Z5565 u93 93),Z2461,Z2461⟩,⟨Z3489,Z7041,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,Z7440,(R u1 Z41 1)⟩,⟨Z887,(R Z4752 u90 90),Z887,Z887⟩,⟨Z1922,(R (R Z5216 u27 27) u86 86),Z1922,Z1922⟩,⟨(R Z2692 u36 36),Z5849,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3981 u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1032,Z4858,Z1032,Z1032⟩,⟨(R u121 Z2115 121),(R (R Z5339 u90 90) u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6760,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4192 u86 86) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 Z1302 28),(R (R Z4958 u27 27) u78 78),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2285 100),(R Z5466 u27 27),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6894,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4404 u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1720,(R Z5096 u27 27),Z1720,Z1720⟩,⟨(R u57 Z2509 57),(R Z5585 u93 93),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,Z7078,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3793,(R Z7510 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,(R Z4773 u86 86),Z945,Z945⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5261 u86 86),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2825,Z5866,Z2825,Z2825⟩⟩,⟨⟨Z334,Z4024,Z334,Z334⟩,⟨(R (R Z1102 u30 30) u54 54),Z4888,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2171,(R Z5381 u90 90),Z2171,Z2171⟩,⟨(R u121 Z2957 121),Z6794,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z531,(R (R Z4254 u27 27) u90 90),Z531,Z531⟩,⟨(R u28 Z1409 28),(R Z5019 u78 78),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5491 u27 27),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3355,Z6924,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),Z4562,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1753 100),Z5150,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2570,Z5745,Z2570,Z2570⟩,⟨Z3586,(R Z7116 u116 116),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3827,Z7639,(R u100 Z185 100)⟩,⟨Z974,(R Z4793 u90 90),Z974,Z974⟩,⟨(R u71 Z2016 71),(R Z5296 u86 86),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2855,Z6245,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z366 71),(R Z4080 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R (R Z4904 u78 78) u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2232 107),(R Z5406 u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z3048 121),Z6820,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4305 u90 90),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z5049 u78 78),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2431,(R Z5507 u27 27),Z2431,Z2431⟩,⟨Z3428,Z6976,Z3428,Z3428⟩⟩,⟨⟨(R Z784 u32 32),Z4654,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z5177,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2629,Z5778,Z2629,Z2629⟩,⟨Z3644,Z7173,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R Z7213 u116 116),(R u1 Z7 1)⟩,⟨(R u96 Z803 96),Z4676,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1849 100),Z5182,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2651,Z5783,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,Z7677,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z979 28),(R Z4798 u90 90),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2023 71),(R Z5304 u86 86),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2860,Z6653,Z2860,Z2860⟩⟩,⟨⟨Z386,(R Z4095 u78 78),Z386,Z386⟩,⟨(R u71 Z1175 71),(R Z4914 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2237 107),(R Z5411 u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 Z3059 121),(R Z6827 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z574,(R Z4311 u90 90),Z574,Z574⟩,⟨(R u96 Z1588 96),(R (R Z5057 u86 86) u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2437,(R Z5540 u93 93),Z2437,Z2437⟩,⟨Z3447,Z6988,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R Z7341 u116 116),(R u65 Z29 65)⟩,⟨Z859,(R Z4733 u78 78),Z859,Z859⟩,⟨Z1893,(R (R Z5202 u86 86) u90 90),Z1893,Z1893⟩,⟨Z2671,Z5835,Z2671,Z2671⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3879,(R Z7844 u116 116),(R (R Z294 u78 78) u86 86)⟩,⟨Z1008,(R Z4820 u93 93),Z1008,Z1008⟩,⟨Z2071,(R (R Z5325 u27 27) u90 90),Z2071,Z2071⟩,⟨Z2885,Z6731,Z2885,Z2885⟩⟩,⟨⟨Z446,Z4168,Z446,Z446⟩,⟨Z1227,(R (R Z4942 u78 78) u90 90),Z1227,Z1227⟩,⟨(R u107 (R u100 Z2270 100) 107),(R (R Z5430 u27 27) u93 93),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z6880,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4360 u27 27),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1689 65),(R Z5082 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5573 u93 93),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3503,Z7055,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,Z7475,(R u65 Z64 65)⟩,⟨(R Z913 u86 86),Z4760,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1931,(R (R Z5221 u27 27) u86 86),Z1931,Z1931⟩,⟨(R Z2743 u54 54),Z5854,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3989 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4866,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5369 u90 90),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2940 57),Z6767,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,(R Z4216 u86 86),Z493,Z493⟩,⟨Z1384,(R (R Z4963 u27 27) u78 78),Z1384,Z1384⟩,⟨Z2313,(R Z5471 u27 27),Z2313,Z2313⟩,⟨Z3318,(R Z6899 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),(R Z4416 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u36 36),(R Z5101 u27 27),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2535 121),Z5714,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,Z7086,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,(R Z7566 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R Z4779 u86 86),Z958,Z958⟩,⟨(R u7 Z1987 7),(R Z5267 u86 86),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2833,Z5871,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z339 7),Z4030,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z4893,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5395 u90 90),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6802,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z547,(R Z4274 u90 90),Z547,Z547⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),(R Z5036 u78 78),(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R u28 (R Z1417 u27 27) 28) u32 32)⟩,⟨Z2405,(R Z5496 u27 27),Z2405,Z2405⟩,⟨Z3380,Z6933,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z751 71),Z4584,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,Z5155,Z1763,Z1763⟩,⟨(R Z2586 u54 54),Z5764,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3606,Z7141,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7295,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4687,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1857 100),Z5186,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2657,Z5787,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R Z7728 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z983,(R Z4805 u27 27),Z983,Z983⟩,⟨Z2050,(R Z5310 u86 86),Z2050,Z2050⟩,⟨Z2865,Z6713,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z398 1),(R Z4112 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,(R Z4920 u78 78),Z1198,Z1198⟩,⟨(R u107 Z2241 107),(R Z5415 u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u28 Z3081 28),Z6849,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4328 u27 27),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1605 u93 93),(R Z5063 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2441,(R Z5548 u93 93),Z2441,Z2441⟩,⟨Z3458,Z7021,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,Z7366,(R u65 Z33 65)⟩,⟨Z873,(R Z4744 u78 78),Z873,Z873⟩,⟨Z1902,(R (R Z5206 u86 86) u90 90),Z1902,Z1902⟩,⟨Z2679,Z5840,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z304 7),Z3884,(R Z7851 u116 116),(R u7 Z304 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z4825 u93 93),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u100 Z2075 100),(R (R Z5332 u90 90) u93 93),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6744,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z456,Z4179,Z456,Z456⟩,⟨(R u57 Z1242 57),(R (R Z4948 u78 78) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 (R u100 Z2276 100) 107),(R Z5458 u27 27),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨(R Z3233 u64 64),Z6886,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z653,(R Z4366 u27 27),Z653,Z653⟩,⟨(R u65 Z1698 65),(R Z5086 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,(R Z5578 u93 93),Z2489,Z2489⟩,⟨Z3517,Z7064,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R Z7484 u116 116),(R u65 Z68 65)⟩,⟨Z917,Z4764,Z917,Z917⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5228 u86 86) u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2761,Z5858,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z326 71),(R Z3996 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,Z4881,Z1077,Z1077⟩,⟨Z2138,(R Z5374 u90 90),Z2138,Z2138⟩,⟨(R u57 Z2944 57),Z6773,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4244 u86 86),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1388 u92 92),(R (R Z4975 u78 78) u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2321,(R Z5483 u27 27),Z2321,Z2321⟩,⟨Z3323,Z6905,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z722 7),Z4532,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1741 100),Z5138,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2544 121),Z5733,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,Z7094,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3809,Z7612,(R Z164 u36 36)⟩,⟨Z967,(R Z4783 u86 86),Z967,Z967⟩,⟨(R u7 Z1995 7),(R Z5275 u86 86),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,Z6047,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z343 7),Z4040,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z4897,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2220 107),(R Z5399 u90 90),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3018,Z6807,Z3018,Z3018⟩⟩,⟨⟨Z553,(R Z4288 u90 90),Z553,Z553⟩,⟨(R Z1470 u30 30),(R Z5040 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2417,(R Z5500 u27 27),Z2417,Z2417⟩,⟨Z3386,Z6940,Z3386,Z3386⟩⟩,⟨⟨Z771,Z4632,Z771,Z771⟩,⟨(R (R Z1789 u36 36) u43 43),Z5170,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5771,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3612,(R Z7150 u116 116),Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z7303,(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4700,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1866 100),Z5190,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2661 u116 116),Z5822,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z247,Z3866,(R Z7825 u116 116),Z247⟩,⟨(R u28 Z987 28),(R Z4809 u27 27),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2056 u36 36),(R (R Z5316 u27 27) u90 90),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2872,Z6717,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z422 65),(R Z4126 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1205,(R (R Z4927 u78 78) u86 86),Z1205,Z1205⟩,⟨Z2258,(R (R Z5421 u27 27) u93 93),Z2258,Z2258⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z6865,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4342 u27 27),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5070 u86 86),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2451,(R Z5562 u93 93),Z2451,Z2451⟩,⟨Z3472,Z7033,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R Z7421 u116 116),(R u1 Z38 1)⟩,⟨Z881,(R Z4749 u78 78),Z881,Z881⟩,⟨Z1919,(R (R Z5212 u27 27) u86 86),Z1919,Z1919⟩,⟨(R Z2689 u36 36),Z5845,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z310 7),(R Z3976 u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1025,Z4854,Z1025,Z1025⟩,⟨(R u57 Z2091 57),(R (R Z5336 u90 90) u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6752,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z470,Z4183,Z470,Z470⟩,⟨(R u121 Z1277 121),(R (R (R Z4952 u27 27) u78 78) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2281,(R Z5462 u27 27),Z2281,Z2281⟩,⟨Z3255,Z6890,Z3255,Z3255⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4392 u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5092 u27 27),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2505 u128 128),(R Z5582 u93 93),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3525,Z7070,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z87,Z3786,(R Z7499 u116 116),Z87⟩,⟨(R Z941 u27 27),(R (R Z4768 u86 86) u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1973 u118 118),(R (R Z5232 u86 86) u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5862,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4021,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4885,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2159 u46 46),(R Z5378 u90 90),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2948 57),Z6789,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z525,(R Z4251 u86 86),Z525,Z525⟩,⟨(R Z1392 u92 92),(R Z5015 u78 78),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2339,(R Z5488 u27 27),Z2339,Z2339⟩,⟨Z3351,Z6919,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),Z4544,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1750 100),Z5145,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2551 121),Z5741,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3581,Z7110,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3824,Z7626,(R u100 Z182 100)⟩,⟨Z971,(R Z4789 u90 90),Z971,Z971⟩,⟨(R u71 Z2010 71),(R Z5292 u86 86),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2852,(R Z6095 u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z363 71),Z4048,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z4901,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2226 107),(R Z5403 u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z3045 121),Z6815,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4298 u90 90),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1569,(R Z5045 u78 78),Z1569,Z1569⟩,⟨(R u107 Z2428 107),(R Z5504 u27 27),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3424,(R Z6957 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z780,Z4646,Z780,Z780⟩,⟨(R u100 Z1794 100),Z5174,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2619,Z5775,Z2619,Z2619⟩,⟨Z3633,(R Z7168 u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z7318 u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4713,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R (R Z5194 u86 86) u90 90) u93 93),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2665,Z5830,Z2665,Z2665⟩⟩,⟨⟨Z268,Z3875,(R Z7832 u116 116),Z268⟩,⟨Z993,(R Z4815 u93 93),Z993,Z993⟩,⟨(R u100 Z2067 100),(R (R Z5321 u27 27) u90 90),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2876,Z6725,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z430 65),(R Z4136 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1215,(R (R Z4936 u78 78) u86 86),Z1215,Z1215⟩,⟨(R (R Z2266 u36 36) u43 43),(R (R Z5426 u27 27) u93 93),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6870,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z609,(R Z4350 u27 27),Z609,Z609⟩,⟨(R u1 Z1666 1),(R Z5077 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z5567 u93 93),Z2463,Z2463⟩,⟨Z3491,Z7049,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z7442 u116 116),(R u1 Z44 1)⟩,⟨Z894,(R Z4753 u27 27),Z894,Z894⟩,⟨Z1923,(R (R Z5217 u27 27) u86 86),Z1923,Z1923⟩,⟨Z2719,Z5850,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),(R Z3983 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1038,Z4861,Z1038,Z1038⟩,⟨(R u121 Z2117 121),(R Z5363 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6761,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4196 u27 27) u86 86),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1313 u30 30),(R (R Z4959 u27 27) u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u100 Z2286 100),(R Z5467 u27 27),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6895,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z705,(R Z4408 u93 93),Z705,Z705⟩,⟨Z1729,(R Z5097 u27 27),Z1729,Z1729⟩,⟨(R u57 Z2512 57),(R Z5586 u93 93),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R Z7080 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3795,Z7511,(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,(R Z4774 u86 86),Z947,Z947⟩,⟨Z1977,(R Z5262 u86 86),Z1977,Z1977⟩,⟨Z2826,Z5867,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),Z4025,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,Z4889,Z1129,Z1129⟩,⟨Z2177,(R Z5390 u90 90),Z2177,Z2177⟩,⟨(R u121 Z2961 121),Z6795,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4255 u27 27) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u28 Z1410 28),(R Z5020 u78 78),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5492 u27 27),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3357,Z6925,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z745 71),Z4564,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1754 100),Z5151,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2576,Z5746,Z2576,Z2576⟩,⟨Z3589,Z7117,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3828,(R Z7641 u116 116),(R u100 Z186 100)⟩,⟨(R u28 Z975 28),(R Z4794 u90 90),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2018 71),(R Z5297 u86 86),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2856,Z6249,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z367 71),(R Z4084 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R (R Z4905 u78 78) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2233 107),(R Z5407 u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z3055 121),Z6822,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z564,(R Z4306 u90 90),Z564,Z564⟩,⟨(R Z1579 u27 27),(R Z5052 u78 78),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u107 Z2432 107),(R Z5508 u27 27),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3430,Z6977,Z3430,Z3430⟩⟩,⟨⟨(R u96 Z790 96),Z4662,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u107 Z1805 107),Z5178,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2632,Z5779,Z2632,Z2632⟩,⟨Z3645,Z7184,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42366 ok42366)
