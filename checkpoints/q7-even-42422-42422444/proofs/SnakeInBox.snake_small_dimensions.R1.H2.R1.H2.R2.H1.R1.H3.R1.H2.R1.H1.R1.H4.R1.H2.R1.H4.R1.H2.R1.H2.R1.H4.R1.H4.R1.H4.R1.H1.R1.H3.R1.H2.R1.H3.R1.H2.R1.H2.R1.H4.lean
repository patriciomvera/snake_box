import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s27664 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963886877550231636) (lf 90117) (lf 90117)) (node (lf 99517413499043) (lf 864793389747929146) (lf 99517413499043) (lf 99517413499043)) (node (lf 14295867589) (lf 7231790286609372577804) (lf 14295867589) (lf 14295867589)) (lf 811091)) (node (node (lf 1400971) (lf 864776897073512476) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 1053958869493825620) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 7010555464011580047382) (lf 7449747535) (lf 7449747535)) (lf 3211543)) (node (node (lf 14161191059) (lf 1008922871206674472) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 1103490770289606676) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641470535) (lf 8191327250706466537534) (lf 52232641470535) (lf 52232641470535)) (lf 3211591)) (node (node (lf 6862900449933387776138) (lf 7527091336166825705524) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 1103492972534120516) (lf 34638576050203) (lf 34638576050203)) (lf 6510338129) (lf 85771235426332))) (node (node (node (lf 1597575) (lf 123154362990688) (lf 1597575) (lf 1597575)) (node (lf 95668720124038) (lf 918839883811356736) (lf 95668720124038) (lf 95668720124038)) (node (lf 14564335815) (lf 6051225687487578062860) (lf 14564335815) (lf 14564335815)) (lf 2007221)) (node (node (lf 7527046280383705464964) (lf 85769960849436) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1053965466160939104) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 7969849208440028119066) (lf 16040845519) (lf 16040845519)) (lf 3162407)) (node (node (lf 99516339626117) (lf 8456699944) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 1103473179177041956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 135804116066455) (lf 3211601)) (node (node (lf 4228112407) (lf 918833288486420532) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148527) (lf 6789032397843495747592) (lf 34638576148527) (lf 34638576148527)) (lf 195719848542244) (lf 117657073008680))) (node (node (node (lf 4630683653) (lf 128652189565034) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 1053947873035337792) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 7674737324360576057356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1999084)) (node (node (lf 1433739) (lf 819754091852234792) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 1103472077786349576) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206673) (lf 8191237164420267802660) (lf 15101206673) (lf 15101206673)) (lf 3522861)) (node (node (lf 118209782145171) (lf 7084387488397454164012) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 1103489671985922086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8120901717) (lf 3391845)) (node (node (lf 12953297041) (lf 98964100399156) (lf 12953297041) (lf 12953297041)) (node (lf 864796144030826654) (lf 6272631650169745866760) (lf 864796144030826654) (lf 864796144030826654)) (lf 131407411962027) (lf 94567329153068))) (node (node (node (lf 581639) (lf 774704904660156444) (lf 581639) (lf 581639)) (node (lf 8633913990596238000266) (lf 1053954471044661324) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920104460) (lf 7969849205141493235732) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3547567)) (node (node (lf 9731940489) (lf 100063611633704) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 1103473177566429196) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369477) (lf 6789194546121779052586) (lf 48933972369477) (lf 48933972369477)) (lf 3359035)) (node (node (lf 5973155849) (lf 954857687458938924) (lf 5973155849) (lf 5973155849)) (node (lf 3825639465) (lf 1103496269726875696) (lf 3825639465) (lf 3825639465)) (lf 69825364418639) (lf 3482023)) (node (node (lf 11476967587) (lf 954863184614424630) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 8781442887394336833544) (lf 14161584323) (lf 14161584323)) (lf 13503584176538181550126) (lf 918836587893719098)))) (node (node (node (node (lf 286731) (lf 116557293224020) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 918836586618650682) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630279) (lf 7969660049559096819724) (lf 1630279) (lf 1630279)) (lf 2023669)) (node (node (lf 80999653353768227677749252) (lf 918820094346887196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 1008923972731666518) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 7674701301061115166742) (lf 6375989319) (lf 6375989319)) (lf 3195163)) (node (node (lf 12013756563) (lf 1008923970718318632) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1103472078725873686) (lf 99517816152213) (lf 99517816152213)) (lf 103367511405016791359471638) (lf 3342663)) (node (node (lf 156132597514252) (lf 819754096684089396) (lf 156132597514252) (lf 156132597514252)) (node (lf 105015911276699) (lf 1103512763743715396) (lf 105015911276699) (lf 105015911276699)) (lf 15101272273) (lf 954848891969896476))) (node (node (node (lf 1335443) (lf 123154631475296) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 7896161332227578953792) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630345) (lf 7010501415318493364236) (lf 1630345) (lf 1630345)) (lf 8121147479)) (node (node (lf 647185) (lf 1053928082765594652) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 8456552548) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502292496) (lf 7010510435711887654948) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3309863)) (node (node (lf 810733704834072708) (lf 7822230229749414133804) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091735) (lf 1103486373316771876) (lf 105015777091735) (lf 105015777091735)) (lf 9076770979996205891734) (lf 3375445)) (node (node (lf 1302679) (lf 954862083894837300) (lf 1302679) (lf 1302679)) (node (lf 96114251527134608588390430) (lf 5534689829625983565832) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 61029808136231) (lf 9060679720))) (node (node (node (lf 11074084997) (lf 8456699915) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 1053947874377547840) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980291) (lf 7969669061156398088212) (lf 13758980291) (lf 13758980291)) (lf 69826438225983)) (node (node (lf 1695879) (lf 963869282075574312) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681310224) (lf 1103483072902791176) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5839167571) (lf 7453277330577507614758) (lf 5839167571) (lf 5839167571)) (lf 3309873)) (node (node (lf 963870385950048390) (lf 7822284272944942678060) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772813353) (lf 1103500667102363686) (lf 31339772813353) (lf 31339772813353)) (lf 15101272279) (lf 3539301)) (node (node (lf 105563720745104) (lf 98964503199796) (lf 105563720745104) (lf 105563720745104)) (node (lf 106115691389105) (lf 6272640657369000624136) (lf 106115691389105) (lf 106115691389105)) (lf 1071986469458493610) (lf 1008905281906409524))) (node (node (node (lf 1630343) (lf 7527082315773431414812) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 963886875201421396) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 7010456384819777716246) (lf 130305886871693) (lf 130305886871693)) (lf 3326217)) (node (node (lf 1187977) (lf 102262634922024) (lf 1187977) (lf 1187977)) (node (lf 12148170915) (lf 1103486371706159116) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 7674674290458467172394) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3506491)) (node (node (lf 32437673631771) (lf 1008900881242652716) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524816023593) (lf 1103486374658949176) (lf 66524816023593) (lf 66524816023593)) (lf 12913288357382309134366) (lf 3539315)) (node (node (lf 12013854883) (lf 963870383869182006) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 7969849198544423469064) (lf 15235342531) (lf 15235342531)) (lf 131407344681134) (lf 102263642112058)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557561708628) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 963872582892437562) (lf 1368103) (lf 1368103)) (node (lf 12027736550504854511622) (lf 6124994649384040972300) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2023651)) (node (node (lf 95118293082253) (lf 954848889755303964) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 117656200724566) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 7674728322658879438870) (lf 14027448519) (lf 14027448519)) (lf 3326235)) (node (node (lf 3557007381) (lf 123153356161064) (lf 3557007381) (lf 3557007381)) (node (lf 9002839869819446395028) (lf 1103486372377247766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 122610110881943) (lf 3260747)) (node (node (lf 10537361549) (lf 7822284277342989189172) (lf 10537361549) (lf 10537361549)) (node (lf 104466155454618) (lf 1103500669518282826) (lf 104466155454618) (lf 104466155454618)) (lf 7181475939) (lf 85769960259595))) (node (node (node (lf 1089541) (lf 9060728932) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 963875881427320896) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564237449) (lf 6789167508031340363788) (lf 14564237449) (lf 14564237449)) (lf 8523800631)) (node (node (lf 647215) (lf 837764092583575592) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 128650914381926) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 7010528450110397169700) (lf 14027448525) (lf 14027448525)) (lf 3195179)) (node (node (lf 7822230220957683957892) (lf 810742497772208172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841239) (lf 1103496268921569316) (lf 105015642841239) (lf 105015642841239)) (lf 53332287348821) (lf 3490133)) (node (node (lf 12819095707) (lf 963869283015376948) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405471) (lf 7969660047360073564168) (lf 106115691405471) (lf 106115691405471)) (lf 1925227) (lf 8456044555))) (node (node (node (lf 13221601413) (lf 954848888546983964) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 963882478497087564) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772246211) (lf 7969732111551181389844) (lf 15772246211) (lf 15772246211)) (lf 991329)) (node (node (lf 7600842271574581133446) (lf 98964099989544) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 1103492968507588616) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 7231952430489609371686) (lf 14295916739) (lf 14295916739)) (lf 3424565)) (node (node (lf 3825393685) (lf 864785694508711980) (lf 3825393685) (lf 3825393685)) (node (lf 4362543159) (lf 1103483075184492586) (lf 4362543159) (lf 4362543159)) (lf 14966939803) (lf 3391851)) (node (node (lf 123158188490896) (lf 8265006136212335362102) (lf 123158188490896) (lf 123158188490896)) (node (lf 106115624272048) (lf 7453232278088559411208) (lf 106115624272048) (lf 106115624272048)) (lf 15906726061) (lf 98965107228724))) (node (node (node (lf 9740061023700435124228) (lf 810733703289798684) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351106279510458380) (lf 1008922871475208276) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 936861435992506508) (lf 6789140491931134230550) (lf 936861435992506508) (lf 936861435992506508)) (lf 3293453)) (node (node (lf 14027202705) (lf 1008911876090232872) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 1103464382010146836) (lf 12282388627) (lf 12282388627)) (node (lf 1098997070630109380) (lf 8781478938181588418608) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3277119)) (node (node (lf 10404224882845061103626) (lf 94566053871660) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105565532897460) (lf 1103500668310323256) (lf 105565532897460) (lf 105565532897460)) (lf 123710025162959) (lf 3449251)) (node (node (lf 8338730055520019054755) (lf 100063612010550) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 5534689831825006821388) (lf 1613893) (lf 1613893)) (lf 1958065) (lf 105561169854475)))) (node (node (node (node (lf 1335429) (lf 117656200593419) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 102263037919290) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027382981) (lf 7231799293808627335180) (lf 14027382981) (lf 14027382981)) (lf 1859763)) (node (node (lf 112711552835717) (lf 963856090218020892) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 123153356193888) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 6272640667264605274138) (lf 14966972619) (lf 14966972619)) (lf 3490077)) (node (node (lf 46732801187861) (lf 8053899304) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 1103500666028621846) (lf 31339772698647) (lf 31339772698647)) (lf 122609976631447) (lf 3457357)) (node (node (lf 1302559) (lf 864790092555223092) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1103503968992739416) (lf 1564735) (lf 1564735)) (lf 15772442819) (lf 100059182333963))) (node (node (node (lf 4630585349) (lf 9329115238) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 1008911878103760960) (lf 31338833158153) (lf 31338833158153)) (node (lf 1777801) (lf 7231952416195958210572) (lf 1777801) (lf 1777801)) (lf 16577650871)) (node (node (lf 1302673) (lf 94564711235624) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1103458883646619656) (lf 16040583343) (lf 16040583343)) (node (lf 1712333) (lf 7674638258362913259556) (lf 1712333) (lf 1712333)) (lf 3391789)) (node (node (lf 3691241495) (lf 7084369473998944649260) (lf 3691241495) (lf 3691241495)) (node (lf 7010591510958326464662) (lf 1103475378334548006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510288983) (lf 3318163)) (node (node (lf 14966841503) (lf 1008905280631341108) (lf 14966841503) (lf 14966841503)) (node (lf 7084410014100092207262) (lf 7010438362724686807048) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1630363545429098538) (lf 94567060668460))) (node (node (node (lf 1105927) (lf 85770363011100) (lf 1105927) (lf 1105927)) (node (lf 129205167022243) (lf 112158239916108) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921869) (lf 7305739396888977145876) (lf 44535388921869) (lf 44535388921869)) (lf 3187075)) (node (node (lf 5435957261) (lf 918834384642424872) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 1103512759717183496) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 7969822193439333613606) (lf 14430134419) (lf 14430134419)) (lf 3359031)) (node (node (lf 5973155863) (lf 7896161321232462676012) (lf 5973155863) (lf 5973155863)) (node (lf 8120639543) (lf 1103486374122078256) (lf 8120639543) (lf 8120639543)) (lf 14094516378) (lf 3539307)) (node (node (lf 2886000675) (lf 918834387595395126) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 6789167505832317108232) (lf 5033746499) (lf 5033746499)) (lf 1957999) (lf 100064618807350))) (node (node (node (lf 352267) (lf 837755301054070812) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 116556689080404) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 6272640665065582018582) (lf 1695823) (lf 1695823)) (lf 3244303)) (node (node (lf 5570224147) (lf 1008918473160097832) (lf 5570224147) (lf 5570224147)) (node (lf 29140480991253) (lf 1103478675661520916) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 8191246182614638837816) (lf 1761367) (lf 1761367)) (lf 3178821)) (node (node (lf 10537361555) (lf 1053936878858616876) (lf 10537361555) (lf 10537361555)) (node (lf 12886417590) (lf 1103490773108179006) (lf 12886417590) (lf 12886417590)) (lf 1008928926440472734) (lf 3187075)) (node (node (lf 55528357437477) (lf 1053942376416755766) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953868503918561476612) (lf 6272559594774731063308) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 130857723101360) (lf 105562445430848))))) (node (node (node (node (node (lf 286725) (lf 1008922874092453972) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 864793389882146874) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758931077) (lf 7305577262904345001996) (lf 13758931077) (lf 13758931077)) (lf 811059)) (node (node (lf 1663115) (lf 864776898415689756) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 116556689244244) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 7010591492808599076886) (lf 5302214727) (lf 5302214727)) (lf 3227927)) (node (node (lf 10403111059) (lf 116555078336552) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112755220) (lf 1103496267847827476) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 65427317907527) (lf 3227975)) (node (node (lf 1286173) (lf 7896026217641687826484) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629418) (lf 1103496271069052996) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 6510288977) (lf 810733703893778460))) (node (node (node (lf 1204363) (lf 123153356161035) (lf 1204363) (lf 1204363)) (node (lf 100066766635142) (lf 8633995066380284166208) (lf 100066766635142) (lf 100066766635142)) (node (lf 1712327) (lf 6493947545257412608012) (lf 1712327) (lf 1712327)) (lf 2023543)) (node (node (lf 7527046286980976582794) (lf 85770363502620) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 1053965466563592288) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 6272640672762163413028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3211559)) (node (node (lf 117108525670533) (lf 6715425585324827770924) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 1103475378200330276) (lf 101717107957927) (lf 101717107957927)) (lf 9076798002144061571270) (lf 3244369)) (node (node (lf 6375596055) (lf 7896161325630509187124) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148511) (lf 7231754255613330292744) (lf 34638576148511) (lf 34638576148511)) (lf 1603336999258325028) (lf 123154631229480))) (node (node (node (lf 4630814725) (lf 128651317035019) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 105561170165824) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328513094792527882) (lf 6124994653782087483412) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8523735135)) (node (node (lf 1695883) (lf 864790088797028392) (lf 1695883) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 1103473177297993736) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1712273) (lf 6494019617145101828134) (lf 1712273) (lf 1712273)) (lf 3178801)) (node (node (lf 118209782210711) (lf 837764096744439852) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 1103490771497566246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8120967257) (lf 3424613)) (node (node (lf 15100780689) (lf 98964503052340) (lf 15100780689) (lf 15100780689)) (node (lf 860289795624386718) (lf 6493992579054663139336) (lf 860289795624386718) (lf 860289795624386718)) (lf 131407411765419) (lf 864790088797028359))) (node (node (node (lf 1122439) (lf 774704905868115996) (lf 1122439) (lf 1122439)) (node (lf 8633913991695749628042) (lf 1053954471447314508) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495237412451287052) (lf 8191237155624174780436) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3178761)) (node (node (lf 1187981) (lf 100064014286888) (lf 1187981) (lf 1187981)) (node (lf 3959840787) (lf 1103475376589717516) (lf 3959840787) (lf 3959840787)) (node (lf 48933972254741) (lf 7969786166841337839658) (lf 48933972254741) (lf 48933972254741)) (lf 3391803)) (node (node (lf 1261056277933637652) (lf 963864884968865836) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 66524279119913) (lf 1103500667773452336) (lf 66524279119913) (lf 66524279119913)) (lf 12913153249393488019486) (lf 3359091)) (node (node (lf 12013838499) (lf 954863185017077814) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 7453313342881852227592) (lf 15235326147) (lf 15235326147)) (lf 110621361574202983892762670) (lf 102263910350906)))) (node (node (node (node (lf 548875) (lf 116556286296075) (lf 548875) (lf 548875)) (node (lf 98967120789636) (lf 918836587021303866) (lf 98967120789636) (lf 98967120789636)) (node (lf 12027664488512300269574) (lf 8191020978444014092300) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2007267)) (node (node (lf 81000833945388945089052676) (lf 7896161312436369653788) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 117655798054998) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 7969849206241004863510) (lf 7449731143) (lf 7449731143)) (lf 3244315)) (node (node (lf 14161240211) (lf 117655797940264) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 1103473178237517846) (lf 101716973625493) (lf 101716973625493)) (lf 119311441748167) (lf 3162443)) (node (node (lf 1279038238836817932) (lf 837768494790950964) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911211163) (lf 1103496271203270726) (lf 105015911211163) (lf 105015911211163)) (lf 123709958062288) (lf 954848892238331932))) (node (node (node (lf 1597587) (lf 9060679780) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 954868680830386240) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564335813) (lf 7231862344203410636812) (lf 14564335813) (lf 14564335813)) (lf 8121147447)) (node (node (lf 385035) (lf 1053928083168247836) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 128650914381924) (lf 12819243183) (lf 12819243183)) (node (lf 1513254010252525584) (lf 7231871364596804927524) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3326247)) (node (node (lf 954848892909928580) (lf 7896017206044386557996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505339063) (lf 1103489671851704356) (lf 135802505339063) (lf 135802505339063)) (lf 9076798002144061472918) (lf 3391829)) (node (node (lf 1564831) (lf 954862085102796852) (lf 1564831) (lf 1564831)) (node (lf 96114251522628260181950494) (lf 6051198663690790535176) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 13208400242012121219142) (lf 8053391371))) (node (node (node (lf 13221568645) (lf 9329164408) (lf 13221568645) (lf 13221568645)) (node (lf 102816082665643) (lf 105561572966464) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206375243971) (lf 6125057704176870785044) (lf 129206375243971) (lf 129206375243971)) (lf 1040505)) (node (node (lf 1433759) (lf 1008905279020367912) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 1103486371437723656) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933395) (lf 7969786164642314584102) (lf 5704933395) (lf 5704933395)) (lf 3326257)) (node (node (lf 963870386419851398) (lf 8265006130714777223212) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825655861) (lf 1103503965637296166) (lf 3825655861) (lf 3825655861)) (lf 15101272277) (lf 3359079)) (node (node (lf 123155906789520) (lf 837769592960401462) (lf 123155906789520) (lf 123155906789520)) (node (lf 12953575609) (lf 6494001586253917896712) (lf 12953575609) (lf 12953575609)) (lf 1062978719843958954) (lf 98965107179572))) (node (node (node (lf 1122313) (lf 810733701544968220) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 963886875335639124) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 6125057705276382412822) (lf 114912724033677) (lf 114912724033677)) (lf 3178765)) (node (node (lf 11879456905) (lf 102263037575208) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 1103489670241091596) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522401300) (lf 7969822195638356869162) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3522875)) (node (node (lf 32437539397651) (lf 1008900881376870444) (lf 32437539397651) (lf 32437539397651)) (node (lf 8120705081) (lf 1103489673193881656) (lf 8120705081) (lf 8120705081)) (lf 15101321431) (lf 3252619)) (node (node (lf 15235080355) (lf 963870384271835190) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 7453367386077380771848) (lf 14161633475) (lf 14161633475)) (lf 1958125) (lf 102263037575179)))) (node (node (node (node (lf 1106053) (lf 117656804851798) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 1008908579166224442) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 6493929530858903093260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023635)) (node (node (lf 112711552868493) (lf 8634031075386093895708) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 1053959968602800214) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 7674755344256643710998) (lf 14966989007) (lf 14966989007)) (lf 3391773)) (node (node (lf 5704491029) (lf 123153758814248) (lf 5704491029) (lf 5704491029)) (node (lf 1098977826827436180) (lf 1103489670912180246) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 135804250415303) (lf 3342667)) (node (node (lf 86322065875085) (lf 7896071253637961613364) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155389082) (lf 1103512764146368586) (lf 104466155389082) (lf 104466155389082)) (lf 7181492323) (lf 85771236081692))) (node (node (node (lf 872488965) (lf 8456536075) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 963875881829974080) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613961) (lf 7969759128750899150860) (lf 1613961) (lf 1613961)) (lf 7986798679)) (node (node (lf 81605370723245044590002182) (lf 864785690750451752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 128651317035110) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 7969759141945038684196) (lf 15101206735) (lf 15101206735)) (lf 3244331)) (node (node (lf 954862087519248516) (lf 810742498980167724) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 100617327796375) (lf 1103500666968145956) (lf 100617327796375) (lf 100617327796375)) (lf 66526426882133) (lf 3539285)) (node (node (lf 14966579355) (lf 963869284357554228) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372719) (lf 6051207670890045292552) (lf 106115691372719) (lf 106115691372719)) (lf 61030076604459) (lf 9329164328))) (node (node (node (lf 11074183301) (lf 85768618180636) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 963882478899740748) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 6789149498030877360148) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 991297)) (node (node (lf 1187857) (lf 98964502642728) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 1103496267042521096) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 7305739406784581795878) (lf 14295916691) (lf 14295916691)) (lf 3473717)) (node (node (lf 5972877333) (lf 864785694911365164) (lf 5972877333) (lf 5972877333)) (node (lf 66524816023607) (lf 1103500667370799146) (lf 66524816023607) (lf 66524816023607)) (lf 14899888330) (lf 3441003)) (node (node (lf 1335331) (lf 864791190724673590) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 7969741112153366380552) (lf 1597507) (lf 1597507)) (lf 1941709) (lf 98964502642699))) (node (node (node (lf 79174032212100) (lf 819740902141902876) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351104630041640972) (lf 1008922872817385556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062963875027697804) (lf 7010501420816051503126) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3326221)) (node (node (lf 1204243) (lf 105559827677224) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1103472078591655956) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070630109332) (lf 7969849220534656024624) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3309887)) (node (node (lf 102815008792731) (lf 94566456524844) (lf 102815008792731) (lf 102815008792731)) (node (lf 105565532897460) (lf 1103503966845255736) (lf 105565532897460) (lf 105565532897460)) (lf 123710025162911) (lf 3473785)) (node (node (lf 1351717) (lf 100064014663734) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 5682263784414951669772) (lf 55531042021443) (lf 55531042021443)) (lf 1941713) (lf 105562445381696)))) (node (node (node (node (lf 1597573) (lf 117657073336406) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 102262635282490) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564253893) (lf 7453160222693544607756) (lf 14564253893) (lf 14564253893)) (lf 1728691)) (node (node (lf 112711552966797) (lf 963856090620674076) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 123153758847072) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 6789149501329412243482) (lf 16040714443) (lf 16040714443)) (lf 3522845)) (node (node (lf 99516339626131) (lf 8456552488) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 1103503964563554326) (lf 34638307581975) (lf 34638307581975)) (lf 118211661586583) (lf 3490125)) (node (node (lf 2080595991) (lf 864790092957876276) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 1103512765085892696) (lf 35738356244535) (lf 35738356244535)) (lf 15772442787) (lf 100064886702120))) (node (node (node (lf 1409392645) (lf 9060728934) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061833) (lf 1053947873035321408) (lf 31339370061833) (lf 31339370061833)) (node (lf 972891882010476680) (lf 7453313345080875483148) (lf 972891882010476680) (lf 972891882010476680)) (lf 16577642678)) (node (node (lf 1433745) (lf 1053936877918584872) (lf 1433745) (lf 1433745)) (node (lf 8781505959783715651750) (lf 1103463281693196296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206733) (lf 7969786163542802956324) (lf 15101206733) (lf 15101206733)) (lf 3440941)) (node (node (lf 5838725143) (lf 819749696892747820) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651925158) (lf 1103478676869480486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8120901719) (lf 3342687)) (node (node (lf 12953313437) (lf 1008905281033994292) (lf 12953313437) (lf 12953313437)) (node (lf 864796144299327662) (lf 7969669054559328321544) (lf 864796144299327662) (lf 864796144299327662)) (lf 1630361895557480490) (lf 94566053412875))) (node (node (node (lf 73735) (lf 6641602571436743295004) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 112158642569292) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 7674674278363839266836) (lf 42336231399437) (lf 42336231399437)) (lf 3195139)) (node (node (lf 3288473609) (lf 963870381587218472) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 1103463281961631756) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 8191183122324250886182) (lf 1728707) (lf 1728707)) (lf 3408183)) (node (node (lf 3825377289) (lf 8265096202707324796972) (lf 3825377289) (lf 3825377289)) (node (lf 35737953542185) (lf 1103489672657010736) (lf 35737953542185) (lf 35737953542185)) (lf 122059885199514) (lf 3260783)) (node (node (lf 6644097059) (lf 918834387998048310) (lf 6644097059) (lf 6644097059)) (node (lf 6644359235) (lf 6789194527430081380360) (lf 6644359235) (lf 6644359235)) (lf 69826438324327) (lf 100064887242806))) (node (node (node (lf 614411) (lf 7527136358968959959068) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 116556286443604) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 6789149499130388987926) (lf 5436465227) (lf 5436465227)) (lf 3260687)) (node (node (lf 10134659219) (lf 112158239719464) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112869924) (lf 1103483073708097556) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775721031) (lf 7674755362948341383224) (lf 52232775721031) (lf 52232775721031)) (lf 3195205)) (node (node (lf 12550643867) (lf 1053936879261270060) (lf 12550643867) (lf 12550643867)) (node (lf 12886417588) (lf 1103496270666399806) (lf 12886417588) (lf 12886417588)) (lf 1843297) (lf 3219847)) (node (node (lf 55528894308389) (lf 1053942376819408950) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940561512599404548) (lf 6493920523659648335884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 974947) (lf 112159246712908))))) (node (node (node (node (node (lf 548869) (lf 116557293060180) (lf 548869) (lf 548869)) (node (lf 810742502000967812) (lf 864793391090106426) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14295801989) (lf 7453151215494289850380) (lf 14295801989) (lf 14295801989)) (lf 679987)) (node (node (lf 1155085) (lf 864776898818342940) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1008923970986836054) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 7969822184643240591382) (lf 6375989323) (lf 6375989323)) (lf 3277079)) (node (node (lf 12013723795) (lf 116556286296104) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 1103500665894404116) (lf 101716973740197) (lf 101716973740197)) (lf 52232641372183) (lf 3260743)) (node (node (lf 15944730714125) (lf 819754094939258932) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 1103500669115629636) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15101321433) (lf 810733704162213916))) (node (node (node (lf 1335435) (lf 123154631426144) (lf 1335435) (lf 1335435)) (node (lf 100067236438150) (lf 918839885153534016) (lf 100067236438150) (lf 100067236438150)) (node (lf 14027382921) (lf 6125057699778824273932) (lf 14027382921) (lf 14027382921)) (lf 8523817079)) (node (node (lf 7527046286980775231620) (lf 85769960865820) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 123153759010912) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 6494001601647080685604) (lf 1712209) (lf 1712209)) (lf 3227943)) (node (node (lf 117110136348821) (lf 7084360466799689891884) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 1103478676735262756) (lf 101717107957911) (lf 101717107957911)) (lf 8191327264458147414166) (lf 3293521)) (node (node (lf 6375858207) (lf 8265096207105371308084) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705591) (lf 7453115184498247565320) (lf 69823216705591) (lf 69823216705591)) (lf 195719848296484) (lf 9328951336))) (node (node (node (lf 9463472261) (lf 8456699911) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 105561572819008) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893214411) (lf 6789077440436839301140) (lf 13893214411) (lf 13893214411)) (lf 8523735103)) (node (node (lf 1302663) (lf 918833285130780712) (lf 1302663) (lf 1302663)) (node (lf 11215841098488869093392) (lf 1103475376321282056) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206673) (lf 6789167522324991524902) (lf 15101206673) (lf 15101206673)) (lf 3211569)) (node (node (lf 819742003734659206) (lf 837764097147093036) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515577) (lf 1103492970520854566) (lf 1515577) (lf 1515577)) (lf 123709622509781) (lf 3457381)) (node (node (lf 15101075613) (lf 1053941276905127988) (lf 15101075613) (lf 15101075613)) (node (lf 1581121) (lf 6789140484234552836104) (lf 1581121) (lf 1581121)) (lf 1071986469458690250) (lf 954862086109429812))) (node (node (node (lf 1237127) (lf 774704906270769180) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 112158642733132) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 7674755343157132083220) (lf 114912724082885) (lf 114912724082885)) (lf 3227913)) (node (node (lf 11879456909) (lf 864793387331960872) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 1103478675124649996) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522516036) (lf 7231952432688632627242) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3440955)) (node (node (lf 10330573028832359645192) (lf 963864886311043116) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 8120639541) (lf 1103503966308384816) (lf 8120639541) (lf 8120639541)) (lf 12913288357932668928030) (lf 3391859)) (node (node (lf 15235063971) (lf 8265105215404137693238) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 7969822176946659196936) (lf 13624729795) (lf 13624729795)) (lf 16040943823) (lf 102262634921995)))) (node (node (node (node (lf 286739) (lf 116557561659476) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 954865383637680186) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736546106338197510) (lf 8781316788803793485836) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007251)) (node (node (lf 81000834017446539126980612) (lf 8265096193911231774748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 117656200708182) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 8191210135125922136086) (lf 7449862223) (lf 7449862223)) (lf 3277083)) (node (node (lf 7748434236364146507923) (lf 117656200593448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 1103478675795738646) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 119311441748119) (lf 3195211)) (node (node (lf 156132597465100) (lf 837768495193604148) (lf 156132597465100) (lf 156132597465100)) (node (lf 102816351084699) (lf 1103500669249847366) (lf 102816351084699) (lf 102816351084699)) (lf 1859683) (lf 85770967482396))) (node (node (node (lf 1597603) (lf 8053882891) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 954868682172563520) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712325) (lf 7969732107153134878732) (lf 1712325) (lf 1712325)) (lf 8523800679)) (node (node (lf 385031) (lf 85770363666460) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 128651317035108) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292496) (lf 6494019616045590200356) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3408169)) (node (node (lf 954862087519248530) (lf 8264952087519248678956) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107859607) (lf 1103490771363348516) (lf 101717107859607) (lf 101717107859607)) (lf 9076798001593970114710) (lf 3424597)) (node (node (lf 1826975) (lf 954862085505450036) (lf 1826975) (lf 1826975)) (node (lf 106115691405495) (lf 6789068426640514777096) (lf 106115691405495) (lf 106115691405495)) (lf 13208400242012121219110) (lf 9329115176))) (node (node (node (lf 10000375941) (lf 774704900767809564) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 954875279242330188) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772262603) (lf 6493992585651732906004) (lf 15772262603) (lf 15772262603)) (lf 1040481)) (node (node (lf 1695903) (lf 98962757812264) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 1103489669972656136) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 8781442903887011250214) (lf 14430150867) (lf 14430150867)) (lf 3375413)) (node (node (lf 7896026205551422750854) (lf 864785693166534700) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524279136309) (lf 1103512761730449446) (lf 66524279136309) (lf 66524279136309)) (lf 123159866687700) (lf 3408231)) (node (node (lf 123158188507292) (lf 837769594302578742) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575601) (lf 6789149491433807593480) (lf 12953575601) (lf 12953575601)) (lf 1941739) (lf 98964099989515))) (node (node (node (lf 2751537157) (lf 810733701679185948) (lf 2751537157) (lf 2751537157)) (node (lf 26941055082509) (lf 963886876543598676) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 6272631657866327261206) (lf 130305886822541) (lf 130305886822541)) (lf 3195149)) (node (node (lf 1450129) (lf 918839882200645672) (lf 1450129) (lf 1450129)) (node (lf 12550856883) (lf 1103490769752735756) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 7453313364872084783152) (lf 117112149942421) (lf 117112149942421)) (lf 3162431)) (node (node (lf 85231410240267290920763402) (lf 1008900882584829996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639529) (lf 1103490772705525816) (lf 8120639529) (lf 8120639529)) (lf 15101321423) (lf 3375481)) (node (node (lf 12013887651) (lf 1008906380142968886) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 7674728314962298044424) (lf 15235375299) (lf 15235375299)) (lf 16040960177) (lf 102263910547514)))) (node (node (node (node (lf 1138821) (lf 117657073287254) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 1008908579568877626) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430036163) (lf 6789077436038792790028) (lf 14430036163) (lf 14430036163)) (lf 2023603)) (node (node (lf 95118293049477) (lf 954848890963263516) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 1053959969005453398) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 6272631660065350516762) (lf 16040730831) (lf 16040730831)) (lf 3440925)) (node (node (lf 3556941829) (lf 8053882920) (lf 3556941829) (lf 3556941829)) (node (lf 1098979476296204436) (lf 1103492969447112726) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 119311441649815) (lf 3375437)) (node (node (lf 10537312397) (lf 8265006135112823734324) (lf 10537312397) (lf 10537312397)) (node (lf 102816283967642) (lf 1103500669920936016) (lf 102816283967642) (lf 102816283967642)) (lf 6913024067) (lf 85770967695388))) (node (node (node (lf 1409359877) (lf 9329164388) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061861) (lf 1008911876358930496) (lf 31339370061861) (lf 31339370061861)) (node (lf 1777873) (lf 7010555458514021908492) (lf 1777873) (lf 1777873)) (lf 7986798647)) (node (node (lf 1187979) (lf 954857684640038952) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 8456700006) (lf 12819226791) (lf 12819226791)) (node (lf 1712335) (lf 6789194542823244169252) (lf 1712335) (lf 1712335)) (lf 3260715)) (node (node (lf 1237015) (lf 810742499382820908) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1103503965503078436) (lf 105015642742935) (lf 105015642742935)) (lf 5973401685) (lf 3359063)) (node (node (lf 12819095703) (lf 963869284760207412) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372703) (lf 6124994647185017716744) (lf 106115691372703) (lf 106115691372703)) (lf 58830516477995) (lf 837764098019508268))) (node (node (node (lf 13221666949) (lf 1053928081825529884) (lf 13221666949) (lf 13221666949)) (node (lf 102816082649251) (lf 1008918474770874444) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 7969759133148945661972) (lf 1679437) (lf 1679437)) (lf 794689)) (node (node (lf 1140957193) (lf 837769590141796392) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 1103500665089097736) (lf 11879686289) (lf 11879686289)) (node (lf 1761491) (lf 7453313359374526644262) (lf 1761491) (lf 1761491)) (lf 3506485)) (node (node (lf 3825393673) (lf 918828890037256236) (lf 3825393673) (lf 3825393673)) (node (lf 3825655849) (lf 1103512761998884906) (lf 3825655849) (lf 3825655849)) (lf 14899888282) (lf 3457387)) (node (node (lf 2617548835) (lf 864791192066850870) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 8781397851398063046664) (lf 4765294659) (lf 4765294659)) (lf 1941677) (lf 837769595577647158))) (node (node (node (lf 106507) (lf 819740902544556060) (lf 106507) (lf 106507)) (node (lf 1351106279510409228) (lf 1008922873220038740) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062962225558880396) (lf 7231862349700968775702) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3162383)) (node (node (lf 1812111379) (lf 105561169854504) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1103473178103300116) (lf 12550824083) (lf 12550824083)) (node (lf 1098995421161226388) (lf 7453367412465659838520) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3350935)) (node (node (lf 10671595675) (lf 94566053888044) (lf 10671595675) (lf 10671595675)) (node (lf 105565532897460) (lf 1103512762938409016) (lf 105565532897460) (lf 105565532897460)) (lf 14967038159) (lf 3506553)) (node (node (lf 55528088969251) (lf 100063612026934) (lf 55528088969251) (lf 55528088969251)) (node (lf 55531042086981) (lf 6051198665889813790732) (lf 55531042086981) (lf 55531042086981)) (lf 1941681) (lf 105562176995392)))) (node (node (node (node (lf 1204359) (lf 123154631262304) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1053944575440011322) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630405) (lf 7674521151578461880332) (lf 1630405) (lf 1630405)) (lf 1108019663920054450)) (node (node (lf 6346382602072256233604) (lf 1008892086491807772) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 123153356210272) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 6494019610548032061466) (lf 14966972615) (lf 14966972615)) (lf 3359011)) (node (node (lf 117108525670547) (lf 128650914381864) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 1103483074110750746) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 122609976533143) (lf 3539277)) (node (node (lf 4228112411) (lf 918833286875807796) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956091) (lf 5460866824533992112136) (lf 69823350956091) (lf 69823350956091)) (lf 128658095751330) (lf 102263909990440))) (node (node (node (lf 2483134469) (lf 128651921129578) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606218145828) (lf 105561170149440) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1663051) (lf 7674674273965792755724) (lf 1663051) (lf 1663051)) (lf 1693419988264353848)) (node (node (lf 1695889) (lf 94566053412904) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1103464381204840456) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 7231952429390097743908) (lf 14027432081) (lf 14027432081)) (lf 3457325)) (node (node (lf 5838921751) (lf 819749698234925100) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 1103483074916057126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66526963769429) (lf 3514795)) (node (node (lf 15100797085) (lf 98964100382772) (lf 15100797085) (lf 15100797085)) (node (lf 864796144299327646) (lf 6272586614173472079880) (lf 864796144299327646) (lf 864796144299327646)) (lf 130307900137643) (lf 94567329103916))) (node (node (node (lf 188423) (lf 7822194192156302082076) (lf 188423) (lf 188423)) (node (lf 8633859947400709554314) (lf 112158239932492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 7969822183543728963604) (lf 44535388872717) (lf 44535388872717)) (lf 3227907)) (node (node (lf 5435957257) (lf 1008906378532012072) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 1103464381473275916) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 8781478932684030279718) (lf 1728659) (lf 1728659)) (lf 3424567)) (node (node (lf 5972860937) (lf 954857685848326188) (lf 5972860937) (lf 5972860937)) (node (lf 4362543157) (lf 1103490772168654896) (lf 4362543157) (lf 4362543157)) (lf 1826911) (lf 3285391)) (node (node (lf 87650737709102135901454371) (lf 7896161326730020814902) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13356277955) (lf 7453277314084833198088) (lf 13356277955) (lf 13356277955)) (lf 13503516619794991923246) (lf 100064618856502))) (node (node (node (lf 1155211) (lf 7822284264148849655836) (lf 1155211) (lf 1155211)) (node (lf 130303739125925) (lf 116556689096788) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465223) (lf 7969741119849947774998) (lf 5436465223) (lf 5436465223)) (lf 3293455)) (node (node (lf 10403094675) (lf 112158642372648) (lf 10403094675) (lf 10403094675)) (node (lf 1387139475112869908) (lf 1103486372243030036) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775720983) (lf 7969885257028256448574) (lf 52232775720983) (lf 52232775720983)) (lf 3227973)) (node (node (lf 12550660251) (lf 94566456688684) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 1103500668712976446) (lf 1531963) (lf 1531963)) (lf 53332690018385) (lf 3416479)) (node (node (lf 55528894341157) (lf 100064014827574) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758931139) (lf 6789068428839538032652) (lf 13758931139) (lf 13758931139)) (lf 974931) (lf 112159515148364))))) (node (node (node (node (node (lf 155659) (lf 116556286296071) (lf 155659) (lf 155659)) (node (lf 98967590576290) (lf 864793391492759610) (lf 98967590576290) (lf 98967590576290)) (node (lf 954875284410613892) (lf 7674512144379207122956) (lf 954875284410613892) (lf 954875284410613892)) (lf 1666396739890462770)) (node (node (lf 42334217805837) (lf 918820093944234012) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 1008923972329013334) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 7305766419586253045782) (lf 7449731147) (lf 7449731147)) (lf 3522841)) (node (node (lf 14161207443) (lf 116556688949288) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 1103503964429336596) (lf 101716973740181) (lf 101716973740181)) (lf 103367511432038939215151126) (lf 3293511)) (node (node (lf 156132597514260) (lf 819754096281436212) (lf 156132597514260) (lf 156132597514260)) (node (lf 1414162721943142426) (lf 1103503967650562116) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15101321425) (lf 819740903148535836))) (node (node (node (lf 1597579) (lf 123154363039840) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 918839885556187200) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1777863) (lf 6789140486433576091660) (lf 1777863) (lf 1777863)) (lf 8121147495)) (node (node (lf 253969) (lf 85770363519004) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 8053899364) (lf 11879702699) (lf 11879702699)) (node (lf 1513262256791076940) (lf 6789149506826970382372) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 3260711)) (node (node (lf 117110136283269) (lf 7527082324569524437036) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 1103483074781839396) (lf 105015777091751) (lf 105015777091751)) (lf 9076798002144061571222) (lf 3342673)) (node (node (lf 1302683) (lf 954862083760619572) (lf 1302683) (lf 1302683)) (node (lf 96111964126363120197550110) (lf 7674476113383164837896) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 56631493189671) (lf 128652189450280))) (node (node (node (lf 10000343173) (lf 9060728952) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1053947873974894656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 7010438369321756573716) (lf 129206509478091) (lf 129206509478091)) (lf 8523604031)) (node (node (lf 1433735) (lf 954862082686615592) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 1103478674856214536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 6789194543922755797030) (lf 1728595) (lf 1728595)) (lf 3244337)) (node (node (lf 963857191810515078) (lf 7527136367765052981292) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737953558581) (lf 1103496269055787046) (lf 35737953558581) (lf 35737953558581)) (lf 14564384981) (lf 3506533)) (node (node (lf 15101075601) (lf 1053941277307781172) (lf 15101075601) (lf 15101075601)) (node (lf 35738356228145) (lf 7010501413119470108680) (lf 35738356228145) (lf 35738356228145)) (lf 1071986469458690218) (lf 954862086377865268))) (node (node (node (lf 1368199) (lf 7084360458003596869660) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 8265105231896812109908) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 6272586621870053474326) (lf 112713566560397) (lf 112713566560397)) (lf 3293449)) (node (node (lf 14026940557) (lf 1008908577555300392) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 1103483073171226636) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522515988) (lf 7453313361573549899818) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3473723)) (node (node (lf 1269787) (lf 963864886713696300) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 1103512762401538096) (lf 4362543145) (lf 4362543145)) (lf 105785658228184424395685918) (lf 3506547)) (node (node (lf 11476983971) (lf 963870382527004726) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 8781478916191355863048) (lf 14161600707) (lf 14161600707)) (lf 16040943791) (lf 102263910498362)))) (node (node (node (node (lf 548899) (lf 116557293273172) (lf 548899) (lf 548899)) (node (lf 98967590576260) (lf 954865384040333370) (lf 98967590576260) (lf 98967590576260)) (node (lf 12027736550504384708614) (lf 6051207673089068548108) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2007219)) (node (node (lf 112709673787525) (lf 954848889621086236) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693858444) (lf 117655798071382) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 7453367393773962166294) (lf 14027448523) (lf 14027448523)) (lf 3293467)) (node (node (lf 1220629) (lf 123152013983784) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 1103483073842315286) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 122610110881991) (lf 3244363)) (node (node (lf 10537361557) (lf 7527136372163099492404) (lf 10537361557) (lf 10537361557)) (node (lf 104466155454634) (lf 1103503967784779846) (lf 104466155454634) (lf 104466155454634)) (lf 6913040483) (lf 85770967646236))) (node (node (node (lf 7158066364012550996100) (lf 9329115236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 954868682575216704) (lf 31339370061863) (lf 31339370061863)) (node (lf 1777861) (lf 6789149493632830849036) (lf 1777861) (lf 1777861)) (lf 8523800663)) (node (node (lf 385055) (lf 819749693805658152) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 8456700004) (lf 11745452199) (lf 11745452199)) (node (lf 1513262256791076880) (lf 6789167521225479897124) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3522857)) (node (node (lf 954862087049461892) (lf 810742497637990444) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669479) (lf 1103492970386636836) (lf 135802102669479) (lf 135802102669479)) (lf 1777753) (lf 3473749)) (node (node (lf 10671579287) (lf 8265105214304626065460) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405487) (lf 7010429355525432049672) (lf 106115691405487) (lf 106115691405487)) (lf 13208400238163494748198) (lf 9060728872))) (node (node (node (lf 11074117765) (lf 810733698323644444) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 954875279644983372) (lf 102815948431523) (lf 102815948431523)) (node (lf 15772278987) (lf 6789140490831622602772) (lf 15772278987) (lf 15772278987)) (lf 1040449)) (node (node (lf 1695919) (lf 98962892029992) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 1103490769484300296) (lf 12953460911) (lf 12953460911)) (node (lf 1745107) (lf 7010591501604692099110) (lf 1745107) (lf 1745107)) (lf 3391797)) (node (node (lf 1543675913) (lf 864785693300752428) (lf 1543675913) (lf 1543675913)) (node (lf 35737953558569) (lf 1103478677137915946) (lf 35737953558569) (lf 35737953558569)) (lf 14967005339) (lf 3359083)) (node (node (lf 123158188507280) (lf 837769594705231926) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953526449) (lf 7010510420318724866056) (lf 12953526449) (lf 12953526449)) (lf 15906726093) (lf 98965375615028))) (node (node (node (lf 2751602697) (lf 810733702887145500) (lf 2751602697) (lf 2751602697)) (node (lf 1351106279510458404) (lf 963886876946251860) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062963875027697860) (lf 6493992586751244533782) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3244301)) (node (node (lf 1712273) (lf 954868679756480552) (lf 1712273) (lf 1712273)) (node (lf 12282388643) (lf 1103492968776024076) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 7969822198936891752496) (lf 119311307415701) (lf 119311307415701)) (lf 3244351)) (node (node (lf 10404098780955983101962) (lf 1008900882987483180) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115288719541) (lf 1103496270263746616) (lf 106115288719541) (lf 106115288719541)) (lf 15101321375) (lf 3408249)) (node (node (lf 15235113123) (lf 1008906380545622070) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 7674755336560062316552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958097) (lf 105562176946240)))) (node (node (node (node (lf 1204357) (lf 117656804900950) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 102262635266106) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963883583311200390) (lf 7010438364923710062604) (lf 963883583311200390) (lf 963883583311200390)) (lf 1859795)) (node (node (lf 112710479093893) (lf 954848891365916700) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 117656200872022) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 6493992588950267789338) (lf 13893198023) (lf 13893198023)) (lf 3473693)) (node (node (lf 5704687637) (lf 8456536104) (lf 5704687637) (lf 5704687637)) (node (lf 1499191) (lf 1103496267982045206) (lf 1499191) (lf 1499191)) (lf 122609976631495) (lf 3440973)) (node (node (lf 86321998758028) (lf 864790091213045812) (lf 86321998758028) (lf 86321998758028)) (node (lf 855786745484361882) (lf 1103503968455868496) (lf 855786745484361882) (lf 855786745484361882)) (lf 6913024035) (lf 85771236130844))) (node (node (node (lf 2483101701) (lf 9060679782) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 1008911877701107776) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712265) (lf 7969786150348663422988) (lf 1712265) (lf 1712265)) (lf 7986667575)) (node (node (lf 1187975) (lf 1008900880973791272) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 128651317149802) (lf 16040452263) (lf 16040452263)) (node (lf 15101206735) (lf 7010555471708161441828) (lf 15101206735) (lf 15101206735)) (lf 3309867)) (node (node (lf 5838659603) (lf 6863008545114027376684) (lf 5838659603) (lf 5838659603)) (node (lf 135802505322647) (lf 1103512761596231716) (lf 135802505322647) (lf 135802505322647)) (lf 66526963769431) (lf 3277151)) (node (node (lf 14966579351) (lf 1008905279289163828) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309487) (lf 6789077433839769534472) (lf 105015911309487) (lf 105015911309487)) (lf 1630363545429098570) (lf 954857688062918700))) (node (node (node (lf 13221798021) (lf 85769960357916) (lf 13221798021) (lf 13221798021)) (node (lf 129205167055019) (lf 1008918475173527628) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921925) (lf 7969786154746709934100) (lf 44535388921925) (lf 44535388921925)) (lf 3162371)) (node (node (lf 3288473613) (lf 864791188308672552) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 1103503963624030216) (lf 12953460881) (lf 12953460881)) (node (lf 14430134467) (lf 7674674288259443916838) (lf 14430134467) (lf 14430134467)) (lf 3522869)) (node (node (lf 5972877321) (lf 918828890439909420) (lf 5972877321) (lf 5972877321)) (node (lf 66524279136297) (lf 1103483075587145776) (lf 66524279136297) (lf 66524279136297)) (lf 14899822746) (lf 3506539)) (node (node (lf 2885984291) (lf 864791192469504054) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 6494019600652427411464) (lf 5033730115) (lf 5033730115)) (lf 15906480301) (lf 1008906381418037302))) (node (node (node (lf 221195) (lf 837755300651417628) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 116556286427220) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027648652) (lf 7969732112650693017622) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3211535)) (node (node (lf 1812127763) (lf 105561572507688) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 1103475377126588436) (lf 1482805) (lf 1482805)) (node (lf 1098997070629994644) (lf 7674728341350577111096) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3547567)) (node (node (lf 102814874558611) (lf 94566456541228) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416630964) (lf 1103489673596534846) (lf 12416630964) (lf 12416630964)) (lf 14967038111) (lf 3539321)) (node (node (lf 29140078370853) (lf 100064014680118) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042021381) (lf 6124985642184786214924) (lf 55531042021381) (lf 55531042021381)) (lf 1712305) (lf 105561572507659)))) (node (node (node (node (lf 1335431) (lf 1053965467436007520) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 102263038083130) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13356277897) (lf 7969669056758351577100) (lf 13356277897) (lf 13356277897)) (lf 2007253)) (node (node (lf 7526974222789667537028) (lf 1008892086894460956) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 123153758863456) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 7010528444612839030810) (lf 16040714439) (lf 16040714439)) (lf 3195173)) (node (node (lf 117110136283283) (lf 128651317035048) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 1103500666297057306) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 135804653068439) (lf 3178833)) (node (node (lf 6375596059) (lf 918833288083767348) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956087) (lf 5534653800828964536328) (lf 69823350956087) (lf 69823350956087)) (lf 195719848542276) (lf 116557561364520))) (node (node (node (lf 4630618117) (lf 128650914381835) (lf 4630618117) (lf 4630618117)) (node (lf 10920724715757726105608) (lf 105561572802624) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12175202411205714526218) (lf 7969849200743446724620) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2007277)) (node (node (lf 1302667) (lf 94566456066088) (lf 1302667) (lf 1302667)) (node (lf 26941189365801) (lf 1103466580228128776) (lf 26941189365801) (lf 26941189365801)) (node (lf 1843409) (lf 7969822192339821985828) (lf 1843409) (lf 1843409)) (lf 3506477)) (node (node (lf 84023517546408279781031942) (lf 819749698637578284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 1103486373450989606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510288981) (lf 3375461)) (node (node (lf 15101075615) (lf 98964503035956) (lf 15101075615) (lf 15101075615)) (node (lf 864796144299262110) (lf 6125057697579801018376) (lf 864796144299262110) (lf 864796144299262110)) (lf 131407411962059) (lf 94567060717612))) (node (node (node (lf 319495) (lf 774704904525938716) (lf 319495) (lf 319495)) (node (lf 8633913991695816810634) (lf 112158642585676) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495239061920104516) (lf 7231979442191768993812) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3318163)) (node (node (lf 5436219409) (lf 100062269456424) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 1103472078054785036) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 7969849215037097885734) (lf 1744981) (lf 1744981)) (lf 3522871)) (node (node (lf 5973155861) (lf 954857687056285740) (lf 5973155861) (lf 5973155861)) (node (lf 66524816023605) (lf 1103492971191943216) (lf 66524816023605) (lf 66524816023605)) (lf 69825498701855) (lf 3309935)) (node (node (lf 11208532131) (lf 954863183406465078) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 7969786148149640167432) (lf 13624713411) (lf 13624713411)) (lf 13503584176538449985582) (lf 100064887291958))) (node (node (node (lf 1269899) (lf 7896071240443822080028) (lf 1269899) (lf 1269899)) (node (lf 130303739125901) (lf 1053958869091172436) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 7969759134248457289750) (lf 6376005711) (lf 6376005711)) (lf 3326223)) (node (node (lf 12013707411) (lf 963886874261880872) (lf 12013707411) (lf 12013707411)) (node (lf 11363446580124630417428) (lf 1103489670777962516) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48934106488855) (lf 8191246185913173721150) (lf 48934106488855) (lf 48934106488855)) (lf 3162439)) (node (node (lf 12550627475) (lf 7084369478396991160372) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 1103490773510832196) (lf 34638576115755) (lf 34638576115755)) (lf 6510338137) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 7527136375461634375738) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295802051) (lf 7010429357724455305228) (lf 14295802051) (lf 14295802051)) (lf 974899) (lf 112159246762060))))))
set_option maxRecDepth 524288 in
private def p27664 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9e1c0819d053a0e9a6b5c05f1ad534be0408d2e9a63020469840a580fa0292050c07d01410c4631083108627188418944538106114a113c067044d0896033822484c70204131425b8102096a12ec08104b9097e040825e9a170204685426181020982279c61f09e505160328144829701940a5414d80ca053204fc07d013d027603e809c814701f4051414980ca05220a3c065028d13de30f84f689e3187c27844f58c3e13d2187c621061d0c563108314861b1884186418180fe060268dc6211a35340e0338d029c5306547144db9857236e2353c0650d4d38b62cc802e9c57173c32046bd8ec21af2714c0e300fa027c260809c9b9f01946e74db380ca06a46d94e278bae11ba124c07704911bbe2c281cc882f01a420b468d8d061bba124c1710d1a0922712c5790d6b13542ac468d8d6a1a32379c7390de52f76117823317b91c4e37a8712844300ac203407380ce03a40398019056e0882711c1df1c430adc6c94e1f8352034270ec02d080d34360ef82088d631ac4124467b81023432059c67b016535e602280631af1349e0248d269c3703c424980d09c331a840464e178a9214a26d9cdb3028938560328db3028d384e1e281ce9c231bfc3314e0f8d121c02690c05b1a4138362d58e0b8eca1d322c0c71f0b0212ba704c3d91bd5086e10d80b29ad70a6c6b54e0781e2380a702c7010e1b1dec3864e0381020a9c0684e0185aa03426ffc0ed039515a632485689bfb0ae42f44dfb80ce0aa40684df5833a01dc6fa4df981da03426fbc2b30bd137d607b8df3863636626c2c3170447019c111467d806602322f0c0b30cfa1ce43af85e09a4308c46908d6a8cf319e405946758166361433a4df1804203426f7c0e301a119e633c866500e119fe33f80b29bdb089416c8317078a0e9a6f5c5b3088537a633a80b29adb35b410c4d219a420b223b2c77d0eca181a46ac39d11a9345e0298d168d531994363421b8d52086a378c75d0de135fe00880b31afe196a35bc7390d6d379e03281b70a22051a6efc19d00ee377a6f2c1e104151bf63b586fc9bc707841454de181f635ba384c6f50e11377e1d3816d0de61ce43474d539aa6370a350c6a101650816027827b03c2081233bc677016536061c080b31b0205b210fc1df043d356e07d80651ab53776332866e848b0e041224d5d80ce35726edc07904891b8e3be86e28d6b1d7435a4dd98e4e1bd43394dd78c96271a6eac0491a21224e0888117112536f66de8ab69aaf018c6ab4dd386160dda6e8c06501f6373e0d481449abb0aa46ae4dcd8cfa02ca6e5cdcb123d355e0238d568e571df43954dcb8c9624726e4c2df05f9371e16f83849b8b12ec2fc4dc385be0bea6e0c64b138936fe0d883c29b7b19445514dbb8ca62ada6c6c0e31b1936e624a80d08cbf038432f4d65817202fc6b24db790ca192c4314d6f80ca06d46b74db5861608126d9c0171aad36ae16f8daa9b6300a400b82088d6302cc6bf86b09b5f194c4a94dad83b216a410e46a58ed61a92332c76b0cc9366602e80b31b3204fa6d5c2fb1a9a0e12370c77f0dc136a60778589039d369e5238d978c962922362c6b10d8a0b12336c77b0cd9359e6b382c49ae7181c6b9873e9b1f1dec35846a99b2e1a92350c6750ef219aa32fc07d008a027232cc6a10d52196432f86630e0e363a6d2c6790165363e6c780708e071dac3814da38d521ce43834da1832a07226cfc3d90a0a104a362c77b0d8936760418d9b891e0342341c76b0d0536663418d978ed619e26cac1df1b27019c1104d91858e1b2632f86c89b1f001420649318bb624c26c6c07d032a359210fc2b500ce0c9c10f4d8b8eba1a326c4c1ab01a135de6bb86a09b0f1de435046898ef61a226c2c6590e3e12aa37fc7790dfd360e0598d818d1235fe3bd86769afb0f341df4d7b81720b626bcc0e100e51a9e07d81448d0b1a143ae86a69aef1de43314d7583560efa6b9c77f0ec5083e040820e9ae3197c35447518efa1d426b7c329028935b635480b30cbe19f2107c2b104bd081e1038019041d35ae0ec82169ad30b0c6b3c0b30d861de433a4d65809a02726b1c8bd0c9622fa6b0c0b901760f0a6afc067056a35760ef821e9ab706d40a24d5980ce0ad40ef82209aaf03a403943bd92e6192c4b843bb877a032c1dd46df8c3e100427846618cc21b7a6a6cd4d0dc135560f481eb0c39354e3b786cf8efa1b3a6a8c62105ca0c3a6a7cd19005d1b663bf86d89a9b1dfc366431f827a0c7a6a5c4bd0bf1352634a872d8ee21cb26a3c49301de03426a2c0530411350e07682d89a8318243204d3f8e521cd63bf87349a7b044417e4d3b87220e4c179825c9a730bf469bc6950da31dc43684d3585ae0b3c0684d338c161902698c2b104b534be157825c9a5b13242724d2b87220e5404081e105620972694c51d0a2e0432693c06301d601ca692c0fb0251348e09480290415348635087790d851bb63bc86ec9a3f02f406681ca9a3b1c143ae86849a370b9c1864d1983c6079430e4d17861604a268ac4a101a112b623d84ac9a2706a40e54d1181d214ae031807283a303ec09541cd83a202e40e645258a56184c292441988321492687c60d0c813436159825e9a17079c12d4d098ede1d063be87409a0f1834260c5d70c8112ce25984c101a1341626884d3005d340e0f382af044d) (q (ReplayFast.packedGroup 6 0x32c4636831b194531fe03e8023002a01fc3e3c12f032d1e2e041807f1e851e163c2811302221f1a3c2c785022e1e2a63bc0bf016a072a18fc637063d2056264853509cd1e4e7338c770f261f6c041807f1e5e155c2ac88150aba131c267880d0a0f18dc09e85350226141c69f84e698ef3d043ed8f3f0f7a01f403f8197038a0ddc0928f2f104a203429f807d010220542a6813d183e31dc1358c7e992f139c17e8c958dae1cca610c07d010201fc6108c9504d2325a7a1c4cf0ab13d0603e807f1ba6065a79fc07d01020f3c1434e67817e399a79ece8f05193cee2ea828a9e731d3c3734f378e8a167a79ac1f91dcd3cce2c885a0987f31840c28c3e8f2f192c3cb4f318c421902797c08300fe1ad2796c64b0fbd3cae1578f2983ce364a793c2a91b293c9602880a083db07b40f7861c9e4718740f783949e4301e41498dcc9c0b120c1ec84131c0a110a78fc5850af13c7602f81d50cad3c6e07683cf05b110462d48410890b01ec242870a9e330a840d28da49973036c06e8cb88acf15f42b34f1783620e2c0c04f1581da3622789c0ed035a0342788c2a704ee3c3e0f0825a9e0701947814f0d89aa3ad274cc4cd1d313c2e2c885a29e133be4068807f07293c1e22c845718013c16604815717e13c0e03485249e0303bc0718c069dff00cc22c808a9dfb014c0974efb8cd6022277cc0810562034277bc057005d3bd616885d71de7024c1454ef18526075c13382469ddf06bc081814c9ddb06c41c582b1077134c61c58d309dd70a0c07280a09dd30eb4176838e9dcf163c2d04ee5899214c42734ee38e761cfa770c7410b413b7e26a8554826703f40c0412d8266005c0964edd899e1b7a76dc2b107813b662b684529daf133c2784ed58b3e3b4e39e87529da317443204eb79d6e118a767c6d705f51c6638c84629d9b133c2794ecb85ce0e52764c72b0e82167c30084e49d8f133c27a4ec585ce0c4a761c63906793b0626684f29d7f35346e44ebd84a60e5275dc4a50a5e162a75cc44d0aa53ade3a587149d6b05ec2aa4eb38df61c82758c4cf0aa538061668e009d5f070c0de80d09d5b04941894eab8d323aa608c818a9d4f1b041394ea584a6171a751c2d30bf13a8616f83869d3f078412e4e9d80f601e474dc5910b753a6609284f29b7f0ac41c58dbe9d2f017c38387031ae2369400482189bdf01f46f74e0b9c1616b274ac051013d0eae1c083aa9d2719b43804e91881a384670880709a8f06b46a34d1d80ba14143ae8d1d027d3a3e310820a9d1b035c22d803f01190116022809e9d17040c6e74e898aea13542a94e87835e040c0c044758bae11d2742c407085e13ca741c4d50ad6154a740c0fd034e063c0c04e7f81b200fc22e808c8d8b099c3624e798cc601c26d0c0ed1cf2368273ec03700e138b62cd8e2c9cf7167430e45ed8bda190273cc3cf1b1a065402682830502393c73bc61f0c8139d603e81969ce70b641f4c5d50c810f9e1f483e70c3939c6384840a9b0301e414e8d808d6301e414e83810d6138be71783829cdf0aac16c4d779aee085a736c2e5061939ae24e84169cd30c5c1be83c29ccf008c0a24e658cd2398e39384ae9cc317d43204e5f836e051272ec5cf0b95396e2e686409cb3005c2954e57836a0aac1e483290771394e72983be9c3f019470f4e55819607220b6c381033a05b2729c3c105da0e52728c3b101a1386e15581b91c3534560dc8d149c9f04ac09980ff061939362a384cd0dbd392e1ea840a9c9317940684e4789f2051a722c5d30c8136e60da80651b71345615c8d149c8717342e54e4185be0e0a71fc45d011538f6182820a9c7717cc3204e39817602e41df4e358e1619fc33187091c6938de68c82089c6b01c4719c005081538c6282813e9c5f1bac30345df8e72177a714c37d0771386668c820c9c1319940384df58cc2181a6f6c0e708d602826f5c5d10515367e6cf86668d8b0a4c0eb86c5048d37a61f183e10c390a16027828508da02826dac19f0e1536b669181469b4701242954d9f8d920b126b6c04d1c51348e31c833a9a430a1432043418056051a19cc3390c2a0d023bfcda308191df60338dec8ef701d470c477980be35b210dc05f04351dc606f84aa8ed70a54690465980c21962122c07904891da606e84a88ecf01ec6f5476380f638222b4c48d0ad11d861508df48ebf01846d6475d890a367a3aac0531a4519f603a867c8e87014c6da407180b601c20b6c07702d9085e02f8216811b01d4046424780f2091a0b7c07702dd05c603b8170881f0184207440d80c21032044c0750111110603d844088170184205441380c2104a208c0610821087602f821c8433017c10c413f80ba04fa21fc07b087d022e03a808a888701ec22146dd8ee21b7239ec7710e851ae63be86b88d271df434940118ed60042385c7791bd1195e3bc86568def1de438546eb8dee1baa36bc6f70dad1b0637b86c08d5f1bdc357469b8dee1a6a343c6f70d0d1cc639e87308e371cf438d46998e7a1a623a7c7610ea91c663b087188e8b1d843a2465d8efe19720eec77f03b91d2e3bf874e8e771dfc3a546f58dea1cea393c6f50e4d1ce639c875e8e6f1d7439b465b8ef6196a37dc77b0df51a7e3bd869e8c0f1da4303469d8ece181a32ec7630c0d077634e81dc80231974008465b8cb6004232bc6570021) (ReplayFast.packedGroup 6 0x37c1644f1980be3c622b3c47f0acd34760d18d1c87570a741d54f7b89021dc23b5c0db0ed53db62e88f7a807b00f47b64cb5846632d27e8c19f02e132c61b58cb0995b187c65644118916104271fc0d91c7d3c561558f148a0f13242834f1f835a3c7a122c29d04891d9e24387668ec7120c3b14569834a15a23afc29f0ebd1d76030875c9f3307a47cc4d6f88f635ba7e7c1a9028d19f606a867c9f9b0b9c1c74d0b855e342a2dec5bd08d209fc7db4fcb8baa17342e98fb71f9602f47de80a29f9717542e685d31f6e114c7de801b01493ede7db8fc501413f2622984cf07be13d27e3c453005a0fac75a82609f8b006400d8fc384ba033c2294fc18b5219627dfc17b0aad3ef60bd8fbb8aaa186c1ca4fb980ee01e47504fb7817602f412e8fb5805a114a7d9c4a1056603427d8c0e301413ebe0fe82729f5b152c2c54fab82f63dfa7d4c1df044d3a9e75387589f4f0bb419d4fa5822e20527d1c73d0b413e862a384f09f3f0aa41124f9d83f208fc77387410d593e6e014801704153e6619182229f2f077c1114f9581b619627c9c61b067d3e461e583789f1f0b9c1c84e9181ce028a32cce910cb13e360ea822b042d33360ec8ccc9f17014c0984ca187ea3c2a61fcc3f19413e2631986290c5e2ad25d4c15f17513e1e1ca82771a553e1653d83f514b93e0e0ea82a1042d011607080449f0307841044f7f899e15527bec1b3026535be1eb8457087d34be1ca83c290bf079c6974853820635ba426c84d10a6216c0fd885e90a707dc0fc886a909b213442981fd109d39ce0768e729a7f006c1ef8d3f05ca3cba7bdc25305113de6308860b0c2e3554759c2a91b253126028809c8df72ec40aa8c488a73117401f80d908fa0f5429c8e4b0e021c0c37d872307f214fc254453988ba00fc06c85350a720fe475984a881ef01dc07b819b1afd3dde29a85390a7629ca79dc5a91e753dd630686090a593dce0c8809e9e8707547a14f219bb61adc7904f71862e3bb27b7c0b703913db6136808c9ed7075410b4f698e661b5c1814f6783b21de27b2c1fd1ec70c0c7b0cbc10b493d0e1148f4297df007400986210c3e04ba5d3cbef08b62e9a413c64b0fb92086410864b104d1db631e865d0ed93d7e30b86110a513d7638686a29eb719344234f59889a17127abc5d7013611da7aac7b90f9607f44154f538ba617342294f51842a31ea748c00f00063a427a7c58f0b3d3d3633186ff08153a4e749808a9e972f042cf4f498f6a3b9a7a3c21d0d0a04fa7a2c1171b921b543988814996b08c41168cb49e870a543bc46598cb208627a0c26305da0e4279fc1d51e770a8c10c4f2f89e204ba796c4a91c1338243914f03819a02f40e74ed5817a02ec2f44ecf833603dc09f4e8980ba068c6e64e6787960e3a69fc4d71a7b0fb430e4ccd853608720c9c193026532de2228e8899630d9c1ae88d0896715242c58f030965269e24d85bf07da114a447c74b0d991dde36b87770c791e263c48111022e223a3c4c86b0226269a3c1ccb10f06045c3c44cb1822604443e24caf80ce364c01280d0983b021c60e4cad899a32ae31c861c994716442cf4c978bfa17fc64b4c9f83563be264ec71b0e8d326631c85229923164463bced50b6d31b6175811f0625319e2c8873f0e9616da614c5d701360a2a60ec18d1a9213a2110c01704411ff602880a48fcf331466a85b319b91f8e2c887d58b421ed676787488f3b00cc3bd478b977a1e063c0878b0fce1f540608025044e1e741ab87b5042a1f8a3dac7b500fa00540408025198a30bc1358209194d1f262d98ccc8f27044c40a478b8f161e4a3dec61f1c891e4e3c9808300fa174c3cbc4b908e51e4e73387810f261e5c3e487ad0ffa20343de8027002a0094417840704120fd40fc8cbd18ea0c64655481f83f2169240dc08300fe155a408c811183a115c60c481188b2116c64847d787b235fa3e4c0c1004a089a3e0c3f503f230aa3cbc7db0f273cb43c587810f8219443c987970c961f24414864b010601fc74185570ab2206c2ae84c70a0d1f2632588108f2707143eb87c90f2520761fa869d8d3a200e39884e48f27071440185410fae0d6403e8023002a01fc0cb812f0c421e4c040824319d63cbc2a647c9838a01f403f861f032e04941ac87c9002a0204012881d041a07f465782430f2719042e6881e8f031e4c3c08bbd0f83192c3e04c238ba632c2610c54b09e12f1e2d08bc18e8a1b4a5dec07d01020b4c79d47ed85ba34f23d0c2dd05f91e063c987810c961fb23cfc5451d811e6e2a0863c8f03399c3c98265002a0f3c1e58d110f021e6c6118cb718411e6e0608025044e020403f8c671932327464f8bbd06363cfa3c0c0151a220f2c1e78bc701820094113808118ee30a469f8bc10f0231b45e4823719851e06041807f0f021e6c74185590aae1e2c3d084c70aba141c3cf4c6d845a08a45eb4bc1818200941138081194632b46368bc11e7f08c43cd4d3f802a009461ac265041130a61e583cf04ca01f41c08c35196e30a261ac26b04ce30d265bc015004a0822611c07d00fe09ac1338c22985330a41348cb69963020c03e84bb08e532a60fc8f32978f07145e347758e621dd431e4bc7816a005429580c1004a089c7a083cf079619443eb87a3178e07e440e4bc781023084636838119522f1c1188cb698db))) (q (q (ReplayFast.packedGroup 6 0x21a612086410c1a15540bd88689baf01642bf8fc51f6e09040c181311bae3adc08c902520691c664bd903f010e1c6436950358c8225e481a8a60a07f25ec81f89faa0871b5c1805025823210f4812504192ae276c81fc1fd05ba0c0281eca550c9a299281bcaaf0c9a2a62812c2410c8240dc3068e9b0aaa1d640b39024a06f19044b88a59206b021c56d4eb7938a10f449989bd1d6e267a6ebcfb7048210f46eb8119206e192c4bd903514c540ee17683ad072140de08c82410c9640dc74d87590d36190430685552073059c0c3503792e6296c81ac0871bcb2b6c3204dd79bae379432589a1137e3ade04383f51d6e3a6a6f2c92f1bca249a3e3c17b0f8d40c62c883f51d3607f476985a29d4f07f40438ea71d353f0e16c80c68aff00a40158fc281cf013c04f405980b23bcc2bf903101ce1e1a818c0591de615fc81880e71b4d40c677980e7201240c408c902ba0562b863298ae0a06340c481190370c9e28f41fa903503f623d281bcaaf07ea40d40fd8920a063194c3258a27147e0fd48189035994240ce3a387490dae1cc4816d02d060140c60fd88f6a05f123c2c540e785a6031c144828b009e027c05d80e70bd23a8a816c60509d140a639884ea9be3328464e84628aff01642bf824b0f0e0b4c063845307d63fe42aa817d1be13fe67fc901f8c9a194454143ed87da167280ec64d1541271e1a488f48aff0164779857f1b4e0b4c06384530056006c1ef8131138e2aac4e28a61203a22a24e3c64b155a271c531901d115515fe125824100b23bcc21e857f0c8218342aa816702fa37c4804901f204640a4815c8ad0c9e220a814c119205228f474d83f50ea61d5c396871b09d63aec22f50298232193c55790279d361d64812c69b030d408e512864f14c937c604182d3018e071c6f88452a03f192c3298a271bca28fa631c73d0b3d15fe02c8ef30caa0b4c06384530056006c1ef8131203e40842bf811918bf22b4326889c8aff114c1ef8241087a15fc54c8a55154a0fd4631864718be0e2c1f585548aff19345578a651d360fd43a98c630e5a15fc2755021939219344dc501f8ca2192c4dd8a57113e2a6c80ec3f502322bfc32040c7891e031a80dc4dd02fe155280cc1fb1dcd405e247845290d70fd4696486990d221ac6f2c3f51bc93dbe1f2849708a53bce0bd889280b301647de8ef29deb183c3204ef380b2020c2228fbb02fa3bd432a84bb0c82183c1c78f6f1c023bcc80ac2b90bf13bd622280830c820b4c77a860d0c1e0a241458555071e02640be83af01a2007c1054ef39c023bcc068411d8106341427884f307be047401750138e7a3c2a808c0cd0781403e00d83df09ea403607e81288f0f40343278786a01b28bc3298a829b4f369c6ddc64f1b75195632a8a378ca2194c3258a388cab28dc3278655154928de525864d146d4026804900b8ca63f5a804c9c90c9e2662803c02b003604ba802c01b04153fee08782fc89af135c0174fed86f62c9a7f4c7310e8d3f963b786cf0e560bf47eac60509cd35266a4818c9d431b44181434786b60d1c4714de58b22341e683859e95d3044c4374ae18c9622124cac0df0ce9031e24d85f880b3031c02c417985a20a3a063c995010611242228ae1013605e40ba8ae904c6031c153828f00ae12e47ab4dc18c9e194c50f4d4d9d4235346e14d079da616ea574c01f03c238041474ae182f62656683855491cf3fec4dd864f1329016602c8892818f098c063802e9127343c2aa477b80ae11da232c34d0f41016602c844508ca224c0be824f02fe112404181c9016e024c3bd4893888a12ec1698ae088cb379425d81a7030200a400e82631c063f8217ccdc1138d016602c8fd508ca020c2228de51fca10f425c82f88f3b2a6c3258a988dd728543258a1285f33fc423b83f11fd22ba47f58de502ce090422a82650c8214ac3ce88930f1216442dd87530eb21cf43758f0b03f60be41c388e688cb0164222808308ca208425e8fec88cb093c0bf80591faa1114224808308ee20847f68465005d1e7656d8af500be1e72801ced30b41400669b83029fff3da427547878c9628b23c1c9ad0c9626aa02cc0591bca1e0c7ea87869ffb192c51f4ffb8caa19344cd47879fd217dc3c34feb83ce0abc1314fe98032005c13180cb0301379605d80b904c600a40c04ae981fa04c23c1c44500b21e0a570cdf70bf12b7644b864b11291e1e6f2828e8f07020c7f482a71fd501667ea84450892020c132817f071a0e2c127864100b23fb43bdc02f097a11dc232c05705aa0a3a02cc60908aa004c032806702620d0c7fd84651ffe3ff4034806700c601643c38783160e2bf457f8af516022aec0d2803f0542122406a877a8f0f019c0328ae915b62b74570811906361e1a7ffc7d10c961f2a7fdc06700ca018c02c84551ff61e0c3ce4ffd8ca220223cecb0716062bf457a8abb08fe03640d282a10f393fee55c8adb029e2b727eac0931fa93fe65398ff78c9629d27fac89d1fe7192c44f4ff193723fbe32589ba9fdb092c0be80d09fd7020c2fc82b31fd3098c00f8fe7834e03427f2c2b11e2e06c400e80d09fc7181417e4fe1856617e27efc1a703013f76312862b13113f6e29e853113653f664cc8fd78c96266a7eac1a703953cb606e8f2c9d0b015c7424d81833a3602358c19d0d613cf631f8f3c9fa7) (ReplayFast.packedGroup 6 0x1c54438886d0f8b3fbc3a9873d20491c561fa808708c61c5c38a873d0e9632840fc88d31fde233a1a3cfc30ba626844ce8fef0ea61cf41a342fd85fa01622bfc57f1f790d1e2c983470f6f0fd42cf43478ba62684325899e85fb174c2ea843d125e249c1fa85d5125e16444988c7680b30d1c17e844500b23fe40418787078a3f543e287b7100a192c0fe8a7f0976020c21e85911e661cfc3a585b70bb217e432588091b7628b2402c4bb100a414c51547b789761edc82989488f8b12ec3e2905313213f5625d8083087a26b4540880f12c229e45178dbb03fa164480185f899330b7417d486397820c0a3c6c4d519310d1e17e844500b2020c1a38ef318be12ec2c58fe10f1a409c4318fd510dd409e62f84bb15c2192c32081c7037e1e548134fe1868e3bcc329864f1159317e7f98c5e9fab07f445484bb087a1644799873f0e921d2c36085b70bb217e415e8275010a10bc23b4e5581da395416c478d897622043c690529b7706fc69a434785fa111402c8083208a04641a38fd5207225e40fe8dbb13f2190416e860d20620c026ddcdbb107a2adc523864d1dd240ec7f08aa09fab194c325865120b625ec55181fd0976162c297836520b93aae42f8fa69d4304b457944659faa0c021a3c05905fa411408c84450106119481c8ea1068e41540fe90470976162c297905909d6139c1f884c70c0a11dc2aa8301010a3aaa823c5910232415c326904713d9415e2c8904713f941563e384bb0f722544829d0550c81409e3079052868f193c4be81fd204e12ec2c5852f068e4172813c3c50ca93a8608c843d20ae409c0fe8ea120bd41862c88bc6a0bf195425d858b0a5e416427384c90a9228c282cc72f0e661d1434d90591e15417608c83031ffe1b541f8869908ee02140c64ea18c823ba41d686090482217c74d8fa70ea60d14750502782322544774903b0482059c81350578c9e25f40fe864f078a195425d858b20ae0d6e1ad8920a0af0c0c36a85490e623e9454b5039888a020c7d19037147a20ac82b4fa38c9e2aba232c119088a020c329864b0ca2416c7d1903903fa1192801c5d9200616da232c59102322f1c232830306c6238a81cc93f0c82119430690318daa155434c90389f471644328864b0ca61114041903103fa3e8c1768591010610f434a87531d3616dc12085d91dd219543fa84bb0bf23c540c38167072d40c64a987bf206225ba82dca3f1062415c54d5059831a0fc40428476a08b0be42228083087a3f0c2c89059208a16dc3ac869b03061904306855502ce2ba40c35045a08a4166325865120121f444dd90578c8212ec82ac1c70c1e06fc829c0d11a6a0ebc2fc82b3071d414625d858aa09f04f4826c7330d0e058a825c61b072d41164e485db138140c6774903b1fc312ec0e3817d1c063f840684fc3937e192c4de4931926224d27ddc463193a168a38ec3f5010e1c72434c745194511862318c9d19450bf64348fbd05fa2b7417e84610fab2a043258a7e88c30bf44348059087a1f544d58a770b22257c0fe8a4d010e3e8c35d87170ea609d423085b7057a12942ec85f89983013c05247d58f0e192c77489ad12c229e44f1859103fa190e16e834d0fa90bf64348fbd05fa190c43dc8ab0c9622a2321c05910d23ef417e8719087a3eec431887b110e3304450859103fa328439f874b0b6e190c1038b350c81330677488a310ea07f416e8ca10e921b5c08b830090f710f443d88ad0c9e22042c881fd07ea3f0c65084530e7e00b400d83df0e96083466086430b6d21ee444864f10f53eee7de8ae10c963ba44328889114621d40fe82dd069a1ed63da8ca09be30b741a682fa8e3321c4325886e85fb016443482fd05f210f438c8a6112f2021c55583f50e3934f61f58d3c8e3304643258da714c62ab477483f50e311f1e4be864d12d90bf602c88690f8e411432782fd087a40c408c80832096021c6f88a3d0c823eec3079037105605f41c783af038e0f3406380d0a09721a452c859103fa408c77489d9208f0b745e38300a08b0bf421e805910d21f1c8188a65010e37c4557503f83f622da17ec05910d21f1c21e9031023240fc8228ee9127a3eec16e8167208e0bf4824c6d50d32061a823c34911794116327805912a140fe02c897c8e3b046423187170e3a1cb434d84e91d52131c0b38554a0630464329864b1e9640c404390351be307f41fa8df0a06b046451f8ee913e63eec2328eab82ce3aac36a5031944e296c774859103fa2f1c8204f4b8c96194c08c895312e6255c774859107ea24fc7a58464950b14cc29e8a849f87033c05e8fc29fdf164c2ed85b68f8f1f1c02c843d137a267c49983f5010e118c38b873d19423ede0fc88d09d4f021c2314c638ca23fba3e3c059087a1f1c2c8864b126a268404383f508c6318c38b47c78c9626fa2bfc57f1f8a3edc3e3486990d23a9c8188ef3112940c63258ef3112d3a9e4348059048210f46eb8ea714fe090421e8a771d361d64360895f149a3ade0fe808704e53a9e21e8059048221a44d58dd79bae3a9c3258a809d4f192c52789611d4e29e26ebc64b135921a602c8241087a375c779886911523bcc75b886ea04b21346504eb7910e2284818886290d33bcc6eb805910d2192c4554869848210f475b88689fe719447f94eb78c8218342aa817b0c96219444490311145)) (q (ReplayFast.packedGroup 6 0x194478688050aea0bb4173907c9e1b15d430d8d3a8aeb15d4786865493cb0ddc1e845758c8620142ba876d8a823fe22bac6550b22201483a907b02f615d481d8d3b13ca131c325876d13dd41fe2998a88a0eb41fc32590749e1b15d478648dd86b2237283ad07b20ea26ea83fd07b100a3b044dc507b8ca241ea83ec64d099a27f44e48ab712fa0b741a5859103fa0bec36987450b460fc47d0435b86b6292a83dc65520f615d6812817b1a563edc1ca885f0ae941ee7868804938f271c814ccb113313c362678d3a9d8304941898cb782f634aa412c5471d81201681b8ff920ea3c34550896d137207f4402861b0c1e391452a8ca102f6156439f843d0e9631da402cf0d20ea26e47fc865512da07f45508591104a2a940bd8cb720760e546958fb714aa27b442f857519420b743188a87100a1cfa786d07b0f8d15d60bd839503de0e441d88f0d0aea0704814507b9ff241d483d82db0c1e0bb443086430c9a07f44fe8e45207a32843a486d705f60d24490507b8caa41d40bd8fb7207e32de0bd83951f6e07bc42f8391076234ac81281c11c8a40a43068cb71a7541d683a8654a0f3174c23b507787ea117c650507585ce05ec7c78d2b0796346a839cdd909513c861498f208edb0b741a6876ca0e30de468d48cf83fa233a837c4c90b221a72836cfe9194141ae5e08f0a8e3b13241fa85350e39200e1fa84c910063282834c0b30e6e158a7dec2ed1f7a3e9a467c8cf1269419e2c885b89e473c8c7db4d3b82f63ad42ac8d3b2061419613990638d821d227eacfd50ec9417e0fe87e2a0bb08542d6505b89d23fa4651505983fa326282bcfe90b4940fe00c8029207d41561bc830ea0a70134097504789921a72822c43d07e211ba820c453003640fe0978fb090d30b740fb8868a0730c9c1c74edb872a3b6c1c846f98932114a32bc6570df20fea7d8cfb1032d25fe1ac88c106d225fa81ac54314e910666e884189a7702fc69d5031893215e2816cffb071d40a600f81f104aa0342813c4bd08e5409603f80251f6d271e1b2835d138d40866428be5029e31724fbc6250c56189c4fb501d828e0ce280dc99b06d2234a807c391072602047fd500380fe02041c94ffb85e60bd40174e7580fe39d24e3c9c713a93fbe00c80a093cb18a431589e49fc30f7c2294fd5898e18147fd84f49deb07dc17d4d3b819606e469d4eab9dd20eb4755405980b23aec02c84cf0aaa05f47d5900f1dea114c05e81ca9f9707f481f4fc38056006c0944fbd90be0e3a7dbc39507220ac412e4ef58f7a01626dec619071d24c602c861f087a133c7d586410baa174c4988dbd137a21bc4cf89330b22021c77a83f109e2152c4304ef59f6e3eea6dec0591f5636f475d8c5e9b7b24c402c861f0c8217546de8ebb0f8d36f602c89311f56406c30f86410baa174c26785551dea059c21e8ebb207a36f47f78f4b8c9a2a726ddc6d10e7a0c046dd85a29a730b74088834b1a72062a6dec7590eae1a6c38d8dbc9deb133c21e897d14ca2abc0fe80870b223eec1f884f109ea152c094801b1a3e114a498c93100b23aec430493180b224c47d58ebb1fe524c602c864b1d76133c2aa8167087a24c42c8861f0c82174c2ea865114ae25bc54f808703fa3eec77383f10e8e13d434c810f03153aee25f8fac9d47289c04389529baf218c7854dbd810e118c0c58dbb87e2043c27a4d07978e0c0a1dbc2ed076e0e3a63bcaa51fde2a72556c4cf00ae014c27a4a358baa3a8a515c5d9057a17e24cec1fb164d200e40187468e2b0fd438a48b383fa07ec459496b8ca2194c51a4931955e24be3288a9a90f7045c273486986920bea430cc6320411f563278a3c8f8b0fd4764478387ea1c76434872f09c9190e6de864b203915fe05e80cf05b11196043818c868f038c04e42fd9dea0e5202cc2fd0faa01642ea85d30afe0bf456e834700b217542e9857f05fa3f2c2328a770c8607f438e8087025a04441038bf48e3b174c52646438baa257a232c34705fa01642e985d5087a1e1c3258a7912c216440fe84651dd2190c4f144658482375a1a3c78305fb01642e985d5087a15fc17e887b0ba60be41a384650e3a298c3258a6088cb2ab43258aaa868f17544bd864b12f10bf617e834708ca1f140fe83f519421d1c3a487310dae045c81647c580b217542e9857f0f8a228c32588a08f8b119417e8347010e1f143258119206e12fc2c58549031a2a2c34a872d1f491f16557846500b20bf41a380870baa3f2c2e9857f02323dbc80d86530ca240d451f8a9b1f8a12fc098858b1806302c0df8549028e2a342828bf088cb01642ea85d30afe1194275c8890c96221a232c2fd068e01642e9843d023213ac3e281fd08c92016264865c88cb192c2e98a5d207a3fbc25f87530b161b44396852f08c91f163258a5889d704642e985d514b607f42758a648e2b04648198f0a89d7164421e8653144e168439f87490e961b5c74d904104823ba21a3c2fd00b217542e9857f068d117e8148746868f175421e83470e2a117c43087c510c9117e1fa85d5087a0464402864d124e1cfc3a3874b0e361cc47f7845f09d63aec4b5492787ea328a402c5d30baa10f4402897c919f07ec45f480587ea16447a582411a0d1c562e985d5077b255c3258954868f17541de42fd80b217542e9857f087a0bf42ea8fc3068e) (ReplayFast.packedGroup 6 0x3e862668fa0a21312ec2375107951e14d453d5105856a089a7e0c48b1f81440e06a8070a2030acc13150ff8482059c1c08393141943f66008bf718060b4624581d507aa0b4287dc3d503b2122c1684985922a23440fe88bc927707dc0fc89bc9247248c4c281f71275248e0fd81f9124543e61858754a1ef08946c9832f1aa943d60f6825a8d53192c48642c38d520b0a879c10702990e161708384a1e306cc0c050ef836e052a620c481091631026b4c0790526099c6b450ed81d206a40e7509f8206427a875c047025d43a624b83e5082d439e1038d0d0ef30b941b78053061d002e005800f0ef143961ef86f88bc712342f150e38baa0a22870c44d0ab1437e07d8148a1bb0adc11250db836a052a817c56d205e154a86cc1190f41367e06d8d9f00e1435e23d84aaa1ab04946a850d38c36185429350d1824a3b3272fc95f0a7e25b24adc5430a82256a4acc9591cbd433e1d983d0a19b031c2f285c489b3136429450cb86de3542864c36f1cd942e62c887450e9e42e42d04c3780ae30da7cac2951f29366e0d3807f01de366a6bec1ab1af919e602d86788d97037c16284ab0e4e1b2a863c47d09fe392a862c081055e0342861c48307b2102a0f7c25f04b607bc2e24e31834638c2860c3d509c60fe285fc0db00e139e61168e78a17b170c2294f5b9eb6208278ec2df0cb916be77185ae9cf300dc78e8e78a17710bc27a50b9a0ce07cc1208288a16f3a941298dbc9d4b17447524fd385323f4a1d5c19d075511d604d8474807b035c01e4d3f81f63f3a1f5c3eb1a7d1df6154877c85a316a43bf8f3a85970b4416580d0a16b18a431e50b382323722858c2eb061d40561559014a15f0ab47894179812205e2856c07f0106156284bc141067d1fce32787f28ff3192c32987f8a05301540974f89a052292a548cf8915214236146828f059a098a46bc36d06b2235a671c5e7214617e2137c24304dd32ee2b58ede911f090c846888f0b7132ce03f8081072930de0419096986706e41c84c2d985a338c61b826b197530b6616826704da30ca616cc2d04d232ca49bc39f073a24da855c8e5195542a62498578a14f02d406082d89957135465550a59c4a155a851c2a7055a171a850c2a704b5427e0d781469af7032c6bd4e3f807e38fa84ec1e104c140860a89020a12b192c84a4bbb86aa0d844c346fb85ce0c3a0add03b07963e3c1bb41518df6056c0a88bbaa13719441b68912a133090c6a6509787be00ba84ac36506da234a46ec36d11b9424e169828ea123234c32588d0a11f0ac41314cef867e0cec0da814697cb2f94677823119b1377e14e8ddea10b0ad46c95031a06215626efc3811bbd40a650f839b13f936b61728c60996b0b946554c619b5a0ce25edc36906a6238a524c6f90ab105d60ba8554940f40a463049d5a10a275246aca07048629222fec5fd11aa235a5e2cbdb178a32d4653508d83ee370a845c33f138b041c30e498b9316090c4e25089823600ba80dc2e905d600ba472c2ef11c937b60288dec99630d6c3258cb097b7406c5ed48e585e200ba2fec39f074a2392272c5fd09c9275650283a513a9421e18a831305ca0de280dc23704522f32779c125062928a65148ef286bf026c239435ba0360d7c1ad89c8a037292c1b2899a86bf0d7c80d50299916053c5f44bdb998e32d45ed4cb1a05232c41b088f486a3421c1a8836711c1421e4ea835511e942161cf839d139918c63128630a10306b42bc46b183b21ac281fc911204b085454e501d86f64072548c6271521271e4bf89c69ec30244145497f86ca25fa728c3af1ca13bce7798a2c945315045144f55802600840318069080e10ea514c53b14513bce29a8a309db339143078ef292b3150429d89589d833a7c7e64e5f92be14d44b2411d8aea071408e432b9ec20bea106c3591311047608e8ed905da0cac10643758a52397c291432b86ca192c3298da713ae40944a9420d9d824022091c24121010476760832b207e3b6430d82f305da13cc091820d06ea271c65f8f55023a420e0bd85589db30cac30f8e450aea133c0bd8fb7005a3b627d5cd5708753b667d58ed90ab1420621e85baa0fb02ec05c83c0a0f725d40fe89c0a08307f40fd88bc9e1312dc2628f088b6f16442db4ec186560b9c760503f8656152c2ba502585ba417a75ac76f0c790cae195860f1c8a0b9c17a861b0aea05ec75a85590ada41027e3c1c50ae93efe4a8864f12f93c8e3108e44865715d477981c51b4e05ec1ca8fc71db63c8c19587869e4705ec81f8fb6865705ec1c8839505623edc00f80191a564094310830d06563c8c263857502f63ec4087824109ce1cbc3a78e9b087a3efc2b68eaea0eb07e44904fc78aea03342b78fc71f7d41ae49481f9118d3c3639e8f329de7174c2ba817b1de6007c7db46318c5e18c44f44ef382f63bcc1c88395038615b42b78ef88f6b1c34390479d89921e0a2bac5750f6a1e7269dc64b153529a62c985b88f6b19443da48058a6e29a23dad0370aeb190c40287b51e1a15d417682db0c3641d4325896f13de07f41a68c7707e213c42a38d3a98ef41ac17d48059e1a15d417389b90c361ed44b682db0b2207f46dd875302f6156421e8c768f6b41d44028f0d0aea0bb430782db0c963fe44b789ef1c8a07f41a687b514ad41d62ba82e710c1377e07a8dde9e1b)))) (q (q (q (ReplayFast.packedGroup 6 0x8b489f8b3c9b531884658837b0c3e060c0e4812d228a053c0d48b0e966f1884169837b196217dc5b74131829e2c3a010c02105a604c414f496980ae101a098c969004204c413b913b0c4242944ce82d5059a0b4c1328da9166e1174140c62105012cde06e861f0c4219f4339837b19623bf459b4da981ba187c3108057080e115433e867306f632c48148b37a28a1c9c0a784ab161e11e470f496982622674169861f0c420dec6588efd228a2dbc0ae814f16e236a4587429f8c420dec6588ae685030dec6588b6a82630b4c04cc62106f632c45934021804225a4897828104f2175404c809b0be2107414f8b2a813300844b4912f050209e42ea81310132014459585f1053f2c8c30585c7166e3dbc2408b2f07ae3fb2098c02100d225a4252912f050209e4591807900b60b5416685d5013e11542f8841d166e11bc240829f092e19d40cc8dee804317c401040c9809a04c2010c96905022cb423e912f04f22c8c16a8b370042031459785b307b2032422a835b894612aa064ce95085e0654599815d15e50316028861f21ad0086140827916462cdc2ea860b0b8e25a4596847d094a44bc03e82d5059a0b4c59583d51fda2cbc1ad8021018a03242298f5703910d6e1ad84991e253fb622b8f830b66128e390870d08810d6e59b8621166a0d6c5948f151afa0164251435b8c4219241ad8fec92d30a0415e8968a25f0a0415e80dd12d1435e1ef912e9f07115c86b4e1d8c3e006470e4e638c420b542ea8e011c06368603e90a50519267631082d306f618841698cb1229e267400b801d00460b547c18e011b42037406a8b6f15ce12c40ca809e9b4300740118f831c02453c4ce86211f362c9c01b82d505a6099423c861f0c4204b46d081cf03062b9c2bd84b701122dbc73186729f0726743108f9b164e00dc8a780fb161e007401180290c12183c30f82cd04ca033409681831e2a065419e8b6915ce089c06a8089167a19bc116831b0d4a3e0a8a7c99d05a61884658837b228a17dc5b780dd00b603cc01182d5059a053c58781031c3e06a458e84790392060c0cb827916a2394c8a6cd8116d136a60d48da8a29718841b989c716e14516310837b19622bea8a1c92d0229267600b82d505a64512496c61f0c4224b44ce85310a6e26aa4cec92d0c42450c4ce492d925a26742998a9903f62442496c61f0a6214dc496514996da14145b951478c420dcc4e38ac8a28b14ac89e51438a6626e28a0cdd9095544fe7958f27051944f6310837b19622b2289dc02d00363cf2448c39503620e3a436c891022e21b289cc117022621c289bc6190b8234ba061c0c301a144d60848180a257230c45988f29ceb049473a5129899214cc27347a38ca21e8a852c015004a082a3ebc54b09e5030e06180bf010601fc852416b89061f5a0b4c16902d635fa5eac0830102390a5e4cbc90b662f52765d0030f15383e040807f1d951d763ae8e0f1fa1448e2ac90f10aa543fe017817f201d43b668d86fb00a64452835c64b151919c63108670a0c709d483185a29fef15247e5c56b0b15111e22385c49b23192c5194c9d83063a4a4dbc0dd01b62d824b4cb310bee2c92496ca7703f62412446c64b120d222e45181fb10b1213646589b703f224b2400cfcb12d207dc4874785993a1692338c281040d057e30182fa822b14bc08a85411002150c0ae815f0f0a187c31f86210ce235e46ea80e9111a26746c887891116449c89581c9019e2134165828e909b187c310884d022241aa6c8cd790c42071489b837b15ce10dc2148ae996de14e45b6499d8c3e1884538890103f62692446c0e922463642338c1150a82150c0ae815f0c3e1884564837b0ce207147fb46718a5e04542a085430c12187c310860d111619c4291888d022244cc4d2488d8c3e44cc44646718c42187c338856b134919c630f81110c96225a08ac15d02a6057c30f862115d226748948905135629dc0fd811521da07043389135079e36445668ac1040e015c105802d03c230a42034d918a5637540258b2a8ce30f1430f8621135629dc48281fb22462b2456083cb079e2b2c3388191040a2afc87f8ac48ce32b1c14b86210c3e26ac53b890503f62b04103826503062ae406b80891b2219c2891cd791baa2b7c21b8429166214e459650ed8c420dec58790ed1591267630f8621038a44dc1bd84e3159224144d58a771baa2672574cae9224544de31081c506f644d65b58433159144ce211858a9003187c88f88008387449c0e1912aa263094c774459f9ae6167a895d12501a12ba63108541022e2ba2445c61f0c4244ac2a0888b0222268a897c467080d3a4e06c90c308b23a4a896c41d16d544ae310912aa23b078461b4027804e4472895c9b30c3e29b408c889894e7227408c8a72a253188429f81171371449e304860d035a06a429351258ae212ca891c61f0c4226ac0888894a243225408b886e8f0b043c30f86210f09447e304860d00ca01a4294511d8c3e18fc00a808308e6101a88dc64f152d446608b89c0a183193455a47859cea1e12020c0412181445e16f838784860e1a88ac25304b2082282ec63520b9444e0fd834905ba1f8a7bec5591efa154a888c04d014942be174830c986712848574a41836630ca501c21505c20c724a7c94f1482090c501510f8f3e1514886c05509e1442e1d282e10705) (ReplayFast.packedGroup 6 0x271c2564f3f834e22c61e483c08de316a47958bf68757037476741a7834e300c1d5842917390eae1d586f08ec3107460043ab9e7e069e7a383ab180e11f44588bf700e6069c0d681ab173a2fcc6058bff01ba14143b043ab875610dc5ce43ab87563e262f78c0c9ef3036c2fb8bfa9ecf07b41314f5781b63b3e0398b9c916301cc4588c0d07562e72458cf2903be079c5fc81e91d9e069c0d58bf3072e2ffc1c085f1050f2fe45fa8bfb050e099c4584f4783522fc2767c0cb00e62e741d58c0d1b2a3b3a794c0cb1b253b3e5fa82371d9d0eae1d586f183523c121d5cf290352069c0d681ab17e22fcc6058bff07562fdc37887610a0a3cfe2138c029e5312347948c0b036e3c12794c48b0902300c628c421180d0eae02e83ab0de3036c06e8c5117f50eae0d58bff054a06b46058649091a069c5f980770332032c05986f1044a3cac18b83ab17f13bde681807917f13bb62958b9c9d7f127c20b4c518bee301a0ffc0ed1c3d03de23d83d7088101ce2148c0303fe303476781ff181a01cc23e85ef180d01ce2198c0100e62fdc0ff8c0d0d3e314472580f70e0e2fc46b88db3062e3afc0ea821704523b3e2f88bfa9d7f37545fa4e95870205c2006c1a100ba0c6c0038da51b321a94006821c800f001c0048f469cc72fc472fc33517fd271608289c49ca705145f8414d89f214140a64e158346067c5f88e8b17e538262118c069c0f170c2ac4e038b62098a075c06301d603426edc2b703ce170c1f4825c9b8f01e414e8da49b530a5414d8bfb1c0e2fe2688c47d18af11ec60190e9180931566f48ef68ee305843b849cb878e06845fe832d17e11dc66f38c088e0b06dc0a3469f85220a4c14a8bf91e522fda2b3cbfb046e037c14c8f2b058a099c5fc433381d23c045ce823703af00dc620414d829a2fc207bc07317ee0a5403084390866302460083d502b22ff46ea8d1117ea00c421b81d50452301c23e80df218e03dc380870717e6363c34f8d71042e0c5c18d8bff03ae0f2c7768bf880e707fc0398c0c83ff17641998bf10ace07fc5fd4567886630042458c511c961c1c6b880e91a4e14ac5fa80191d66102456d8bf721fa0a8c2d481d5045608745fe831b079e2ffc1558e7283ff03a429580e908663004628848b00c6006c0248bf503fe2fdc21c8c09086e392c60387010e06037c6c78723095612bc22a89c70afa302c0d684990df243142d88ef117f107fe11481ff0b521c1c6b88f3e8667272c60680e9086630041ea8c55035231442458adb08161c1438387371ae21dc45fd84391a4e34446d98c0917ea005418b863918ae033c73983cd079e2ffc5fe82a51f1a2fdc1998f790c3a146460581a50c92159a62bc0631bf6380c5fb877d17f11dc6606848b18a203a42198c0107aa102c3818723094a06a421c80df0ee2302425789c70af615f40e58c0b0aa2065a628c4f918a22fc462ac1a91c29314627f84391811310606e80709763099c11482c4963f0f641eb8c03083e300250cc0791ecd2756114823117ea2e744a0c941139710dc6034941926e37545ce49398b52122c38186a5081a003c79d493781be0a8c1188fc092533cac5fc485d9b9e040c5f9819d0eff3e445ff477d886630042148437180631042d483d50efe1d7c18b8db283ff16a41ea848b0825075e0eb826703fe376c75f8dc6813b06ac04e4517861a3544289c05302550e7e2a0854314e10e6e4f98a3f073628621cec39d13a60e94500439d873e0e744e5450b8a26142c30e427984f224e44a083a512a509e649b893f0736251204ec2790a2e0adc24f85e90b9a3cc404e46c593aa3e22346c97d12de14f44b04517a1d20adc2a384cd0aee2174112409d98aa0adc24f85e90b9a0274320842716a5027604e842718aa019c05f827907ca43a415b82250286388400c8929093e17a42e685171a1e217228bc265056e08940a183171c42077c27c8199017206cc28b90f716fa2ccc58f8b19053a099c1c08ecf16c61a343be409d98aa019c05f827907ca43a415b82250286388400c89290c72077c0f48029093e17a42df85b11b5218742858d1101720dec09783cf0376438c04e885b0d8a2ec4628823718ad36a6213912698df1f1c3258c658ca225ba62ac52f035a09e424f90e9056e089442e85e90b9a343a4ccc99904d6099c6094999981e09a46374883945a220c08c8998985b256c72f492991ca3b0a42ec1430c72149a362cc2d10b631545d88c5118ae302406a86c490b724a442e811710b524a608881131251271e4e38c6508b6301a4e3c45d08ae301213cc2b7093e09e42e685e8933b03747048f8284f30adc24f8e2103d6172c2f4402185a6008489e82d3133a09e421c914a84f30b4c310899d138e0dcc6d98b0f04f22bec031811509fe13f45b68b73035a394a4cec62105a60dec6d4899d08722dc24cec2791b522bec031899d022a13e47e786090c1e2c3c19e84ff09fa06ac5b68b731ca712747314279933a09e258ec49f1c4200b420b42cd9f0a2a9a13cc61f0c4243aa010c62105a60dec0108279133a187c31082d5059a0b4c8299145196204c45a8807d00b6387c0d484791e06072425b818303222dbc58e8e5301ba03d48a64da98c420b4c6584b3787ea132482d4021966e03742ea8021006e188416a82d304ca0dec658829f1b520224337866500e2)) (q (ReplayFast.packedGroup 6 0x2ac015801d0046029c0cf819d18162ffc68a80731e2a0ad46068b9d17f62fdc118850b1f82300a054c10317e600ac12480eb180602a40cf8c0b0a17147420b40a981d6300c0548c0502062fcc03b8105015643a428a8d29083a108c2148c09181630046038441173903ae2858c0d01d6008c00e81a7049203440588bf70156034c1bec0731f822e72054c50b181a121c011801d034e092406880d301522ffc0588bf700be040c5f98077020a02ac07985211806156c0a08d290786302c1be819f1b063f422adc5211806092401584168a43142c60680b117ee16a42ad450b81d6008c00e81a7049203440548bff01622fdc0818107020a00ac56d85650b023014285875b0c3a170489b8bf9062e05046b586a30e1a1482285c1a7020604140548bff0aca02b428545818b7e170c285861c8acb09240548dfd17fd156e0758023003a069c12480d101a602c45fb80ab090601cc32c8b9c8a4316c42218ebf07b2300a075c023003a069c12480d101522ffc0588bf701d6300c2148b9d046608c45fe855b17f503ae011801d034e092406880a917fe02c45fb8521181a27545fd80eb173a08cc5fe855b86520f2483e452181622fdc2f88bfb04623b3a285c3371a5d09260548bff01622fdc02f810317e604140558023017a11e4290850b0ab609246018565181a36e4250849b180e302c602819f090a16022b2cbf913aa2fec3be8b9d04662ff41ca8e568493156c0588bf70a42142c5fc81d908f202a45ff805f02062fcc03b80ab01e6127424b849f18163014606819f0b6619fc124871306fa1d9c58f8b9d046608c45fe8e5717f5156e08181070aca300c24e84970ab515960588bf70a42142c5fc847901522ffc02f810317e601dc05580f3034e159460684a11816067c0598dcd1b1635c47e88e691ad515960ec847902062fcc0558f3b0b521aac50c8709033e159460583d909323012290c3ab180e01cc7bc8b9c8a1711e40548bff01622fdc0818bf30156142c0cf8c0b094212740398c0d18062e742d4865904662ff4194885c8a1711e40588bf700be040c5f98077015602cc6e6867f1b161ce4389850b181a148424b8c030b521ac42d885dc8d6303cc014826306fa05c22b2c479081914860818bf300ee02ac23c80b117ee017c0598d8b0cfe1c4c2858c0d1b4a1c0c0798029180a1484131837d1fa2302c24e8c030b520f642064521980a11e403b80ab00be19fc38985b108f2110c1ec83d70ec2300a285c47901e600a424f84a10936300c6058c051fa20f6428540a981622fdc02f810317e601dc08280ab01e600a41cc819d015212443888d8b0a4211e424f84a1093619fc6018c0b180a1c4c7e883d9070215942214521804600740d380d10e22362c054849102062fcc0ce839901622fdc083810501e600ac014875b10a6301435885211d2a2fe2429c02b0152214c39b8c030922040c5f98077015606740588bf700be04140838023003a069c068875b0cfe1c4c1ec85e90b62110a429c103020e1552358c05f0b62170c3588bf88eb71d6c605848918063b7c75f475b834e2b6c39b8c0308fa301c3ad848318091d6e25e84c5134e187428f85788e6f147475f4711815212440818bf3033a02c45fb805f00ee02ac059856918161c4423e847b1806301428e90e88e2302a40818bf3033a01dc05580b117ee017c24880b3004600740d384790bc73c04068456988fe122424ace091805124600e8023034e034c1d580d1092a301a054c10317e606741cc80b117ee041405580f3003a008c01481a7181a15a406983ab01a2301c2488493091e300c6058c050b521924054875b0e22178c3b185658b6214845fc40a98756301c2498c0b0152362c39b816f0aca060c2bd8d1e8ad330340818bf3033a02c45fb805f00ee02ac34880b31b4a1cdc381885309f215a42088c028ad313e428e85691815214e0818bf300ee02ac0ce80b117ee017c348867f0e26373439c8d7110a6302c6aa85a9180643a42118c05083a301c6b78c009aab19241cc80b117ee041408180ab0052069c2f185b10a422fe466683170295214e348802b1cd6214c601421d843a003c2064853a1de02c45fb85a900be040c5f98077015606746e68d710732005c0148317199a087410d8bf903aa27547a08bf517f644547884691820a040c246848b090e302c6018c051a5243a2290c39104c5142e221837d1c0502ae0558291016300a46c940ad89ba381a055cbf705422ffc14a8bfb004602ac00e8f1481572fdc14a8bfb05422ffc1488d7d0546303424d8c05093e300c1ec84a1181600742858c0705362fe414a8bfb05422ffc05880ad015603cc015801700460df47fd838b17e63f4434586910e26110c6b785b118023e1c5fa81d5002200dc2198b9c8a170a8c60681a7092a36a2256c1a3033e06945f88bf317fe05844298bfc8947069c0a3444180b615f423f83ab0e161c7c25683e5092e41a427c841683d7051c5f841e988822b6c0f481eb0a1610a45ce84d51aaa14847824441805a105c8748ebf08f212746028c0d181611045fb81e717f216cc2138429083a30245ce8c011e0e15f41eb84a30ed1110624e8c0b08f2109c214841d18122e746008f070afa0f5c01c87691e5a1c84116870d17ea11040f08f8d8b662fe27a3c481054a36924e3c231217d12b61d584a5180a) (ReplayFast.packedGroup 6 0x2fdc0ec8c0301522fc405585a9001a38145ff85b305622fe2075c0cf021a001c60580a917e203cc05383ab1eae301c5fd80f1055a0a9c09f8c0d17f21a0438680ea821b04245fb800718160764601810d07563d5c0058c0717f6033c07882ad054e30345fc85a9199a3d74075410d83b2300c0548bf109fe302427c810917ee001c605801d004604340d08bff00e6161410e8b9d181a05b46a38c07126e2fec78983cd1e0505b60678f1e821b02a45f8813d03b2300c0548bf109fe302427c80071816043410e8c0c821b04245fb81d9180602a45f8805d015616a42908007181602b45f9807b021715446024109800e302c05882af17f20adc606807901560aa45fd8f5701522fc402e82b517fe068433f871301d702b45f981d9180615443b18c048017007401181a701a60eac0688493180d001e0038bf700160ad4058400b800e2fdc014816d17fe03ac0ec8c0301e602a45f8800b1c621a0c0038bf7034614140568bf30212017405580291b32371c5fc82af021a089c6068ec30c922062075c1d9180603cc0548bf1001638c4341800717ee068c02e80eb1b8e24a2075c0ad17e6042c56d8f5717f60aa487b400b800e2fdc18b80290445001e0548bf1000e0c6c10d8bfe800f002c5fd81d9180605c460685a901d602a45f881a30a0a02ac07983a7000e366210dc00b17f607646018171181a16a407580a917e2069c18b831911622ff2075c1d9180602a45f880f3054e0aac5fc8bff063603ac718417180162fec0548bf1034607646018505015a2fcc05580f3034e0ab4248810d1b320c5c18d8bff079a03b41dc8177039104360568bf3005201e403d8bf9021a3012005c00b1d9d02ce2e1910080173d5c0548bf1034607646018505015a2fcc05580290462002c2d48c0d016601e403d8bf9180a0acc086c5c302fe098a059c0a917e202ac0d1815517fa0764601850501e6366418b831b0efd002e74b800b082502b6056821b181a007401181a7055a12446fc821b181a02a45f8819b00ee0764601805d015611e424d84a10cfe30146058709016502b610d8c0d01522fc40cd807703b2300c02e80ab17f63d5c247867f0e1202b424d84a1180a302c059c3d90a0a102a056c0a917e2069c0b3821b181a2fec0598171062e04345fb831b17fe008c00e80d10056005c76a83c31ff602b41ca448f81522fc40868bf702e20c6c5ff831717f602cc10d8c0d02ce0764601802b002e007401181a708f2120c0688c051daa170c1e18ffb1a5d05c65fd80b303b2300c00e8023034e05c45fd8f57043630340548bf1033601dc0ec8c03015603cc6cc84f90a0a13fc6058c09043b128478f417188f211f42f140b3843630340868bf701522fc40cd80ab01e60ae41598bff17f20e040598170843704345fb80a917e2066c03b81d9180602ac2d4848b091e086c5fd8f57092a08745ce831b0a162ffa10dc48f03b2300c0868bf701522fc40cd80f3054e0aac5fc8bff07020c6c3af821b0d45123e0ec8c03021a2fdc2d480a917e203cc00e8023034e156c2b280d307563d5c1d380d1180e2fec18d83190926123c5ff8bfd181630141e48e290eb915960ec8c03091604345fb85a901522fc40cd807700ba02ac6e6867f1ae21c2410e856517f6275479d800f027a104a2b2c0a917e204345fb821d06322ff418d8bff0ab63cfa10ec1d91806122c0548bf1033602ac03b805d0cfe1c246e68d71021a2fdc2d4821c8ab70764601848b021a2fdc2d480a917e2066c03b805d01560c5c1d385219b9a19fc6b8870904390e9e0ec8c0301522fc4079801d0046069c06983ab01a2301c249848f18163474602410d805204340b6cf571d662fea086c167021a00a405882af056a2fe45ff8d8502d904360ec8c03015200a42458c0d056e089c17884dd021905b60ec8c0301522fc403b819b01e602ac6cc84ff18121414605805d1b9a1bcc33b868902da0e9c0c183c50ddd142e15582b117f62fe47ab8231143103c60548bf1003a008c0d38e1b01e22ffc6fd831b17ed0e5e603828795b638ea124c231138e000c10b42458a1e3c120ecc0a900e62e742138f0481d71a1466640b38d1e1bcc35b868b0d4a076418d8245042e0b041d340a9815202cc60682b717ee0acc5fc81d9002e02ec1568bfb0492040c5f982b917fe0e04082839701d603cc014828702e21a3c35b8c35048909261188eec8167092435180a901662fec1548bf700be040c5f982a717f20764075807701561a4433b850b18063cec3be806f1739142e05480b317f60aa45fb805f01d6040c5f9807701560924348867707563822124c10317e602a40598bfb05562ffc1538bf9070203ac079821b8d1205c2059c0a9019e00ac014821b17ee02cc60184170282088a059c0f302062fcc054821b17ee0ad45ff82af17f20e040758f5700ee02ac1248b9d00b6122c0598d8b02e1092605480bb1cb1086e10d823113aa142c5ce421b9eae03ac0818bf300ee0924605848d04362e7424a850b8852300a24acf570b523d0c4a08bf4843703ac02f810317e601dc0558da50e0637346b881a7092a300c2d48f3b0436003c18b841309f2052a24ac0eb02062fcc03b80ab0cf200e43b0424984921204245849484933d5c075805f02062fcc03b80ab1b4a02a4067802b0a1624e460140eb8152033c05d810317e6))) (q (q (ReplayFast.packedGroup 6 0x3bdc000cbff000200345fb40678666002a006c00d00f224a2006c00517e2068400580d3017601cc5ce805b0e16198c1cb837d001a2fec600810d02d900360028bf1034201cc5ce805b0016034c3858663016e02d40038adb06fa2fec0aa8bfd06460cbc006833317e900360ef8c5480030c5c0028bf117fe068400580d300e62e747828f0101da2fec118800d1802106c6018067000200246bb89c6801b00e40b686790cc600246c38216800b002c0768211000a300c28e8c0b0a2a30240398b9d17f600345fb800b01a603ac3918287180e02a623f857d095d00165fd800d17ee0a540398b9d0462084427c80050cc61bfc6c380ab01520864007840e8157084427c80050cc61bfc5fd800d17ee0a540398b9d0462361c00381a7180e11f4205800f015a085a002c007034e05140398b9d17f600345fb8231042213e400580d3016e02d40038adb062e18e40028c0b0a321444604810900e22fd401c814d1a3231546004005852a01cc5ce8231001612247808c410492001473886aa801b2fec10884f90016034c0398b9d00b6001c0d38145066a0cb45ff8bfd052e08ec0068c030156198c3b88c0b091207647808e3500023102055c00d18062fec3768073173a069c0038145065a2ff411d833517fe0f1c14b83170016034c05d805b15b636545fa80ab1812379c605848903b235a424283a917f230143248ddb181902ae0398161173900360398b9d034e001c0a2832d17fa084428a81611811002e00381a70016300c0b8800d093a302c0d18bf10156051a006c1710016300c034800d17ee0dfc0398b9d034e04fc5f881a103462ffc6058ef917f204e4782876b0b0a384a09fc211015705c40058c0300e62e740558bf10346091460540ab850e301c09f800b180600345fb837f00e62e7428a851d1812302c2be80eb0e4602aa0b8c287180e04fc0058c0300d20dfc0068bf7052a01cc5ce82311eae001c0d3817117f207a4600803902da19e4331807b0012361c6028217092e0c5c77c83aa83d3002c20e8c0282e304fc1bf800d17ee0a540398b9d1eae016c03c8da500e62e741bf800d17ee08c41438c070cca05b4600800b1806106c075416d807231020a6c073173a001c0d38161028a0c945fe413f80e62e7409f8f050016300c0a68c0b08fe31420a6c00b1806143c628800b18ad04fe0058c03000e069c0a3851d0ad2302a09cc317000e069c09c8e528217001c0d384f9027607aa054c5a91f11002e0058c071f1201cc5ce837f001a2fdc14a82311eae3f02033c05b1b4a19e471a86a5000604f410b400b801a2fdc0398b9d06fe24dc005400d829a0adc606837f001a301c1578bf900f20ad45ff82911eae01cc5ce817117ea019c054813f180502a62408f5700e62e747cb80a9188219e433389cb0d923f4a054cf9703be01cc5ce803100723004217820b01523542033c37f029a0a441578bf9001a301c03c80c1027e300c033810a827f01cc5ce8277027e302a085cc0100e62e741bf823b17fa3d5c0a682b7181a0abc5fc817117ea00346038481019e016c20483d508763e5c1968bf102da1c0c20584f90a0a3c7c605400d829a0abc5fc82b7181a0dfc7ab8073173a05c45fa800d04762ff421184350152300a006c2af17f201e415a8bff056e30341488f5700e62e74211842d18063004245803900e219e433181a5033a0034605810b17e505c601b823700e2199c364821a80cf019c0398b9d000e2b6c11b823b17ea2ff40ef8f97065e015c71e8c54829b019c1bf8073173a069c0a68c071b3a30140f48c0302e2043611b810c83d305347044171829a301c03381a7087a05c46058493218a03445fc85ef181a16cc2f785f30b921e9a0b8c48300f60534603837f1eae01cc5ce85ef181a0a640f48679006e04320a6c17118060dfc15e8073173a069c6ca8bf5006e08dc62086670d92159c6c9814d195d086e149821a87572ffc18d8e52874f00e44ce437f97f60df656d8e60858b15f4156ce65188109de20e8c01084e30240398b9d095a110210dc2670589084600384a283cf1c0c723840a829b303424d8c050942302c1ec807b03a601841d58479000e069c10881df03ce2fd45fc829304ce07a46e68da51e421adc3818ef1081610342da814d0a0614042828e0b17e20dfc72f41e99c2a07660d181a51cc505c60f48d92827f109c24e813f082e1474782416d87560ad415782b717fe2fe460681a100f23d1a09fc3ab005a0f4c1ee83e51802301423d8f2b1c422fe47f68c0c821b36545fa4109806e034c038823701e303b45fd40eb852a001c0d386650d4a092478280ad862e0512055cf57095d02a614c8f5701522fdc4ea8fc081533e5c1968f04801b1bdc006876317f100361ec84870dfe1bc4206400783b2300c0568bf3000e1224241810b1815001e003800b981a17ac6f24007827e03ac0038c0b003a03c45fd810d01522fc40848bf7001602ac0ec8c030b5200345ff802300e63c4c1e68b9d093215fc208822d180a1c1c5fa873904ee3e342ee413f81d6001c60581d9180604245fb800b01560df2078c1d9180604245fb8007181603ac00e802300e6351c5ce8937180d03ae086810917ee001c60580ad17e602a45f880ab01e61544602807b01d603c460682b917fe06846f940f181d602b45f9800718161544602810d0212) (ReplayFast.packedGroup 6 0x39147aa478f906e01a403184bf105610ec1f88f4f0e8e1a64398806900c612fc21d83f10b2e07143c789d310120abc76684010f72043c23287fa93a714d469649cb8c3613ca4cecd870cc6271a4cac47d081525066fa83209273186c27a49378a76205a1b4c3691919053604d814c8e73049427a861b061d165e39c85968feb08bc5e147ef8baa3cc22b2c3f50ac9165e3f787f48b2b16542cb493186d2322a3f7c64b0fdd03c639f87490dc21b0436b80f0871b18741c690f4925f044c894492988b219f2426c64b125d2006400884c921316cc67648df80fe3f9a137c6c104dd18963148624902311ec22c84a91bb2023227fc64b1225136e2a584f686d30da428284fd19f90da667f84ff1a010d4e30e84dd09b600ba1a7c34f13e2237c1b489d2869f0d4c48a834f14790d4e1ab835311e50e5e40883971836117464948cf8a6614f448448b1890212ba442c1ad0b1521f625f8faa90db01cc24d8ea4898b13142fc42518ba2166c12885c690d7126c85e485d81023eca429c0771b690e260d88389226920666a9863c8e0b1c141a147b780b23ac23d3c66111a61e660fc81fb12691dfe3bf85350a8227a23bfc9dd0a7627823bec48113291de62b685568ee3013c1a3476580f20a4c6d247638c2a186c0348e1688bf0fd422f87b68ec313ec27e8c868ebf11cc624846e8ebb3f0c7e4475b886e11da39cc64f0ca6211a389cbaf02ae311a1dfd015077d1c4689c8897022226b2285d0b31a6e142a383c1fb06551bfe4c688790232283a379c4cd09e10a868908113022226aa14ec2a1053a3312378c9210c9a2442377cc9506010e767ef8cba87370e741cd46ed8c2a183c30d8f668c4b18ac31289ea8a0318b428041d985e20762358c5cd21991ab62a58edc8d5711f472546a38bae3cc234fc5d322111a4616990e28d1f00cc881468b8baa424a143c195050d1a16266910e804f01f401343eb8c720faa341c2f121151a062ea908c8cc30bdc467465997de190232bc621196919262e68ce28c0f189454845f38b6224c22f1c0e31ee517860298d4e8bbb0acc2e18e9e8b83184c7c945bf834a19242f045b9856a08922b2c58f0a6615922cbc58f0b2e195a2dac635140516060f091008acb1594696410b835a042a09dc2e1063d04de09d81371afd15fe2c7905c8833106427845698db21ca22b3c3f510d6159679b872e8ab70fd42648113183914862678aad1c6d142e08c8186892316845e084908a0731840a245018b26176c2d644d7945e046444244ad897e1532251c54114dd106620c858a892f089415a838e892b09640f8449185be0c021d5c6610755123e2c787b6890f0b843b2448588fa12aa0afc1fd0e821b3c0af85a088f3003430b90e08883176c53444138a6221aa208c207041617546f1440f9c5a390a1e9c511213d0f1e088811710f90eae2c786330c0d0cae16f832a87532fb422c8bea872f2044647437f803200a4095437d86163bf21b8c86d022604444d440a381c6028a1afc1191ffd0cd6620847d1e990cce029804f032d05ae70890c280f701ec0b5432f87ea416a191c10109ad0c662dc8f3907050abe2ea8e76850f038c026809e84ef07ec68342458ca2295a11ec2411dd2285210cc5cf1eb1085e30484c08423166c00641eb8ba2094c14641e9945608f20ecd03b1dd20eb40818f2b068507562f38e48834f3b843564171a0360c4a0acc77921910546172830d1d86080c0a0802e829b175c147413f8a921492086cf77021a15042a18a668273242c1b089b2821b3ddc5438f770a7e29b2003d021000e0434622815d176d04360ab81531759042e68f857882130b4c1e840f185be07f488b82431f5e061418040eb8486442a05bc53310d502b629d863c815706e42bc40738ba2094c2e54067824e2ab4762400d889a3972005c203024e0c4a004c5d706bd001e0a8815902c22ea2002c47f034a1c2a001c2b91b110006000800b01da1a7c5fd400180020e5c23f8c0b0006300c0028073173a09146884003801611f4780400180062fdc000800517e2002c05d8073173a069c0aa8bfd064e087c1e583b91d8a0dc2001c00517e2000c5fa81d5001a001c3318d87042e0c645fe80010016034c0398b9d00b604e438583cb0011001e0018bf500e62e7401b800d0016034c0384003801a002c05b8073173a001c78080670cc605b460080030d561a9438480ab00f201ec5fc911d180902ae0398b9d00160014780816d18023c14069805b1b4a042c20d8c031c663102001c00d001600145f88073173a3c040338663000600040aa8bfd0796085c18b8378800701cc5ce80031881019e0008073173a00145f8815517fa0f2c006800b01a6016c56d8d8700121c2c09c819b042e35ac5f981d317f234c413e8640801301e403b800917f22fcc7b88216801b002c0398b9d046203c2000c00b01e2002c0698073173a016c0028bf117fe06840068da50d4a1c2c331800117ee0c6c1244001800200145f88bff034201cc5ce805b0016034c006870b0cc602ec7d4806717e900360008bff000a2fc400580bb016e001c03c807b00122fe4602800d17ea078461b8c01015a02ac3318d8701d63ea45fb40eb8636085a056c00b017601cc5ce8231044e2fda055c00b00e62e740b68f00801b00040028bf117fe01cc5ce8237001a2fdc18d8798801b)) (q (ReplayFast.packedGroup 6 0x174c8134bb78ba62eda458c0df1161353e42690368e7339d439c47ed86961fb209bc05d026d352e0308e3482d301dc0b443eb80560faa03dc06100f509de1b182768a2f0b9428b42c581ba0b123bec2990ef9148630f852084930a541244bb185262ec2534d00314d1070e2a481c294d729ac88342a385463f02146c2311f29048e146812308e9311e3258c469a8f01547274d39a1be42c40a44d359866114c0668133186d34c602a84069a53341c6104d1d8c96128a4ffc9ff128d345673a831d863a33ac7564d11874a04ea683c40507fe2fe441587d689ef13c427b84d117f10e1e1708386963f152c0e28b1e9197232c29e88c6935f14f429989ae93cf18a431589e69a0b0a546cf4d01880211da67fc40500a613da53aca750a7a41fa67ec17d150a155c30d8a40950b05f42ac4805950a201267dc54114f133de2a08a7c99eb29f429e8a9e99db135476f85531d0e0e267b7852483630e240d88133061d1ce60928739061e33ae20283ff13d5338e1b283591181235646a895293df27bc29e89e297b70c3418a812113d51ee63dc89eb061d275e5ed88f706ae275a2dfc48d0b7d27fe4ff80eb1445144e186830f1b62144a56dc2e915b5333630085a2996b194c32589d6883315ac20c4c9f82ce34e2073c0e705113256071828a9927043c0b3818a947730cc7664a01929a28ec0758a00991f04b400043b181960ec47604c8b8c9619444f74c878c963186328891298af192c4714c55812611ca628c6d71fc531267418f6f0f1923fe2a48e83205e114a467c8cf11fd311e3298ea315c129d653a853714dd039e073828a988b12f425880d09887194c7fe4a6b8a8214ec5354c4186da0dac4794c3d805a006c1044c3b8c9630e63288a9e986f3dfc24c8c32986b34fc19c41ef83de1722619c4cf1ef930764518973010e296a3d7c36d0f5d306e30f84cf0c3929c625a84c301a120164028a7091ff23fc29b8900981b0c3c5f985169817427c7c74c098c96194c47b4c0785ca0ca40a380fb061d2fe60938bf88af315e40d9855897d70a245f5828a980b00846bd4c03a21a13ca251c53b0945150e29d854315112fd62678bf4980306e40684bff838e03425fec24319d52fee1b790d48f1b15ac3c64bf9823e00ba5fbd09f06852fd630f8aad1c312fce07d833e8d071a0c6774bf1876a0342377c4c902321bba5f7c0fd0255299e5018a6697db1b847204419899a1062379c5450de510663cf854508312c7e0928b1f09e51d763ae86f897d7013c1054bc388b63a6a078c59101e12ede16b8d4a81e303c42d04baf8c3e396a5d6c2dd1e91058e157861f02c5134e27a83a109a613441018201005d2ea60d4814a974f05cc1654ba585be417a1d4c397075205545d48ba508b2115c61c4ba599ea117461d43a987522e9c22b845d17492ea661e8cfb08b633da5d1c1fd06552e7680986e4963f049430d905495b70dfc189485d8bb24172009c01310b9237e00988de86a7004c1a945e180261782207c013081d05c6009817082a3004c0a8432380260c8a0eac01303a92a460098c368007004c0014a69802643fa061c0130185070e00981c294cf004c81642cb80260b2a517c0131b3528ae0098c329433004c8554a03802639424f5c013203527760098f0891cb004c47249d580263fea4e5c013201d27160098c9e9273004c789493780263be2466c0131e2921ee0098e00908f004c6f7483d80263aba41dc0131a8d20de0098d149063004c69a40d180260342017c013005d20ae0098d0486bb3e941ae8f68904f0b846b9426f84de3282410c6211cb5205e19490da890f164424347c58f8a3ad2377c6ef10f5204e0108e44901f3fa440a4809848638ba3ffc26f1e650a362eb809b051909be13787488ff7021c0c547e9802643840bf8eb9089a17341c5840f0b92345425e808f811e11ca3eec2531b7a01ca3ecc43d1f751f4605287fd009a13d23e5c61d0dbf004c7164101850e0654094812d02021b7a3dfc3cd1ce51ee6009812121111ebe48a836511991ea607d81468f2b27140a343a987522e8a3c7c3d507f119662e78f308b2f043c86543a192720c4a18ec12512723ab2109c2291585058e72d857480d30b8410983a10639018e4e58312803f1504089845e803b044c6214013802601a4423401380c6165c1a28659003a004c00f864b0c9a20841aa836102c61f2c73690cb041207142ea8e77025519663d7864b0f51058e41387d880d3018c325836d0f5d0196043827480c701943288821097e1964325859700d2018c40b8629126e07140b1854b087620ec41883f10c7a34247a7416380ca192c3ca8659126e205c2cb801d0026203c095892f02261ccc343869b02c6061c09e81670fba40ec86587e91e8a1f423bac775125d196603286511042192c03480630a9212fc21d883b10620fc43138f4f0e8e1d1434c87730c7a194441085490c96165c2a0880f1d9a393432c810f0ffe07142ea879508ca1efa280c13d1ea1019603285010a963d6a280c5011012004c00f87a910560fd43fd85d30cb23cc43e5820b022e07ec3b1caf30c81140640480650a5e20dc7ad8549102634b439787451e9e20aa032cf5b106e01a403280630f1e204c7af8763108e12fc415843b0f520fc47a7873f0e761ee47668cad0fb2196410a85cd0a0220f23dcc4bf223e) (ReplayFast.packedGroup 6 0x23ec48a890b120a247417083f5194903e673a812509a610141ff8171005d01ee03d89d913c227c44fc879d13d101ee66582e100f62ac455382cd151e167c53d407b86aa0b846658215103a164c4928cc90b2608541aa82e1048625347ce81f90b5e1cfc037806d0ffe077436c874b0cba0afc2da83211d3603e41d1807a924b29dc54589250992250240eca6115562a4c40e8a7e9203049462c48f99202150447c4c6d9b6231b269ecee71dc615fa682c4b90bf116be31a82150b5e3cd2680cd3112d20c4a62dcc5b14d91e0e5068a090f06285a678ca77114227c42838a8a99db27a43c9887299c3237431e416184463e5c857400b80160c34100816093a3194c4e84ccb999627a431989f4999718d431b8a8e9993257c4aa893d12ea25944bc83f50c6a167e264859e998725940438a5088bf29fc558845f14c1237632888dc919f286c4e688cf142131e65538a8b13e22f6c10a813d18f132de4c8822498b70fd4528494d83f2316c79a82cc919f04f410a894c8a63233c488890b0a622412487c65111f3243c47c87c51201007610a813d0039329631b906e91e323c454341339efa114c37c80cd0266155264cc3f513a52f6e5ed8aaa986734d469e8c3298cf257c52680871129316e2d18f0b0b1e2ac240ec58f09922072492c92515153166763842f1d990c8e017832301f6149a1f6ccab07da3a0a4f5c9eb0721315e0ea85c69843020c05a84b90ebd30466088bd4881f00bc228840e8b5b163c2d64c118c2e42b2605c62b0f892f9e76a84c497bf12fc2a58bde882b174c25c8d00827f105409f4be59d163b6c0da83909123285c4f8813b15150f061c7889107812f8e1ff8bf897c32a5c09e89fc97bf22140e44bdd824e2f425edca17048625c25ecc0cf202116ae2c785ab17af3b8c2d048ef94fe23bc50643ef8c2618441f74bd39486193c55a4bd1905634a25e4ce8b1ab60e42524ca971506141c456494ba07a1f9e32582448f9340c42aa452d8a4e109c29647b997b6080410187b88477321c378422f845e1f243f3823b12950f9e18483e68ae715cc2b8883089ff13fc4884a218c9a27b2500c35906da2362113c991044d0a8e11682a2925f24bc4d749eba13e0ce24d7cc5711c1269670787809347356479383d09293383c3c5416193d625220aac15519b2055c63d415582c2055463e494d98d631e41358c109213205c605469f918623ea1e4c2cf079209741c74233994e30bc1358cc4845f08cc11782310d3d08ce1198ce1121233c2119c2331299265e5f28997045e08cc5ef499797a608ec66549959aba357c1e849938056006c09549918176032c0e5498f847608e41198ca492d7319c799494d97ba2f842d98bd68f93330c3e48cc892972f245e8494997f20c3a497c13d1215249609e89f091e729b409e89e091e304f44f648ef8486257a0e8c30d061e014c0e848e79a8e0c5222fc58f08bd230e32588fc91673b7462448818a762a323a8c7410ea2328c82285b690ff133c34083df0ab110062008ec6858b11fc162487d8c0213a2299c5330f89219e2b58ced19763a0c2b5817f1ede373c29247fb8b26176c82e47c38baa02046d0469f97c62f9c2d98bd88a6f26bc4d18537134905c610081708b3f16442cf44db89b6341c10080628d03133c5248f7e813f1a04329809f0a76192c51b841914651a06237809e89c31384651446f8a821e1a04fc653013e365a1a7c1fb1931027e04f8cb483eb0bec2ff863c824727ac18640b79f3e43742fc409f8c560de405b809f069e18f43b786e303ea048c340865308dd1a06315863d0ede1a4c1738d1b0df63c8c695810f02ce194c440894d0ff6288232dc2311a09132e6af8d031f9907d6329862b013e0d3c31e876f0dc602dc09181f508df280451f41f5a0e20b9c65b41238fde02da04fc653013e02dc315837906b218f43b787410ea23ccc65181f307e2346c328812308de07d434f843d1d36192c46a446f8c560d6431e876f0e823ccc328812319460f1e1f882d58de621f2091c94b03f223c204fc0b7024618ac1bc83590c7a1dbc3a08f3303e6421c1868d1b05d21a0402682d50d46027a16ac5d501760b5437682888247194c05b862b06f20d6431e87ef0ede1d0437187511e6607cc779812303eb07d40fc89490f8a251a0fac8ef0f8a23b2091cca307e2047422a846e816f194c315897f0c7a1dbc3a8872b0d9e1d041bc80b718423a747998ca310fe010c27c8123025a0f1c46188670f8626440fa811307e6139c62e84cb086a109c32d8c5b18b21c044ca41238c5618f43b787410d9e0abc091487f8c5625fc31e876f0d9e02dc43f872b1166239c1e3c3c70f41239e433892f132122ce315897f0c7a1dbc3a08ca307e2164480486cf05ba3f5205bc62b12fe18f43b787410d9e048c05b897f0c5618f43b787410d9e048c473854922960fa2091c12311e62534434899682473ccc459912b03f2249205bc62b12fe18f43b787510e561b3c3a08c430baa16447998ca303e60fc40918e77016e07ec3d0811711dd239e32888e712d623c40fd8df0816f264c4c780b71321289e088830293ff090c2ed9066929f0f5419a446f93fe174c25c846f087a16dc74d88d50bb6253a4ffc9ff144d35563258a269843265c3f6888090fb152c61084db09a221f47358eba90ff264c3f6887e9aa7))))) (q (q (q (ReplayFast.packedGroup 6 0x18e0318c8700c601ac3258131134a0c7400e8ec5222221346328c3903f219446458ff3196e159452b4131909a01b63288c8b10c204c454f406380d6192c03689171236238c3d9813111a62c7c03141318cc22eb2036c06b00da01ac1bb8130856b21c404389a08263187c32085f507a216e43c1406d963e2694031c54b00c62f7400e82e91a3612fc4428e6704aa133c8178bfe80d727dc035864b00da23e448b890711fa14f43e2406d80d61db4035864b13ee0d4c6a7406b93ee01ac3258917120e01b447e406b838a0ad4325813115b612fc1118cf719f614bc2a08897149e01ac4f143538c7a1dbc3a081690a02297a15ac131134a192c0e289f70c7a1dbc3a088270e560074762810f22521cd42ce8a8c826304c415a813113ee0d4c4874365917e245c82c88d286a704c432586511916218422f896e856b1a3442682b51196192c67a86611dcd0ad63258cf50f323b9a098c1c50d3a0ddc1b883650a920d4c15a8549025a10e42fa83cd0eee03340a58641159204c457d47779d9606fc41842b588722f1411282b507a10dc61bb864b19f633dc3d3812d197a3b9c627874909c61b5c44b89e30fda26b21b2c12d06ee27dc31e8cbf18ba1dbc3c4837110b61d040fe8f3506c90d4e3258353122d1ae64188a0307a11a7634e86b9134a1dfc0e2810d0fb11ae63bb83f10d711dde34e837713ee071468e87768d3b1a744d2877f038a1db43ecc3f113ee18f43b78d4f0e823b247a785a5120607e44ae477f803a0b9c76289931a011ae635c89f70c7a1dbc3a086cf109a3d3c76489df135241644ae4777844240a41f8863d0ede1d042178c5d0f123d3c1b8469d8e6a0fc435c873513ee0fc434e4735897e3fda34ec63d0ede1d04328869c8d731ae4346c7490dae192c4f7868d10c241646a746b98d3a14f432588268d3b20042d28d3a8d3712fc7e5469385da2fdc1c8468781b22042323c64b1b5d18de31c89ea8c6328ec7668ed707be34d2312c2ed075a3ef430086111959180617683ad1dd2217c4f545af8ab243942aa4487822e121a2b4c3ad211d0e1e0b3838680d301a41394565810e085461245098232121e64b8fe50c79117e315877710d10f6e1ab898086d70db467143658c96234a190c1c703a909c67e18d34841b0d941064227836603420b8c25514cd0596795903880f7350c5f3406f86d60db447b401d8c9604cc00e864b00de01ec0b2817112ae276c527862b0a8218f43b787411e6a297a0b8c06f02ca192c0ed862b02e201b47fc41db90ea278c00fc01f0a8217ec3e241718a922b6c32584bf0c56088c0b48cf700d6150444b406b8b1e01ac00f896080d708542c781f9010e16bc7ce8c25081201ac3fe843a82d31f1431e8d09104d05963258d4f13e630744518a790c5633ec31e876f02261a4c0c58167197501ee00e864b0ca2059403d84191915059620c8a5680f7192c037865100f6106462f896f153e32dc04381f9042a028c612407b8832353a037c64b0ca2244c48b88fd11c618ac20c890700db15043e24069846a09c200ec07b0c360b6c17482eb003a01a4037814902ca0d1418a88e7222201b40b4835513d221cc49e89d90ab627820b4c85711f6241445e892f07ea021c60c416582d205c40a481db044e0c8449e88e113b205940fc83f520ad0c86190889914a225944858c5b03f2021c089905709d218043ec912286430c8439487931932221a190c6d9063d089e44a8a4d12be2414479845f03f2021c36d8c73181e1ae4882865f04ea31ac1188bb283b729dc54588a1112215a43c941718c62191c1d28cf113d227644f0877f09920fd434e858f13e905a64e68a17141a28444a18a0911d207e41fa8149090e04f43fe8c7482cb33b44f0406f80d2007403d82eb05d2186c69481490c9a353c3e3822711e227b448881f9204a31aa036c9f106aa2452034c01d00f60bac16d8a1f115a29944be8921010e01a40a4817122221ff47634069952e2a0c26489fd0c6e21144568be106aa292408987930a6a1ca439986d90e6a1974343869b00d20c8428483db02ca062c0ed848900da01bc0b443539236241c47e85651219007603d83530039167631e876f0e56167200ec01d06b3192c099c36d06b2238a00ec2e904460bac0a4861b003a264c4108132803b189400e864b094618f43b787410e56209c2cec7c511121e4c52945019e6a255a00ec64b14f22aa448b8a8d114600744f9435380f6186c1748d2919d60bac0a482231d8e0c1c46e86510c96322c54f89130a022a2203dc07b002e00ac014863b0c4220842ce8352904f29f453c8941120d117e5368d1113c105c64568a6512fa2f840b8845e8f072f1421c84331dad121e4e68877142e28444a18a0911d204f40fc845f810e303a0b8caaf20ea25f203dc6210c760c4c0879111155620841868adb0292264c1a2822304c2167430e84c7090e05c463c807b18f2332c53589590efe163c4678827129901ee22f807b0f0505c6485890511d214d40b844878c961894251863d0ede1cac2738a0f14f22a0424389e297f3193c4904aab8c42049c60d86df1865250679a8960924b148475648d7922214fc482481d85ca32b42cd8bf88fff188471b479d897210ea2cfcd791a4e0a2a269c36b11ad10164c8825c8747215c47d808711790b3668c8e7a83bb0ccc7d8417191c2) (q (ReplayFast.packedGroup 6 0x1b6036820d0c9608fc432845f12c108fe325815f03fa1dbc11f82fb0c560b7431e8f4919ed0bee22f89e2847f07f443a82dd1e92229a106c06b05f2308c106406d8c9601b2106c16903d1080e2eb82d309760bea0f4c4bb037e308c2e98bb70bf21d7c222883083b7113403987dd0c2e1fa20bbc0e30ebd01ae0bb806b0fcd05de0bb806b11b9069e34c818a82ef01ac0bb85d51cee0d4a0bbc17700d60074660864b13ee3e5c0f986511916317c489896f153e021c2c78ee7042a069c3a2823f185e1dcc1858ce102ba0002035c06b140201ac00e81f30c96276c31581db14c63ccc3a287730c7a14bc29d886714a5076e410817682d306fc190406b80d6027c00e81f30b9a39dc329864b181232d43c389d707ea169439f8749097e1cec35781e9148901ae325813302ee0074035854b19fe05a41008bbd17a105a60358177134a00742a58cff1f0230f43108ebb1cb6071c318856d14cd01ae32581db003a07cc0b484bf146a176403589071a7a29f20b4c01d0c96076c31581f302d201ac5408f330e8a1dcc31e852f10ce128a0b4c4bf003a192c0ed862b03e617340b48cf70b1e3b9c0d3873f0e76150448381e9842a07a42bf41db86b2076a001cbbd146a04242f281c70005076e0bb801d03e627dc106864b13f61f7c79987450ee618f429783b10402080c5e881da876307cc4fd8f330e921b043ef8875127e021c13982410486273c1d88fcd03b6133c81783af17fd08362e68e770c96076a0bbc17707b608340bb801d03e6125416e8f490c96297a24ac64b13b508360bb864b134105de329817712fe05dc325801d03e608343458cb4841b3f5c0bbc64b041a192c24a801d02ee0abc1034177803a07cc0bb89e305ba3d2453e44958c9619444dd89c3003a07cc2c78ee70e7e1cec10384bf05a617542fc898910ba234a179c2f30929007e26686570b32135c05a8bde803b007400f8c4280df192c037401f8c96007c00e806e8b370fd427444d7903a1e7a00fc01f003a194c6aa401f803a135c310801f0ca6192c570868d1812166c6d38ca30e8e1d2434c86c10dfe3b141f4810f2222311c4a9818b03f2059c43f8c2a8dff007460487ef0c96194c62388d512a61a760fc82728b37007432a8c090d1a1fe432586530fde311c4a981f9103e1d1c3a4871b0d82118c139843d0482390c30b859b1a51007e00e8ae1003e1e1a26bc01d0c96135c30f900b0ca62b841f489530d1a04447b2468d878e195226bc64b003a402c329878709ae0fd447b81fb1ec51a2e16e8f49148902563298cb52012291404a895287b70f6c1b1834d11b119862e680cb0562315a2ffc6511375007600e8063219242522dfc087183d0f6e1ed88c48b73192c440401d803a018c1a2868b050e0c541b5401d80c60d141b589a51a3600721aec11706b912562cd84948a8b1514459434f86920d3a24dc1b50935121e11884868b3b12643ae456589aa23fa272c2a50b7d126e60390da85570aac3df4101809a0402243c47d1f2905e63258710826315345b8409583fa2eb2031c2b50c9602540bc8063026221340b1831d18c104c60bc80950c960ad4098824598c209140fd8ff90c860fd408b8dd6863b07ec24d82df0fc6190a0bcc1c500c7018c1578131012a192c15a817911fa2164483891f0232249c1978c510e9105e60bc8889149e298c08c859104ed05e60fd82f702ee2a042c8871104ed05de17b83f50b4a1d2436b84868263192c15a8063055e0c7204ac64b056a018c2e8813102f205dc04a8e7703d7091463081eb0937194450a41eb83f60cac1fa8ff882f307140bbc2b50c9605dc031823d026205e447e88891416293c0fd90b3178213920bcc17903d607ec445801f120d07ae16f832b1e920fd453e417985ee23ac37f8a0f03f60fd47b1417780c60b4c7b641318c96018c2e882b51cee0c7204ac5d11eda07ac0bc807d012a04c4501886d0c321b7c0bb8ebc87272b545b1823716650ad615a87ef00c50d4e7fc801f1fe50ad643081c505690bee51a85d921710ad632589a110e226fc031801f055e26b211ec61f1da104c612987dd072642dc24d8ba680c7018c86481310c960d4c15a8661047a255c0af876f0ca2295c27287490dae0bec18185ff021e18f43cf853b14a508f63258131056a018c86483530c3e15946328651047a058c72d8a15174a2a8a11ec2b50262018c32586610aca3194328889f010e16743a486c10dae3ebc6e1823c8b3b19443308ee7153d15960e28063219204c43258353056a19842b2815f0ede16743a486d71b860bec18185ff021e18f429784f31d76153c81d811110f116762d285a107e217ec31e852f1dad159633088650a021d2436b8a268a033b9c4bb42b580c6432443081c500c64324098864b06a6234c3cc89350c3e0ad41b887490d8209cc1208ee9131a090c72d82f886e33b9c4e1435386a619841b88a4f09ca1d2436b8117060513967738a5e86e30d4c1b88c651ff20fd408b8f6486e307141a98371149e222422fc5410a110dc63308371090e1b4c3a285a508be0fd448344878e220c0a22fc81f07ea209a1b8c96110ca0fd408c8f6286a7234c4d6893513420fd440f87470e6215041fa84e50f8904c66a781c502610c7653c8cfb090d04c6031864b183a228c4b990c9137e245c0fb811120020632035c5411815) (ReplayFast.packedGroup 6 0x2e0058069068a0ea40a1801f21aa39b46a88121021e10243f7863900d2188403783db0622126c71b8e45098e0cbc19c401f868a01a41d482e5003e0544289401f8016007c2a283a8803f0ea431c800b00d20b941a2801f0a2618843cf811f099a1a143e5401f8286007c0a841438c720b9486489a302860cec1f7c3b3224a2ffa1d4c0690c4201bc1a283a907de43546a8810f081239141ed8311092a0ce224dc367145912563c38b3707610fbe1d4800b07de102403487ef00de01a41728621068a39b428980531b62355c6868f8119de350472283db062208be2fa85eb1d760b54872822e8813208403443ef80d20b941a2830e8597077c16543db97f223d21d4c00b00d20d141d481c5068a01a417282fb85f6144a1d4d0c906cb268c8658c35093617042a5836486730d9c512431186ce291a11cc3671485002e32a80690016079631083e9219205643108209187a079450c423585ae315a005c34500d24324865806f1346002c86a811b037636b411c83ad0c263a043e4400ba192268c6ea81f321960b9419c82d30212175410083111322347c0d588471a7e0a2c11a8a71146a1764059800b0a9a04344cb86f08017188c20a800b17c60fbc20485ab0752297219cd0c92196056417286211f0230f42898d8d1dd2105472d8d3480d301bc03487ad06c21f3a0e8cd37031904e6454811914fd03c653d8119114901a619c80f1196201bc1a2806905a6175408481c5037e071c43781d1096e125451a82f907b61764250808521721a5c75d82a1031901a619c80f100d232c40e2806f135624cc43788d113823cd43a387310f261cd409c4069867232c41a284d7038a01a226bc61f1cb61892034c06f01e221bc19c893311a22ebc17c898b0b2232a439f87490e961b042dd8069087a0214043899f0ba612ec6a9875e892b075425a8a3486732184078c339196201bc1a280f105a6175408481c5037e071c1d980d1096e28d400185d909420f6c0428ebb05420d8442b891d21721a5c0c640f186720d841a2806f196212540e28905022e22f40fe820710ae04b426b80f11179135e5798e5a892b01bc1a28495038a215a24ac8bd175e03c622f80f0867301bc1b086f081e3247407888e886230bb477483ad1e5627aa11cc2e50472354411a82011cd908e6172833904720c446d88cef1ab2365419e80cb028d0ce61728e6d1aa2048408d8d0d19dd08e61bf8235846a42145f98cee846b0cf419d8f290f5107be0dd83d103820ecc0f74143876a050c19c422b8456263c3fa8bbe845708d411582391795117e75586390c01112e43081171ff1111e3268a1e85e30bc484b43db85160a3c0f0856883df173406881d5018e07ba1e1d09f0f910f0630b861b0d050eee836859a81e307f407843b1a23628c21bcc9b91fb626aa18eca6507ea2a0a18dcf4b156909e626787c880df0d1418d806f004a00541048e6d196209e418e806e84f30714611801c80df0c6c0378279212a43240ac820903ca439c1a290cb05ca188465586830c260d942a581c50a250d9669f902f06720d4e1d983b517fd0cfe103801c8643173462b431d86da1e8a18dd095068a09e403782fb9cda08046a886210baa0b4c08484bf0bf20eb400191011ada0a2a165ce211e4e17e20e8c0d10596433a0a8c63905ca0c341008d51132607440a88d59067d09e6325909a8407423c7f5833a812f0eb47d34009897207ac101806b013e204c004844b0106026c2e7814d04f2025c208427986f21ee2101c20303d612ec32a420383d6027c2e7806b056a308c7988373040e080c320860f0c1602643248be507822c3c6818b3d04f22da418d8923118207f4457427997b220f2101c1eb056a1ab423781eb013e173c798820306e618f43b786cf1c560eec103809916d209e40fc85fd06ca238a15ac1eb146d025e04b877a83d70d6403581c503d601ac15a852f21a21db415ac1eb05ee3c8c15a81f30c9627dc670876f0e823b9c61c42518a8240d20f5c36b03d5083641587ca83d701ac0f5820d04a20f34614814d098236fc0f083331d1d0946106824586ee0422106c20d00d609142ba864b18c20c74430424583d6173c0358d3317aa09140dd81c106ee075422386b8848b01ac0f585cf1a662f540e082450cc206ec1e1424583d601ac2e78d3317aa07044f281bb03aa111c418423f805a40120f5c1eb055e01b20f5c1eb041a192c12285fe841b071403541eb80d601b43e182d313ca07140e0820d0bca192c50181eb0bfd08362ea82d3146a094425a89c517d501b6103806280d7192c099806b0c4201b4106809e812b291447b8f3512a501ae036865500d601b404f809518460862101c62b19690256036864b012901b60368f2300d501b603587bd040601b411f8ff90c960c841a98ff2847f318c101c23f040601b432589e32226241a11fc20300da192c17d823f10e90bee325835305f5080e32589ad00d601b47ee83b104061dcc3cd43b18a8212ec2e9863d0ede07a42ec875086a70b74315859121b2142436986cd0e8a138432e423fa2262162036c06b00da175c73b806d047e0d4c3258a8108be22aa1a9c06b177a0862190c87513de14244f142198bae1134715860d0c16154c2ac82190366179c0ea8c4518a908fe03682f900d621845de84bb02d228d2036c06d0f7a01aa106ce2b00d5))) (q (q (ReplayFast.packedGroup 6 0x2f34019805b198e01d40778cd708fe034c05d84590d0e12a4796826504d21c7c1158cc510a600147878c9b0716333a10bc0ed198d07a60718c2e83a303a45e64151883a334a046c5dd1989022e046808b04d2060c78b8cc481e3214408888c681cf2394691400d801a2462001c00317a5003611c8003907205440e88a1b05a6175410b8003146a430454e84c5096e280a001cab51e96074450d821700060e2c10c81510baa0b4c0638778800708642f28ab1017a17640a881e91382003400189f50baa0b4c16e869101ce07cc3de80f106021b4c85c8aa6843320e40a881d11436085c1698a031bfa094c0718dea842f05440f480030489083e0bf840e83a305440e885d1041e39dc53d420f841e27040a881d10ba23cc2107c4df02a20744553800313ea20e410c89191f0a0d2438341d183a227040f4c62107d205420e8caa71562083c0e8843d03d205442c8800313ea0b8410b83f11f0a11d40788490842f000c4fa834b18ed07461078aa71562054416985d503a21c5c3a98e9b0b6e09042ec828b146a021425c8a5d1f0a118a0e8c1510baa074479889c083a31b4400181d113e9083e157815083a30d3c48c41518636003400189f502a2270416e8aa720f6083c55881d101e216d20e8c7bd12ea00344528a5d010e2a9c1078ab10b22054483d800313ea270416e8419099e074454787d11b761aec31d8eb704ea1edc5fa82bd21de04f44cc420f82a22a9c83d800313ea27041078a5d1c562464103834906ee2c9a107c151154e41ec00189f513820b740068baf08aa29ec0788f85060240cc36a85a30e6221f20e8c975114a297404389c1099e1f44138811100010546553800d05a9025e17080eb074a1b9436e831e801b071418d400386360714452800d14ba000c04b86d50d32054423289748007229400181111381025e0a88975012e286c00189c105be002c77a891882a3025c50d80031382229400581111b921b5434c818702ce0abc53d8f45151e32ec18d4003801a074455a836f012e20e42ea810902a20ed41d981d914e2000c7a541d1956a193454e82d5154d00360e88659001a074441c8218801b025c50d89c105be2a9c0e8800b20f6370c36686e1001a09046858d4d0706059c1cc844d21c21ad42ab86130c361374382400d83a2173c04b8a1b0016084423c800d089a059c74386190c2217246d583991c420d0a0f4c1fb1231074604b8a1b156207444ba8f231382083c0058919111e164455341d1914a3c8c4e081e90bae025c50d800b05a61a4414581f3010a370c08881d0841f2ac42ec820f12ea12e451a420f956a025c50d800b0486083c6e186cd0c8a2fb2107c1f71231080e0b3855683d32ac404b8a1b107209040ec89c103d20e641da83b3041e390462286e7146a1d3c2ec9067154d07a604b8203156a193454e82170cf607a2101c5d304060b3c1598d048407174c04b8feb1072097c13186ed05a600a40f0834303520a3c0a38c4501c628d46898013096507667f582e521960dbc86481e10406423c31c8c34812f002c1d6903b1dd2025c31c816513820c6c48c81c502ce229408881870d2a1b44227830282cb432c1b78f2b1869025e77483ad12323cac04b836f02ca2704227836f138240ec0b38173001607647e388a50222412418141d99dd23cac2f483cf0c72076448c836f1382113c12785d5055e29ec88c855b1dfa375413283e904162be455d8af50062196a2adc28f20a61d8a227c1fb154d0b5645289751e462974227891903f2021c16a8a7b0ab61a6c54742d588aa2ebc16a8ab107e216442d187470d3206240b3887e889f152c2a48a7b0ab62a3a1b4c6350c5a27f21b1c36912610d5e1b18982869b0d241ab89b285af242c1a688c884b3124c60042578aea05ce81d8ee904ae17340b985c304b2113c16b88de889f28bc2fc4259889e05ce1768cb3207609640b985eb038207522f5c5cd1a66171212cc5cd1a663ba412c82ed05e244c42f582070b9a095c659903b001617142f2817d1cee20c406880ef02d2211c074812d08e6018c2e082a118962eac62682310de117ae774836f21d917062e089848bd30eb41768637012d17062dd893b208224ca2ddc915127625c22dad061060116ae1d285b486330e9418c416585da05943494599828e28640a24229852a08a47b544d38ce61c9c24243518016134c1a8456999e6337c1188be8845708ac5e245458aea097a2a0c1eb013d138603e808308e50a362d4828c8667081c3108f811cb60ccc0bd909c898f27f432684c689af183c1ca44c7838a27b224dc1f911c112560fe82df0b22059c26791171b761b921e0c3c10f6a35ba204c0d70ec90f0623d84570ed1077669081dc86d31d841b443a98fde14821b3ca070e2605740a98bb886cb12342458cf8865f184c1e04311a17613ca17dccd30912336a00fc5c30bd1002e005801f0f4a0db4417401f85f6007c00581e506210bee19782fb001607146a74361838a043219cc9170c96245217dc2fb065f002c188cc41122a0d9c51e42fb803e0b941a2831105f60d1400f90c906ca0c460058d4e803f002c00f42f19e5642141c7417982f20a820a8c3cd02873254073401f8f5e007a090c63905e101be872843a803f007c48a4069988a11ca00fc3611379002e034800b004a00541a2806f1cda08244258bbd0fe5) (ReplayFast.packedGroup 6 0x450473f40b98166117406c80b90306450471f40b9967a0aac66780b3179a016c22e80d91caa12ac38f8727017206fc06c8075167a20c42f68cdd054a00142b68cda81732cf41558ccf179a016c03a8dff033219fc15285f119b900fe667807f0102020c8018c9b198a11c41c087e0807b02d45e68c2f198e00f437e80b5179a331c617803d0cca1a3c11b822b0e06016c22e803f00ea038c04080150046020c6628cd5017209a41eb81030d0e0fe4669853f01ef109c66c403d88ba19bc38787230cfa00f47bd826504d2329c66e8cc503c21774159825d19aa16c407b40e3998e2f3402d845d007e0fc403a8b3d0e061994347822b046e02e4629805301c6040c66981511ba234fc31c80ff0a36145468c832307ce3cba0a8c42702a9040e62983d508fa10343c786ab07f618cc26f84f90b1e04ac69f8ee1031e31ec3a68c9b03361df42d640e398a6016c07980fb01fa31ec0aa8c9b03361df42138cd307aa11f420686ab07f618cc2ca8bd70b5902e6087815d029e336463d810303521aac27c8fcf029635447cd40b5985e10e42148cd90a72334a059c48108fe33745158cda8113003c295404b80ea096c059826519ba022415286a0801f012c007408b88ba41cc71f404b8096022c30c861501722cf40748bcd016a33443ca80bd885e055205ac0e3193602e405d80bd108e30bc0778cd708ba01d40748bcd00b602d449c8cc70096022c30c8615167a1e5463d815503361df410e8cdc81c702e405d80bd108e30bc0778cd708ba02d449c8cc701d22f34071867d0cd61bdc2a8815081c7022c30c86150c3602ec59e826504d2038a0a8cd6f19a9012e074804b19a203bc66b8bcd01fe334c0a8851119b214e40f44151809633440778cd7179a03fc669808b0c2a186c05e80b9017614a44238c2f08ba05b207fc50f0a3a0552025c0ef19ae012c23e815081c70e34662404b81c6012c66c851118f610c404580b901762f340a78c5301fe0154277812b025e070417382e50771012e071808b0a5e012c5e6815502ba0cc46e88c52809714bc04586150c3602d402581d10a520f744ea88e51ac1074604586150c360cc4082851d06e9038e04580bd017602d466780e3185e03a449c8bcd198e0a5c0e88cd903ae06740d08c9b18f605747458c5305da3a020ebcbcd006601d404580d30cf208ac0f1805702ba082c1848c5283a3333c05a80bd017624e4663829701c630bc0748bcd0066016c03a84f90116034c287851119a631ec0d0867f0cf2053c384822b18a6430c0f180ff15223352045c1e901d22f340458cd9001e03bc66b80b903a233440aa815d0a72314c669851d0f5107460e880b5017a003c05d893901d22f340458cd901de335c05c8b3d02aa057462987a901f6147c28c8de90bc203820e8c00f01de335c22a845908ba335466883df21ca03a45e6808b19b202d459e815502ba314c02a81d101f61b7a0e8c0b9016a015407d85988117109c669800f011602340b6c0bd01de335c06984850e461c0c78f84f90d5503866638ca701ca377401e408b81c630bc07780e119ad003e0778cd719b6003c2be8cd90116040e2138cd2811702e405d80bd01de335c66d8847185e15f466c808b01c31174046c42f19a1022e0458cd5017202ec05e80ef19ae211c617807501d22f3402d80ed198e11fc046826504da09a46538cc50bba3a7c66e85b105321df47bd855f0bbe1c92046c0b9017602f40778cd7108e30bc0748bcd08fe034c8a0867c811703bc66b80ed198e02e405d80bd108e30bc0748bcd08fe0f6422c808b125219ac37b843e811703bc66b845901a602ec132826d04d2329c6628e9f0b620d6a007c0ef19ae336c23f80e119a6038c61780e901da2f346638033001e335422c82190d0e0afc796400f81d22f3401980ed198e022c0778cd708fe034c00784a91e5a1c84115866d0cfa0994134808c801f03b466380e900ea01840778cd708fe034c05e80b9016a2cf422a845d02da269c6688cc507be0a4c22985b1001e1acc6c786b70cca19dc74480e5033e31ec02b8c9b02061662007c26905260f7c03082471de2074c0078ca7152213740e88409033e068c64d810318f50746381840b09f214147428d3f18f505b622a845d10d60f7c668408b99ba085c03a806101de335c23f80d301722cf415e829911621c8c390871f0cca19b4385800510a603a407281a3199e326c5e6821918f600cc66a8103011611740a2909f19a20cdc26a8d19152103965e6822b03ae329a070c0ef19ae336c23f8245047233541f281d1185e03840728bcd198e0a64149825f19ba3314391886b0cca024c23385dd19a208ac0b641d199b603bc66b847f03a219cc393825e83a3336c12281d1047233540778cd708fe085c1f282990526097c66e8cc50e4621ac33284550d1e0afc33e423981de335c23f82630e421c340778cd71ade08e2131c0ef19ae034c25484570471091612281e884bf03bc66b80d3095d09160778cd719b611fc0698075048a31ec02e81a30e1619fc38f86f509521174668856309fa106c66c424581de335c66d847f01a602f405d80b501d207fc5e6805b0066086466a83e504be214c64d8263048a3cb2131cbcd016a08ac0818b3d1d16427c31c85150a3633642f0815d18a5097e0778cd701a61c7c254824588ba08e620e8cd08433)) (q (ReplayFast.packedGroup 6 0x13e3148818809b18e403d4045809a013c7624017802e174c7988207008901663d3891712e607dc4df4045808a023c05e85d31e6201642a882fc817b005c2e98045017a03d407280e3097a032c0be80e104b2155a07ac5d31841038e0728c45008a023c2e98f31002e19041db80e3075e32c41b9809f01cf170459340e58ba611cc0228017017a05da071c6410c1e0e3a047c5d3089a304423c82110b92083c0be85e703aa311404740e182fa412c54240bd82f60bf2049c49b13e101ee1bd833a808b174c022844d002e024c320860f1f6e09544498a41088a0e4449b80bd038e174c03d40bd8c1e29041c889371bee2edc32a40938aa219043108058808b174c32085d30f2e18348418a85008a12ec25e81ca80d32aec560914315a901163069083002e174c0bb40178ba602f400b8cfd0d4619043e18021008a0a3c14480930496004c62285f8808b005c2e986410d461f0c67e80bd008a092c13d8068808b008430787c30ba60a2c1c78093106e17e425d84b11406195200bc0bd0ba6154422280170c82183c0108a4107220e5449b8093097a011200bc0bd089211142a880830ba600a400b82f514d229041ca893710f6024c14786a31f3502f640d80bd0ba6343c2a940bd83b61a8c02c40458ba60a2c1479079049e2a42006c00b06a200341aa84c7001a0d5400580bd144200341aa800b008a24f44f880b500063cd439f874b017a188407089cd13fe396c4fc40e1868a002c0b082e71a361bec79185131baa014c73b8baf1f0208bc4fc40458fde02d2006c0b51e6202d43f789150016238405e80b50c4222f472d891d0b22038407188e9008a176c00640e38ba6188472d800b068a0b9c68d8513187a0ea437885650c75038605e83510c9a071448840bd817a0d5449040bd801604cc4fe402b9a361bec69580fd005502e61508c8e816b002c1b58bbb00160dac468834b11c102ce2a584db024e2f740168201024502be0058358814f085400740a18b26176c022408d8a3243ca044c8c903f224aa025c8bd123a23a42e0909911a1011612182e1063100fe3138368807b29fc08988a8807712846fe402b825a04ac0298d1a804714dc1bc400f801e335c59e8e3a801f00ec0158cd308fa008c0078b3d007a15ec04481c9008a00fc5e680a70096003c01d803d0112072401f80a7015e0f1459e8023008a09943208d210506331c11582c301c902260118d79035231ec01d8023179a05540a78c53050e3634351854b025900fe01e857b007600ac669847d00462cf40df8045179a037401f804b9b1a028c1a38c5308aa005c028814f0952334463d872307aa079a01fcb3d004600ec0228bcd01ba0f140158cd308fa01846908641194e09fc141803e808b0114260865e807b008c6bc800f0076072c0d48c7b035607340118bcd029e314c0848d8c807700ac669847d00c2008c0078b3d030606540c88c53193603d401d8bcd029e057463d8cd9035200f40e78089009633441ea808d081613e40a5832f09ea1532046c7010d1205ba044c1a9033e336c6f38511020e0f0a025c3c5179a037459e864100a2003c142846d194e3c94775827f007f331c1158d69198900f6011819518a600ec5e6815d19b203740c88c9b0056334c23e8061001e2cf42c28cdb0c82067c01e8cd100a20a142368eeb01420394663827f0cca1d94662403d80460654629803b179a15ec01a802b19a600f401f83c119a900fe0118b3d0c8200ec5e680dd032a314c0c88c9b01ea060c0158cd308fa018423485bd03ba33141158d810556333a01ec0dd08fa0ab201dcd79004500ae0118d7900462cf40158d6d18a500ae5e6815d01ed008e01e8cd1004600ac05e8bcc805700f42198cd08047008c01d802b179900ee0d48147002e0222015c0231a7e314c01e8cd102ba10bc66c4023835200f4668808d0d4e314c011851519b2057420f8bcc804730bc0d4808d0d4e314c01d8e8b1936061401f8145004602cc27c80d919a6018405a81a90d4e314c01d8e8b193606140a280f30056005c01480b9199e06746c08cc5054e272c02540b98352051401183cd17b22332046cc2f007a334401f808d0172060c629803b09f2036403a8b3d08662f3402d815d19b21454286851119a6336c17d8e9319aa020c1ef80e10556333c07381a5053a015c38582331df503860c18c2f18a600ec31c8b3d054e07b40cb80e1079a0e2c6ba40e1999e3e9c0d2804a8173314c09083170352003c59e81c9078a0f342f48ccf0a063f7c1778c9b030a377c66282a71e823b44850408d824213e40d4803f007a3344617800f167a015421980b9011a020c66a80e10306072409483cd05ca140a070cbcd01b23bfc3378703083a430c66940b9979a00cc02a84f907c20f8c1ef83dd0cae33546698c9d1a49023602a82ab01cd00fe01e8cd1185e10cc5e68033007e060c0468cd902aa05746298d3f1ba202e427c8b3d07d60f7466a8e9319a502e601f803d19a210cc5e6808d19b2057462981551a7e374431c84f900aa03ec0c18c2f006610746698e9319aa020c47284d50106015459e85230bc21f2c070845521c902d67498cd4811b00f4046403f801e00f46688433179a10bc20e8cd902aa05740d48c53039634fc3c68dd0807b30bc22e83f1094a2cf405a803d01720aac01f40b98166117406c80b904ca) (ReplayFast.packedGroup 6 0x16020cdc36f05a6175415782650976083c0e2812d0e22071c0df83cb0336190455d8b0315fa2be402d80dd052e0b1c36181a7000a0a240098b06834f3e6c1ce40a582c602b42a4864b015a058c0fa8639047a07140d7801d034e056405284cd0ffd08f6005836f00da01641038b331c8907d627c800b03ea0dbc0368059040e174c0e286411cee045475041f58a5e002c0e281af003a07d42e6806d1cee02920fac52f189206be61190510ae6071c107883707a1069e005806c82c71944325816312de013c6a741638ca2002c32581630c7a189c54f4163855e0942056c64b015a058c0c3823d0945058e00586070c7902b600580ad0c96058c31e86230c52259c0d781a7136a0b941b790e71b6233ba0d7c1fd03e9058e0c38baf094502b632580ad15190346329800b0c96034432a81630c3e0fa40d7824b815a28ca0d7c9530c3e28fc0058639099a1e7c34286f3021e38dc1f88f6513363c8c092801c82c7002c068816308de18f20b1c65301a2192c099c6271489046e08b8c9681a305cc32580d1030e1cd40b98187001609441578e4d02c6046c03140d18ca2002c325863d0c46189c54f82ed20763ba41d68f2b0686427c099836f05da32cc81d8ee90016034400b806c81a306bc2ea82d30496071c06880c71d0502b631480ac80eb01d4272413780ea04da12cc0751a95001603a800484af01d433c425580ea39e2129c0751e31093e03a8674848f01d433f424580ea1c2a11cc0751b49004603a8010846b01d46b3421984322dc2055c4a1015508ce530895504862822117cc0907b504861fa81fb024208ae1b6800c845341b42094227822a2c0210ec21d04d609b45a7421d964609a45924219822a2bea082c325020a373a10bc32d21b9063e84a88e082fb05f41a682d682fb002c0be88da82ff124c1134165960a2aec0ab8af0819f15d42a28261019e3ed2091c5750a8a098405d8fee81cb3cd400140c9a0ca3282052c2e506de18e44d18c0c808b01140524079933e21bc043893280ef264441d407580ea194c0bf80c900ea01dc03c81650016192c3e987b1024607ec0728d4d108603843f5416580ea0594064417f8246032403a864b00ea07ac86481f301ca20844214123824601d20b2c1eb0247192c419411b9dd2264474f40e59e663b4c74e40c980ea192c3fb407580ea1fc43278848818706e40614075905a01d4064883f1d3a1d5c0918e77101501d641687ab019220fc74e87590d8201d42ea87ba80eb01d403c869c8193173406487bb0c8201d403c86210c7e187c3e6880b105a048c35f8fae819303943c8807500f208f42e8880b02461ba408d87e504a6190431084d715c61f340bf80c902322bda08dcfb90235048e072879100ee01d434c8ea902373cc43e640e5838a2124326882281c743241b78ee9075a059431c8122809f085c62f80e51876013c08d80e30ca9046e631826503fa3d24328865505ba0b7c0c782570dd5013e32a864b03d6085c132804f04ae317a027c21914ea046c0f5800b0ca221843758a8903fa013a08dc1eb0016086410b826521920dbc0ac82091f020094774864b14ea19447f9811b0dd62a8c2a68bfc8433099415a8a37043243240ac8209004a079210cc21718be192c15a8265146e095c0058c6303fa194437582df1e922a7a10bc6510c96060c035800b122620a432a8217154632a43a28773043207940c390b515110866328864b1226060c10b8aa30b2209947f8820704ee007408c87bd1ff1085e328864b122607e432a8829030601ac00580e10dd62a7c3138f350e921d1436b87731b8618f47f881e50a8507d6005863d03ea17ec5e3421187662fc2107c5d31b89082e6f1828e83df11ec25741e7838a0dea094c1e7025107a63cf90cb0ca9079e0a08639085e107426c41e39b861baa0eec057009210ea0edcafb0c8107362a78c03201a13ca0d5cd031f32125a090c1cd0c0a0482044c1ab011226c20d5c1fb0355075e6bc8da3051d07467cd837c814f27cc053891682ef00b40bb8992839b0fd482b859a835707dc4b141a7a19226d20c3cd1d0b7214bc76b81a710fe059c1f881ab19461d1c34c864b0a86192c2978ecd021e194c29d8a33030e071444d41ab8c9614ec54a41a78a5e3b7468e419d899e1f5a0cdcd79086611da053c355014d066610a8160832b015c71b418f93da07ac4e8417d80160d5c4f441779a0e13da0b8c58f069e07ec5e3416182c2003a078c0f10226045c427416f8a96136a0b6c17308bd05565ea8320811b06dc04640c1818205c2091c2e50676077c0914151806e2674114414fa07e27b20a5cf351dc61fea099c173075a042422f411b8b9a43241b78d5102b20ccc0dd81ef02361b7c11a412385ce0bc2090c1fb0b4a2f0417f410b8db21cfa083ccc31131036606c808a82070a84035878881ff0abc07f8f231e621734480854b0f8e1bc46a78643207a317c62c808703f2043c0c68f0d0d2903fe2a58d4f0a962ebc32188610caa0abc3e3854701fe317c0b181bb04f212542238a1281ff2ebc2a582af0a8e060c07f8415002e10046b2819304f103fe430811103060abc3e384cf0fa240f4043800104e2042c3db4093812624f207ec111113903de36a80f582ce069a072c00b03d60d42071cbfb03d503860b981ea817b0adc657408f8016247417c834913f1)))) (q (q (q (ReplayFast.packedGroup 6 0x187c2a681e3004218fc2fc8621175234fc7e7831700523e6c71081bb01a203c40e2837b0132036400740d180422bcc57c815115e90226010800900c6187c5638ad315ae2af456a808108fe109c567806103c6153484f8ac90af62afc40b84af033e2b2c38f8297048901760108b61158e0e9c5af4009826a1824306852d00c6008431f85f90bb2188404481f3214a081c7cd8e2304ca01740be800901a2040454586211366187c53681f300423e2c44c811906be2aec57c8af507ee196a080c0210c7e17e430681750aa6075400f8f6081a32a2c3068a9312d610f42a940098c4205f483585d90012192c30f862114de26d408d87c48013192c5298009014a008431f860d0ee642e475c8a9480bb008431f85f90c42022411f8ebf040e099471180630c3e01745cb8ad716ca2e3c5a5829508fa08c424386cb01a2169c19c85671209034630f8621212a18a431e876f0e82192c483848f122d017602e81a30a0a00845c58b5d159e2d0c040847f052a08c411a408980c6008431f85f90c42022406881bb1e562c74144812f166a141459640d18c3e0ce406889050006163c2b388fb0006008431f85f90c4204045cc8b35085e1704713801f05110406319861f120a132431088d1004218fc2fc85d90a0a383416f801711d1034630f888d0042188484a861f0c0e18f43b7872b0c7e17e42ec83390a66034400e84e10ea20404096879301e221540b491448203008431090950c0e18f43b7872b0c7e17e40278d631a5a0a241f8801f1c4d03463109095004203440278d63029a230a068c6210b160714213837b2291022604480a98d52242a044c02100ba018c31f85f903763cac58e8289011610bc0448ac116622cd45928b23165a2cac4db81a308fe1d9438186aa81131884044408b80420e4a031c6090c3e1834297858b00c604d4293810c8103008404540638042018c040808b936e037c56340638a5e162c010863f0bf2188458b8b9700c62c0c08a84f909f62e2c24f8417228608fc598406381f6187c31090290042187c31f862103c63bf48298b6f166241e4147837b00c61702040c52f0c3e18840408ad703922af423f857d01522aec07d9029025a414c566818301162ae2054c11509c613ec566841d159d020608080a90e461994352852f0b160084304861f0c4218340f1810d09f2149c291811501022d5c10c912d01f63bf401c8131164d0206010863f0bf218841bb8217062e02040688af904922bd2040c1bb01020b12080c0210a5e162c31f85f90c3e18845b28b1b03c604345b984f906ee045410b831702822c1c5a5837d02a22cd2040c621010200d40198037085e2bcc0808ade8393187c2c58ff8837706ec0e48ac104622c820e4c237042506ee0108ac7164a08b459d41638c4204ba06ec0210c7e18840ef80dc828f008410e8ae515be099c5714131846e42fa081c11515f103b60768b6681e72b345678ac105a22b0a076c02116b62d7459282d11675035601080db01aa2b92021c081159a010c56040dd97d6081a068c61f0c420742058c0570042187c31f8621040e08fc747840708d6082a040c039006e2caa03ec62104ca04ba010c02100fa005404080251e7a429c1e780150102009403e8f3d0c1e32cc853878100161884852863f01ce17dc27080628047187c31080230a6224b40fd88051515008606886090c1e078c01080dd03760f3c1e6810306760cf415480b1028d03760768c050391036601b8427086a10bc2c2816316da2dbc5b58b730a0a03741ea8b0f04aa03cc7e74021826207fc0c180ed03c603443108c0506f644f40e785f116ea036457386710132076c5b88427086a2db45b780dd0546003c154802083b7078c0ed40d98c420dec0f180d903b62dc206cc57b084e10d4217858506ca2dbc06c8b6a83b718fc0ab815d161e34fc0ed413183c6034430f83cf026107fe0f180d10c3e10cc21c8429086e35e40ff83cf06c22dc20ffc1e30c420dec140829f15d22dc20fac1e30c420ddc0814131838a0d8409841bb819a032c304860f079e0f340ff81bb067a040a0f1c621016906be384824681cf188410380e68207187c31f8621025a040a0d3c6c5056a0e6a010c0211a85066e30f839f009e256a0b1c435085e109c5b68b6f129e2daa0a1c5c115e5040e08181da81a303440a180210c42081c04c837b0b8203b430586090c1e18fc16c8e6f21460cec04f41438c4202d40108207059e050c2e081628287008431080b5040e0b3c0a181639e362c9a0a1c0210c4202b2097c0ad0b81047e5618acf0b522b62068c12f1e4e0aa41128f2b0a92002c010860b0c7e050c052876f0d9e17c42e3811f0c4215d4068411f8c42047a0a1c00b004218842e08099079e2c9a097c2a9004208946c9801900523c6c00584f90c3e1884097821882673d1450b40fd81fa3fc2092d09500d9047e328880103c63fc2084c92103f22aba063c64d0ca2248200fc2b3018e007a068c017067d02b63258058814b192c3298651014a28e4052800b015a194c325824a815b0294329864b0ff202b42378a3f0c72002c30f84cd055e1e7c3798953021e0fc47b2899b023e049472683ff0bc20072056c6530016192c05281330c79029606886530c9602b40b180a5177a050c08481bf07dd050e0cd84bf0016018c51a82d30baa2ef40e2814302d2) (ReplayFast.packedGroup 6 0x64010861f0c7e18840588beb037602246f681471b3e22dc45a88bd0a7a2d8a025c0390c16001431f85cb00ea00ec01080570512012c0b18b24809700140d9860f071e0224025805a811300d4019803715be064c579404b852a008431f8289003206ec4db81670c4201c433386c905920f1465886530095016e00c81bb167e2ce414b8b21006e099c6cf40578c1e0e3c010861f0c42183402b823f040e3e6c20889690136448a01cc05b0c1e00243058019000a18fc2e5807500760e3c0d98021007202244db843b013a02645a18b41168e2cfc5a2847d052e115c12781a107a62c2a04cc62104620a5432d89c704ca199c10386c905920f140b18098813b002421d860b0032001431f85cb00ea00ec0108b6116ba2d6c5ac8b4f16be2cec23e829b08ae093c0d083d3161902262f78074807300d401c803315fe064c5754075800a06cc03f8019004218fc2fc84c302fe0aec010863f0bf212fc002843500320024304860d215213e42948075011602245a78b5516720246245828c8113008431f85f9085a00640448b8116be2e4c5a2823121f5022e0048b8d044e37840f18b6c8113008431f85f9085a00641ec90c30e021c2438686690ece2d9c5c48b4d0072271a03ac01900122b3c5688ac515b2047c2d98e04805301fc04180bf1c49006603a80190012182430680810112088c0148374811310d400c4081897e0014249908080eb006425f80050c1618fc03a84351e56171c04490a901960202044c0210c7e3cac06e8289003210d400584bf001218243068529065a2dc40cd80e68103006425c84bf0986001424980090c1218346c98caf005a06dc80b85290af101d62f780198012008430f863f0bf2388c71080b71e560a2400c802d03a6002c0b18ac116622c945968cb916462c9c02d847d05260cb41938b09165206843b2824f0e061154203804316561aac1ea81368013008431f86210012108c2fc80751c463cac0408ac080eb01d400481e3227a0f2c5644075800a06b4010863f084617e4304860f00ea0d0c28e83410e6d01d600480210c4227948a3400988460022030c2b90185008e1b98b688013008431f85f9136e109c20e8009170a2d8c5ca803900462ccc0458131074e199c5c886c90436007c5a9402380422d8c31f8621040e0b2c132865b16910026004806109f2045401084270c7e17e401180050c3e188403a82071f3605947c5808900a61042044c083013602447b7857703a901d600480210c7e17e43108075003e0206144812e80eb008c0ab8b088013018427c841d084e008c0408115004226dc30f862100ea1c8c332800900e2055c0b281bb016a07445874081804218fc2fc8005093a182c79582b70b96027476a8cae80eb00844db862100ea081c1328009011202040108b611f062d7a044c0210111002601c800880bb008402e808996b6196c5a0405d804226dc02e80818cb62d147c18b4680eb010c044808100e9022601089b717062e0423d8583095d0186010841d084e26dc31f85f90046187c3108ebf163a43a411f8043037601c4334872700c214c401089b7008606ec03886690e4e01842bd8075010207bc5c14081804226dc0dd80710cd21c9c7c18157162d01d60ab8b1480c32e145ca8f831721008e00280210c7e06dc28e84230bf20d0475f400982ae2c4a002c005086a001425f86090c3e18340408523021a00142f78b9901022e34244800916fa06940108b63052e018406d805b000a2e6c03a80890b5200e45a482571e56037404540098c1a18240408523000a12fc004806100b6008401185ef01a22e645b18b8d1736123406d829901b22c6428281a3035e392a06cc60d06523bbc2aa40d18c3e0432011c60d0c12020429180050012018404484bf0042187c216853100462d6c1188b2b043e2d02044c42d170902062118004801300140048081035203bc25f81ce810312d425f802101de0f440da86090c3e188430681cb18fe08445d484350846148a004c6090c1a002404085268013001400480050c3e078c2568b7080c30014304860d00c2022456a852700110226002861f095a0184040c00508423dd2030c00500c2018e21a8ad480c30084563861f0c7e188400484f9022a2aec07d90531dfa2ae41478ac104da12fc61640098c3e12fc0864005811200140f18ac8800b02240028009157a018c56a8515159e01845698ad708fe020427c862101a22b34355870306ee0ca419680d9159503460318089085e2b52044c00500c6008431f85f9136e022406881e3004218840808427083a2d8c5cc8b71170a11fc1bb821700720ca45a4811916f904060f184f9004218243068523085e04045b68b6b16ae0f5401c8335046e08c45938e23001d0406010862106ee0ca4196810116fe2d6c5c38b77168211f414b81a504620962080c021007204045c78b5d16f22d0c23f8119834a0a5c1188256820300e402d802108fa1aac1ea8703066a03c406c8b6504622d2a078c021167e08c45ac40d9804206941298239052e2cea068c1e3004226dc27c8621172a2e5c5b7851517161224217837717060ca41968e4b16f62d1c381825281131824306852c800b0024031860d000a2c6484f8554800b078c0108089136e016c004861f0c4215342bd80d1161e2c3458b8b1b06f611fc1e584af16221c7c14b800481a3)) (q (ReplayFast.packedGroup 6 0x1b6c01186e30e560e143c9816714ee03fc26784f3186e28ec0bb8f528077015c7d18a3d002e20bc865836f2192353c4d18c35036200ec2ac855509320d4a030c7351a9d013618b822b0332000a00bcd4f1f4628f400b8060805b133c0164017899e20bc0108017005b0b9c69480670a963aec520802d205e2ffc0e380c0802f00c42678057002e25c44508a59010e00344de87b70b7601342ce830301ee1562030c057114229dc0188971002e296404380571142044c39a8a8b1a921e4a02eccbb0ad61594745813e80b7044c3c98535209d01360268057955e1f5481b83c500a7071451e405184562452026c1111141012e1008ada809307f418140439b2228c2002c00503290106002820c807700141974039800a0b3201bc0050f9500d600283ec8067001471b4031800a0fa2017c00503d900a6002861c804f272416f8a1e804700143204021800a396a00fc0051c89006600284c080271b4c3a28ee7000500261fa8ccd0b35001600480210c7e17e421b80048013001431f8621001201241038e8f03c2167a004c0050872004c00f811509f20064004861f0c420a84086862103cd007e00c8005004218fc3108b330b8235e41474013800a355c31f802100260a3c00c862102850066002800901d20014010863f0c42075c6bc843306f61d6c09240139af20012004c1e300120014304861f0c421834214843916e2043427c8529043203ec87540098bde001421c8005110a162c07484a100262d4400c8b6d001202f4007401988520012004c00501d200845ab8b6f01be15ec23e84af0e4a1b246d18bb1164d0016010861f0c7e18840028009006613e400f81b9003212fc2a485710bf210ec15c802703862ffc0968cb106f6086200cc01f0066002401086090c7e188430680230bf210d4294801906520dda00cc021003200a40f18b568033001400f81b9004218fc2fc8493098624dc216801900122b3c5618ac515922b3456c822b21f500a6304803300121834010863f0bf210d4294801f09f2006404580290122078c007402983c62dd2011c005003e06e401880190042183c30684a100c20ae401d8e2508a2438443584d71a5e38e418b800b078a008c5648b57001e1dac5a840238796007e00f80330032183c3108029009a32c401140298042007c5ac8019167e0a5456580db01e2187c31083c507a20b243638665138e39f401a8b2903a22bf200fc01f0e6a00ca00fc03300620024305860900320014010860f0c7e188401b800b068601ec0db8511028200a43ce84b909c2100c1fe85f9005e128471280c5003e10440f84029804200cc0028511036e00c4004860b0c3e00a45ea86b11c4a114401c804112d210ec261883b049a0552020c0210c7e0a3c144824d108d00e600c861f0c42081c03685c10376235c59940298066001428881b709f200c400c80210c3e18fc31080390bf2124c261842d0052389470f81cb202e0a4415d823f200e033c0dd804304ca016c6cf8068807300c40048005094217bc0378e24806f183c0188391004218844f281a68067020430680310ab2020c010863f0bf200c4002801f09ae00cc0dc803b015605a41df40338062008431f85f90012006400f843d0bb20014310860d006e00cc870858508760fc40628403051610440dd81471172324445d4037800a008431f85f909424202019c0210c7e17e4004801901060014250861f0c4215bc01980bb0b0a20f40e3843b03ea088480e4033800a15bc010863f0bf2002404184a1006218340ea85af1e3e10ea018c0050aa200640048021008200cc01881bb008600dc4db843b00e219a4393805d04ca00e4031804b09f205ac0b18b2c809700142c2861f0a9900e601c80370c7e00842fc800509420acc0d98846806f00e40198031008600640dd8041000a06cc03f80090042182c31f84c3097e12e40bf85ef0522171485484f9006e012c1328d9f01d9012e0918e90806f00640dd800900420354031816b16ba2cb40288aec806300e40198041000a06cc00c80210c420814103841104ca00c40298037097e10d485484f900b6196c5a4811515e900de3108f9b040e006400480050042182c307863f0c1a17e421d84a10026161401b80731e3e448c0e081e3077e01341bd81a716d100de00280210c7e012a019c039085a187c31f862100ae00e400280210c7e10b42fc84a11bee00840208019037600240198b5d16862cb414a803700fa367a019c021085a16c400281b3007218fc2fc82b3094201044db8847003206ec031803307b201d2019c033006e2b7a03ac48300e2198c37b844280c700640dd802116be2d145978aef052a00dc028c26d1b3d010601c8005036601fc004860b0c7e2b3c568848307b201042d885c503aa034c2618ad306b6115422c845715722b3402885e280830014010863f008210b4025c04b0bf1015e11f820508e625a2020c00900322b440028acd008206ec0798ad9009712846fb404180122b3c0108ac70c4208141038ab90822099406b8e8d08b6014c33784d315761bf4569804100c500e6002860b0042183c31f86210c1a172c03a803b071e00e402582071f360a2c0c891228097008431f8ac10512058a01cc60f0c16001431f85cb00ea00ec1c7803900ae012a02dc02102062d8a02bc07f000a130c0bf82910972387421584bf0366) (ReplayFast.packedGroup 6 0x43c04680bf07960c546ea8006817f023409a810f038a05e486581b5028a0bac1e5830e811b001409a8137021e07140bc90cb0132012c04683cf017e04e408c813b020a36cc18980031f2e08542b4815d179d04ee86983671baa0c4a09cc0bf021e04d40e28179000a432c7c78e8b2266149205fc10f026a04dc0e28179038e00148658099009602f45d4813d017e046476284cb1b46000c10a8c7d02ba2ed205fc36306ce10942c5408da196026403bc04d0095001609b8135038a05e408790cb0132012c1158005073201dc046856b01790236034807102761b6c371910b006200840674077800a04d408781c502f20f2c37d4005826a07140bc8f31027204d40e28179021e04dc05f858500ee00147628fcd03c209f461e820903ba15ac7354005826a07140bc8585037e0f4408790cb026e2b7408c800506ce35e46ea8313226a30fc0a98c17030a31a2002c135026e043c0e28179219602fc03b8585175204140468db30a3a147c189843b0062001209cc135038a05e409b810f2196026402583cf009904de0e28135026e05e2075cb9d01d504de0878031038a044c6db90cb00a2018404e8821002e004c0a58002826b043c0ce411180ce04440304133806204ba014c639005104c625f8031003e3eb403c812b814602e2094c00b031d049602a81288247036c2a640778b0e01da08fc22b0b55046e0f990c9025d04660388099074a01a208ac1fd20c20122084cdc1015d041e2d187330c06410a081c0031dce32c443141018b1e000a07fc1f9045d03f639a8654803b193400e40fb8042004a07bc64d00e5004e0098da6803b0074539404d803a013200bc01d002d03ce00e88f0804f007401340f1803a0422077c01d01f903b600e823280f3007403c40e5803a0392074c01d18cd039e00e8cca8127007404940e1803a053a06ec01d020d036e00e80fe801b007400640b9803a02e2001c01d0005036600e83a281af007418e40d5803a3efa069c01d0761034600e9022819f007447740cd803a2f82065c01d125d031600e8882818700744c540c1803a1f6a05fc01d101902f600e8a6c817700744f440b7803a2842059c01d150d02c600e89b2815f007450240ad803a2932055c01d13b1029e00e8a50814b0074512409f803a295204ec01d10ad026e00e8986813300744f04095803a2482048c01d12bd023e00e896c811700744a84089803a25f2041c01d13d9020600e8a4a80ff0074532407d803a287a03dc01d152d01d600e8aa480e700744fe4071803a2a0a037c01d141101b600e894280d700744e64069803a2832033c01d1391019600e893c80c700744744061803a22b202cc01d12c9015e00e893280a7007444c4051803a21ca025c01d120900f600e880680771fb40889048802700c400e803b143a25e401e82f9002e07f402580131b85012e00e808f007b007401e88a9123a08ac01d8a1d12f20f1455b801703f2000c79a873f0e921b6436085ab13f243240ac90cb06de07646868db1025636346ea800f0f7a2984043806518621dac5d0403d838a190a01dcfc7003a012c01d8aa11082007c016801d14c2005c53f83f512f222a40438045123a07e4173803d005600044c9830b1a6230aa025c01d1f8e22a46e58207002e0be44bc81f7045600ec550801f14c2021c025854b1d76028c0e6815b184d012e00e8a7f0272048201dc01d0c9a2ada014c2ed005100d686490cb21ce30d200ec021009600d4029803b00a2192c00e845500ad007601d801d104a36c42908aad1a2e18e468680a71551015e7268a5a80a3012c01a80530f7a007461e8681007600d402587bd0ca2014c00e8db1040e01fc02890f10c962a6c0168c4280a300d4029804b0f7a007461e8db1007601445568eb11f02114c06681811dd2310a028c03500a6012c3de801d0c761482025c04b0e6a0142025c0530096061c052876f0e5602bc01d864b1886228c53c8a8d0a1244a42cb89be8097014c32580af030e00ec4f3863d0ede1cac4518a790f262a3201ac053015e00ec32588a300ae29e401a8187151a18a43ba40358c96014c02b805100b200ec53c88a3015e33ec28489bf00960b9401a40598c9600ec02b8a7900a6014445180af19f614244df86a300b9015e325803b00a620d402880570a961ef400e87551d99015e0b780b30f7a43e400e405380a200ec0e28c4280a3353c01dc0310c96014401d81eb014a1dbc367800b00a625ec070894500ae01646e1893480af00ec02981eb014a1dbc3a090c903e61402029c051007607ac052876f0e82014c86481f31dce00845594053807607ac00580a50ede057c3a0805906e1014601d81eb014a1dbc3a08f3303e64324056404f86de07147d685168077014432380570016014c027815f003e194c01d405780a615042e683511e62402c0af864680a71dbc05280210a8100ee8058821013e02943b7874100761e1c02989271b4d014e47689471952288a028c06b014a1dbc3a086530c96025201dc54b21a1005e6a78fa300a6353c450805714ee005c50b803b05ee01445458cbb016a059c285405180a200ec02b8a77002e04ca02bc2af12e2099401d82f7016a005c50b88a10222372436986bd0b761ef452c808704e600845ed403b937a24541158017142e2abc417805711420184545803b13e20e94326813b1532))) (q (q (ReplayFast.packedGroup 6 0x1c8c00882e3101100f600c84bf0062012c1158077013205b48648159187a3e046d8804f0042033c674801f015a101c37c8ce508ae339a003c03105ce006c2894001803200c41a2836f000e01c4048804b01323fe4002801703f200f405e813d007e01a400d89091e46011407480011ba6303a01fc0171a221b6c3a080e4807b005c04c8031012201c400e806900063cd4085811e800f00f401f800700ea00641b780f30a9a02cc7bb80830062023c1a28f2300a21bac04b80fa80a3027c047801b121201142df8ff4808701ec0548059016e07e40754007802e0064002836f0062000c0038065135e02ec4078f34800f00c40218003002e001c0548059029603ea003c01706de0d1401884c90042001c009805105c20eac6884043802e000c2c7807b0a6a159c00f807e807f00fc39a8074807f0064018836f0042004c39a801d011e1bac04180a1000500f601f810f0226010c326803c80a301ac036814b00c500f6030802100260064018801d00fa0dbc03980891e46005c01e807f1942014439f80850dc20e1c0cb40438062193403d8f2300fe00840098017007a08a201fc64d0a7e00c4791802100fe004c00b803d20ed00660298019007e1e1c0408fd9008602bc07e80d3099218bc00b80550e52040478e405581fa274c06940438f0e00c400e80430992022c01f8fd90032005c00d81fd018a40cc08384e8803300fc02987871fb2005c1fa8117014a006404580ff0205014e3c38031007e402401f812f01fa0d74069403f807e1e1c0108013002e1a8c06880fd0e3a034a01fcf23002e1e1c01f80a501fa034c001858f1452159a028c243019100fe327803f045e0224030807f010e0204160801701e2035c0809062807f08bc00d803f00fe0204044807100fa0b0400b80f1104209bc009403f81aa03f4069864f01a21e1c4108013002e28a407f8802805f036c27840298ab21be42aa401d803603f4003801c80130fd418090330daa1cc4004401d803e009c01f802905ee3fe400b812f003a00cc36986d50e8a1cc4004894a803b007438840298c7203f477484d5000e00bc014403f80a2009c07e8055000e005c009800301c600fc11d8ff918de317c0248f350e7e1d2439d86c1003e252c04383f508c209cc2d980530b590156410805080a7000c11d80e10afe03da028d009000e2182024c23b03f231ba013c0270ad63aea013c547004e3a6400187bd055e005c266823b18de252c62f8f35010e1d1c34c871b00923a9c21e855919262092024c547099a0fc42784027816a000c01382af002e04bc07e80470092008e011864d047605c404140498de6001401083f11bae004a023c0172122026c02b806702962ebc009403386060c0411582dd135d009e31c82af099a009c0f481270066432407e403d81e20222014cee902e61012013c02901fa071401382af021e31bc00b800b10c2008408a80128053009c0928fa0804f002c266879f09ea005c1f8803d004e011c014858d10c207f42d187490dae0124077864d0221011e0238861002e002c0fe864d065601f2013c03d099a13d41f880170f3e002c00d804710c2193401081fd004e31dc0094047802e002c7f88ba30dd500f63cf82af18dd00ee066864d01e5008e03981710129006e00d8031004215d200dc0230076008400b8031023a14bc0bd803d008e186c17385550ab21be400d90071f61011e0bd8cb307220e5415881bd107a27742b6858a807b133c7bf855909e215b47f0403b8062173c76c4007800e06fc01d4007800e003400280e302e640ec774801302f6090404e8db70e3207dc181801f0da613ac35e874f04e6005c5e18dd68077001c006800500760ddc103812f189e1a9c63881c500a204b409e841900a500ee25f803d1fee00ea01ec9a5005900ee00381c500a2014c56e813d001a001440a85352099001e07d800d000a001c071903b02ce007c00b811b1e6600ae0c187470e921a6436b818b060601e2003c01f0b62060c0068007005601e401e89a5005a03a402e805b01b900ae00385b103060014015809b01820b9c022802d000202641bf8fb702ce062c34a872d102a1cd405d402b800e16c40c1803b0262060c00282e7008a00045e4802b09aa15241c48552805700140c180450002269401682e706fe3edc5f7804700aa00ac1e487431792003400b808d027a304c6078b9f046e016c025403b830600142ae856b21de00ec4d282e7008a0004016899300560dfc37c87431f6e2fbc02a84bf002e0234283813d072e02b2046c0a9014e01643e080bc8077060c0068377016204f40518c14800f003400282f706ee001c3d086d50d3200ec2b590ef031a0bdc0c1800d01ba04f4103813318e100ee002800d000e0bdc01d82f70306327c046403b807a00ec2f98202800f005c05580930e2a001c6eb408d9efe04aa01ec065010e02aa003c3c7013100160e28135021e15ec09b803d009608ac0bc90cb00e2026400280070a9202f409e808d1752162405f83cf020a01a408c8d11191a322464086db0ac2037c37184af070a442c38f829310a504160878135026e07140bc90cb0132001c2a480bd027a02345d48f310b123b147e681e104fa1dc400f8021187a08244b480ad1f8a0e5a05fc6fb0232320a046c135026e043c0e281792196026402583cb0099001e09a81c502f2) (ReplayFast.packedGroup 5 0x163c2d087490dae011c0198005004500260108001001213441ff802f000100260188007025e005c00580310006163c00385a10e921b5c39f874b00021ef400984cf00520c440b3810f060600ac03380570e32110400d80c2800f00043de80072192432c1b780e321aa00c461e80211a69001e0188001004e18ec0078007187a00842678038800f003c0088001004e18ec4a48313061a049c00c81ab000e0024179804080130004013863b002a002400b40198002009c31d8011002a1ef4093800f129200641ff84ed006e34d200cc001099e00ba007c001004e18ec008801502922524001800d0f7a186c1748ceb1a52003c00c801d22220c1c60a8161184e032c10a8092803b0004174894919d60e8400cc0011a8a3b1a00ac0011a2a03e439c830512490046000803118d9003e00087bd0021002600084cf00261ef401380110246012462f8ecd09e2043c1f883ff1e1600a407a8746800f0004707802c8003003c7fc8001022e001a000c001001e2182003c001001e21840038345006231bc11d81f706061b4c3a28009002d00466378c5f010e252a007c00f038a0062007c001006204bc00f80a3017201e400780d8800f00040188207000200444308011000e00c400a81f718dd005600f80070456004400080150896313a00ac10f1ff2252c09080168023001c1158001003200140998c4f038a04b2007c0170456006400283030da61d14004d0190005001e11d801900620004003804b000a1524848801d00c60b7c00b812f00121a7c11d856b20a1001e00080190062012c054823b000a04bc0e285350992424404e84e70dde1ccc16e86d702520c0a000c001000e003c11d8015021a08ac00c90c9002a34e42a6803b1909003e003823b0002001c00c8025132a08ac008800e804b005408680150032432c0878031004a3fe404784ff0166132400b803509cd009680f80150032432c08780310c9a022404a807b1dca00d400b4015803200c400e803d004a00543c582091cd900f600c81e50079004600880e0807b00340b080e1018e004602680f6800f1cd40008007002e0064018803d0022071428982db003e00fc1fa80fb062e039c2c880430a6a411a01fc00d014e1a7c03f83bd007e01ba008c00d000200f400b8019000a00c40088065135e02ec40a80358e5e1d140724011803e006401890c9187a05647c090cb1a8a0084009800121ce003c02f81d3097e36c402780350732046c01e8017080e004402c80b7014e090c1fa8ce48023004c00b8019000a13241dd84c9002e004c2c884bf0af6000401884070df201fc1de80ed00de3394673862f19d20fdc1f9847b094e)) (q (ReplayFast.packedGroup 2 0x6c08440098012000448080048013000c8044007878e005c099832a800b00c400180d5000640ac00f800301a2000c000868d010e000c00b800101fe133c002843d0ab2059c0c486950d2e1cf435e85a31e1609cc2c680130482390a002c001000619541e387851d4d000e0048007000200c40978003002e) (ReplayFast.packedGroup 0 0x186550012001417b800d000e0002002c0050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27664 : (runProg 6 (evenMask 217) (s27664,get4 s27664 0) p27664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h100 h109 h110 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27664 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4554,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z895,(R Z5515 u114 114),Z895,Z895⟩,⟨(R u100 Z1749 100),Z6893,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4985 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z5785 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1987 7),Z7239,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3424⟩,⟨⟨(R u65 Z422 65),(R Z5150 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6142,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2200,Z7791,Z2200,Z2200⟩,Z3644⟩,⟨⟨Z646,Z5316,Z646,Z646⟩,⟨Z1461,Z6606,Z1461,Z1461⟩,(R u64 Z2462 64),(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4666 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5602 u114 114),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u100 Z1849 100),Z6918,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z296,(R (R Z5045 u114 114) u124 124),Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z5848 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z7366,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3498⟩,⟨⟨Z483,(R (R (R Z5192 u84 84) u124 124) u127 127),Z483,Z483⟩,⟨Z1365,Z6350,Z1365,Z1365⟩,Z2235,Z3690⟩,⟨⟨(R u7 Z722 7),(R Z5372 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1564,Z6721,Z1564,Z1564⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4156 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4716 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z5643 u115 115),Z1023,Z1023⟩,⟨Z1894,Z7017,Z1894,Z1894⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z325 71),(R Z5073 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,Z5974,Z1193,Z1193⟩,⟨(R u100 Z2074 100),Z7543,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3534⟩,⟨⟨Z535,Z5222,Z535,Z535⟩,⟨Z1392,Z6418,Z1392,Z1392⟩,(R u12 Z2258 12),Z3776⟩,⟨⟨(R u80 Z798 80),(R (R Z5410 u115 115) u124 124),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1604 u127 127),Z6794,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2758,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4932 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1074,(R Z5748 u124 124),Z1074,Z1074⟩,⟨(R (R Z1948 u46 46) u54 54),Z7141,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3339⟩,⟨⟨(R u71 Z361 71),(R (R Z5100 u84 84) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z6050,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2138,Z7633,Z2138,Z2138⟩,Z3589⟩,⟨⟨(R u12 Z566 12),(R Z5276 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u12 Z1408 12),Z6514,(R u12 Z1408 12),(R u12 Z1408 12)⟩,Z2418,Z3830⟩,⟨⟨(R u65 Z843 65),(R Z5471 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z6838,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2850 u56 56),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4582 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5540 u124 124),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1765,Z6897,Z1765,Z1765⟩,(R u121 Z2949 121)⟩,⟨⟨Z268,(R Z5011 u127 127),Z268,Z268⟩,⟨(R Z1124 u94 94),(R Z5801 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),Z7260,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3443⟩,⟨⟨(R u65 Z430 65),(R Z5158 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z6178,Z1322,Z1322⟩,Z2213,Z3651⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5326 u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1485,Z6626,Z1485,Z1485⟩,(R u80 Z2498 80),Z4082⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4672 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z5608,Z971,Z971⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6950,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z306 7),(R Z5052 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u36 36),Z7492,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3505⟩,⟨⟨(R Z487 u76 76),Z5198,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1373,Z6366,Z1373,Z1373⟩,Z2239,Z3707⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5377 u115 115),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1578,Z6731,Z1578,Z1578⟩,Z2632,(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4731 u124 124) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,(R Z5649 u127 127),Z1049,Z1049⟩,⟨(R u109 Z1902 109),Z7049,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z3231⟩,⟨⟨(R u71 Z329 71),(R Z5079 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u56 56),Z5990,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2086 57),Z7582,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3550⟩,⟨⟨(R Z543 u76 76),Z5237,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1396,Z6434,Z1396,Z1396⟩,(R u100 Z2273 100),Z3783⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5417 u124 124) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1637,Z6806,Z1637,Z1637⟩,(R Z2769 u125 125),Z4288⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4941,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z5755 u114 114),Z1079,Z1079⟩,⟨Z1960,Z7179,Z1960,Z1960⟩,Z3359⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5113 u84 84) u124 124),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1270 121),Z6066,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7647,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3595⟩,⟨⟨Z602,(R Z5292 u114 114),Z602,Z602⟩,⟨Z1412,Z6534,Z1412,Z1412⟩,(R Z2427 u45 45),Z3841⟩,⟨⟨(R u65 Z851 65),(R Z5479 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),Z6852,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2877 u115 115) u127 127),(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4588 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5557 u124 124),Z917,Z917⟩,⟨(R Z1790 u36 36),Z6904,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2955 121)⟩,⟨⟨Z287,(R Z5016 u115 115),Z287,Z287⟩,⟨Z1129,(R (R Z5810 u115 115) u127 127),Z1129,Z1129⟩,⟨(R u71 Z2010 71),Z7267,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3449⟩,⟨⟨(R u12 Z452 12),(R (R Z5176 u84 84) u124 124),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1338,Z6198,Z1338,Z1338⟩,Z2222,Z3666⟩,⟨⟨(R u80 Z680 80),Z5342,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6658,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u57 Z2512 57),(R Z4115 u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z4690 u114 114) u127 127),Z35,Z35⟩,⟨Z976,(R Z5623 u124 124),Z976,Z976⟩,⟨(R u100 Z1859 100),Z6972,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z316 7),(R Z5059 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R (R Z5864 u115 115) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2059 120),Z7503,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3519⟩,⟨⟨Z491,(R Z5203 u115 115),Z491,Z491⟩,⟨Z1379,Z6382,Z1379,Z1379⟩,Z2243,Z3713⟩,⟨⟨(R u71 Z745 71),(R Z5384 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1582,Z6744,Z1582,Z1582⟩,Z2719,(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4911 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,(R Z5723 u124 124),Z1056,Z1056⟩,⟨(R u109 Z1914 109),Z7091,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 Z333 71),(R (R Z5086 u84 84) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,Z6006,Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z7589,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3566⟩,⟨⟨(R u12 Z549 12),(R Z5245 u124 124),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u12 Z1400 12),Z6454,(R u12 Z1400 12),(R u12 Z1400 12)⟩,(R u109 Z2336 109),Z3803⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5436,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6812,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u126 Z2807 126),(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4951 u127 127),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5768 u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1972 u110 110),Z7205,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3378⟩,⟨⟨(R u71 Z370 71),(R Z5120 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),Z6102,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u110 110),Z7696,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3610⟩,⟨⟨(R Z625 u45 45),(R (R Z5301 u114 114) u124 124),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6554,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,Z2432,Z3861⟩,⟨⟨Z859,(R (R Z5497 u114 114) u124 124),Z859,Z859⟩,⟨Z1712,Z6884,Z1712,Z1712⟩,(R u120 (R u116 Z2911 116) 120),(R Z4463 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4619 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R Z5576 u114 114) u127 127),Z940,Z940⟩,⟨(R u100 Z1845 100),Z6909,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 Z2962 121)⟩,⟨⟨Z292,(R Z5027 u124 124),Z292,Z292⟩,⟨(R u7 Z1139 7),(R (R Z5841 u114 114) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z7320,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3456⟩,⟨⟨Z459,(R (R (R Z5185 u84 84) u115 115) u124 124),Z459,Z459⟩,⟨Z1349,Z6218,Z1349,Z1349⟩,Z2228,Z3675⟩,⟨⟨Z705,(R Z5350 u124 124),Z705,Z705⟩,⟨Z1553,Z6690,Z1553,Z1553⟩,(R u121 Z2550 121),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4704 u115 115) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,(R Z5637 u127 127),Z984,Z984⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6993,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z5067 u84 84) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5954,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z7517,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,Z3528⟩,⟨⟨(R u12 Z499 12),Z5209,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1388,Z6402,Z1388,Z1388⟩,(R u12 Z2249 12),Z3756⟩,⟨⟨(R u71 Z751 71),(R Z5401 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1600,Z6755,Z1600,Z1600⟩,(R (R Z2741 u54 54) u61 61),(R Z4246 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z4920 u84 84) u127 127),Z88,Z88⟩,⟨Z1067,(R (R Z5741 u114 114) u124 124),Z1067,Z1067⟩,⟨Z1928,Z7130,Z1928,Z1928⟩,Z3318⟩,⟨⟨(R u7 Z338 7),(R Z5091 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),Z6026,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2125 121),Z7593,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3572⟩,⟨⟨(R u12 Z556 12),Z5268,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u12 Z1404 12),Z6498,(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3809⟩,⟨⟨(R u1 Z823 1),(R Z5462 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z6819,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2825,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4978 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R Z5778 u114 114) u127 127),Z1105,Z1105⟩,⟨Z1977,Z7215,Z1977,Z1977⟩,Z3385⟩,⟨⟨(R u1 Z402 1),(R Z5141 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1296,Z6126,Z1296,Z1296⟩,⟨Z2189,Z7751,Z2189,Z2189⟩,Z3632⟩,⟨⟨(R u109 Z632 109),(R Z5308 u124 124),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6574,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,(R Z2452 u127 127),Z3866⟩,⟨⟨Z877,(R Z5504 u124 124),Z877,Z877⟩,⟨(R Z1734 u36 36),Z6889,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R u120 Z2928 120) u128 128),(R Z4468 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4564,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,(R Z5516 u115 115),Z907,Z907⟩,⟨(R u100 Z1751 100),Z6894,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4989 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R (R Z5788 u124 124) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z7248,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3425⟩,⟨⟨(R u65 Z424 65),(R (R Z5152 u84 84) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6150,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2206,Z3645⟩,⟨⟨Z652,Z5318,Z652,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),Z6610,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u64 Z2471 64),Z4058⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4667 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z967 u84 84) u115 115),Z5604,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6921,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z3018⟩,⟨⟨Z297,(R (R Z5046 u114 114) u127 127),Z297,Z297⟩,⟨(R u7 Z1148 7),(R Z5849 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,Z7489,Z2024,Z2024⟩,Z3500⟩,⟨⟨Z484,Z5193,Z484,Z484⟩,⟨Z1369,Z6354,Z1369,Z1369⟩,Z2236,Z3691⟩,⟨⟨(R u7 Z723 7),Z5373,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1565,Z6723,Z1565,Z1565⟩,(R (R Z2585 u54 54) u58 58),(R Z4164 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4719 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R (R Z5645 u115 115) u124 124),Z1032,Z1032⟩,⟨(R Z1897 u45 45),Z7040,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u64 Z3219 64)⟩,⟨⟨(R u71 Z326 71),(R Z5075 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1203,Z5978,Z1203,Z1203⟩,⟨(R u120 (R u100 Z2075 100) 120),Z7567,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,Z3545⟩,⟨⟨Z538,(R Z5233 u124 124),Z538,Z538⟩,⟨Z1393,Z6422,Z1393,Z1393⟩,(R u12 Z2261 12),Z3778⟩,⟨⟨(R u80 Z799 80),(R (R Z5411 u115 115) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1605 u127 127),Z6795,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2761,Z4261⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4935 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1075,(R Z5749 u127 127),Z1075,Z1075⟩,⟨(R (R Z1949 u46 46) u54 54),Z7149,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3351⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5101 u84 84) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1254 57),Z6054,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2151,Z7639,Z2151,Z2151⟩,Z3591⟩,⟨⟨(R (R u12 Z569 12) u16 16),(R Z5279 u114 114),(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨Z1409,Z6518,Z1409,Z1409⟩,(R Z2423 u45 45),Z3833⟩,⟨⟨(R u65 Z845 65),(R Z5472 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z6842,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2851,(R Z4404 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4583 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z5541 u127 127),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R Z1787 u36 36),Z6898,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2951 121)⟩,⟨⟨Z269,Z5012,Z269,Z269⟩,⟨(R Z1126 u94 94),(R (R Z5805 u114 114) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),Z7261,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3445⟩,⟨⟨(R u65 Z431 65),(R (R Z5163 u84 84) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,Z6182,Z1328,Z1328⟩,Z2217,Z3661⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5338 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1487,Z6634,Z1487,Z1487⟩,(R (R Z2501 u110 110) u128 128),Z4084⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4686 u114 114) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,(R Z5611 u114 114),Z972,Z972⟩,⟨(R u100 Z1855 100),Z6951,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z309 7),(R Z5053 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R Z5858 u114 114) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2053 u36 36) u56 56),Z7493,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,Z3506⟩,⟨⟨(R Z488 u76 76),Z5199,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1374,Z6370,Z1374,Z1374⟩,Z2240,Z3708⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5380 u124 124),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1579,Z6734,Z1579,Z1579⟩,(R Z2634 u52 52),(R (R Z4183 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4732 u124 124) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1051,(R (R Z5652 u124 124) u127 127),Z1051,Z1051⟩,⟨Z1903,Z7082,Z1903,Z1903⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u71 Z330 71),(R Z5081 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,Z5994,Z1210,Z1210⟩,⟨(R u57 Z2093 57),Z7584,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3551⟩,⟨⟨(R Z544 u76 76),Z5240,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u12 Z1397 12),Z6438,(R u12 Z1397 12),(R u12 Z1397 12)⟩,(R u100 Z2279 100),Z3784⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5425 u114 114),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u80 Z1638 80),Z6807,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R Z2770 u125 125),(R Z4306 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4946 u114 114),Z141,Z141⟩,⟨Z1082,(R Z5756 u115 115),Z1082,Z1082⟩,⟨Z1963,Z7202,Z1963,Z1963⟩,Z3372⟩,⟨⟨(R u71 Z366 71),(R (R Z5114 u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z6070,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7648,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3596⟩,⟨⟨Z605,(R Z5293 u115 115),Z605,Z605⟩,⟨(R u12 Z1413 12),Z6538,(R u12 Z1413 12),(R u12 Z1413 12)⟩,(R u109 Z2428 109),Z3854⟩,⟨⟨(R u65 Z853 65),(R Z5480 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),Z6857,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 (R u116 Z2905 116) 120),(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4614 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R Z5570 u124 124),Z922,Z922⟩,⟨Z1791,Z6906,Z1791,Z1791⟩,(R u121 Z2956 121)⟩,⟨⟨Z289,Z5017,Z289,Z289⟩,⟨(R u7 Z1132 7),(R Z5812 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),Z7278,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3452⟩,⟨⟨(R u12 Z453 12),(R (R Z5177 u84 84) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1339 u94 94),Z6202,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2223,Z3670⟩,⟨⟨Z683,Z5343,Z683,Z683⟩,⟨(R (R Z1497 u94 94) u125 125),Z6670,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u57 Z2518 57),(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4691 u114 114) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z978,(R Z5624 u127 127),Z978,Z978⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6978,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z317 7),(R Z5060 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z5865 u115 115) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2061 100),Z7508,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3521⟩,⟨⟨(R Z492 u76 76),(R Z5206 u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1381,Z6386,Z1381,Z1381⟩,Z2245,Z3715⟩,⟨⟨(R u71 Z746 71),(R Z5388 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1584,Z6750,Z1584,Z1584⟩,Z2735,(R (R Z4188 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4915 u84 84) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1058,(R Z5724 u127 127),Z1058,Z1058⟩,⟨Z1920,Z7097,Z1920,Z1920⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z334,(R (R Z5087 u84 84) u127 127),Z334,Z334⟩,⟨(R u120 Z1223 120),Z6010,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2119 121),Z7590,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3568⟩,⟨⟨(R u12 Z550 12),(R Z5246 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1401,Z6478,Z1401,Z1401⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3805⟩,⟨⟨Z811,(R Z5437 u114 114),Z811,Z811⟩,⟨Z1659,Z6814,Z1659,Z1659⟩,(R u126 (R u120 Z2812 120) 126),(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4964 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5772 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1974 u110 110),Z7206,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3380⟩,⟨⟨Z387,(R (R Z5121 u84 84) u114 114),Z387,Z387⟩,⟨(R u121 Z1279 121),Z6114,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u110 110),Z7701,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3611⟩,⟨⟨Z628,(R (R Z5302 u114 114) u127 127),Z628,Z628⟩,⟨(R (R Z1442 u84 84) u124 124),Z6558,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,Z2434,Z3862⟩,⟨⟨Z864,(R (R Z5498 u114 114) u127 127),Z864,Z864⟩,⟨Z1720,Z6885,Z1720,Z1720⟩,(R u120 (R u116 Z2916 116) 120),(R Z4464 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4620 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R (R Z5579 u115 115) u124 124),Z942,Z942⟩,⟨(R u100 Z1846 100),Z6911,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u121 Z2963 121)⟩,⟨⟨Z293,(R Z5028 u127 127),Z293,Z293⟩,⟨(R u7 Z1141 7),(R (R Z5842 u114 114) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z7322,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3458⟩,⟨⟨Z472,(R (R (R Z5186 u84 84) u115 115) u127 127),Z472,Z472⟩,⟨Z1358,Z6222,Z1358,Z1358⟩,Z2230,Z3677⟩,⟨⟨(R u7 Z716 7),(R Z5351 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,Z6698,Z1554,Z1554⟩,(R u121 Z2551 121),(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4706 u115 115) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z987,(R Z5639 u114 114),Z987,Z987⟩,⟨(R u100 Z1866 100),Z6995,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R (R Z3069 u115 115) u124 124) u127 127)⟩,⟨⟨(R u71 Z321 71),(R Z5069 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1177,Z5958,Z1177,Z1177⟩,⟨(R u120 Z2070 120),Z7518,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3530⟩,⟨⟨(R u12 Z500 12),(R Z5216 u114 114),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1389,Z6406,Z1389,Z1389⟩,(R u12 Z2252 12),Z3757⟩,⟨⟨(R u80 Z787 80),(R Z5402 u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1601 u127 127),Z6760,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R (R Z2744 u54 54) u61 61),(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4921,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R (R Z5742 u114 114) u127 127),Z1070,Z1070⟩,⟨Z1931,Z7132,Z1931,Z1931⟩,Z3319⟩,⟨⟨(R u7 Z340 7),(R Z5093 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,Z6030,Z1235,Z1235⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7594,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3574⟩,⟨⟨(R u12 Z560 12),Z5270,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1405,Z6502,Z1405,Z1405⟩,(R (R u109 Z2347 109) u125 125),Z3822⟩,⟨⟨(R u1 Z827 1),(R Z5463 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1675 1),Z6829,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2836,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4980,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5781 u115 115) u124 124),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z7217,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3386⟩,⟨⟨(R u65 Z415 65),(R (R Z5146 u84 84) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6130,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2194,Z7754,Z2194,Z2194⟩,Z3633⟩,⟨⟨(R u109 Z635 109),(R Z5309 u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z6582,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,Z2454,Z3868⟩,⟨⟨Z879,(R Z5505 u127 127),Z879,Z879⟩,⟨(R Z1735 u36 36),Z6890,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2939 57),(R Z4546 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4566 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z911 u84 84),(R Z5519 u124 124),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1753 100),Z6895,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z2947 57)⟩,⟨⟨Z247,(R Z4990 u127 127),Z247,Z247⟩,⟨Z1121,(R Z5796 u114 114),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z7253,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3427⟩,⟨⟨(R u65 Z427 65),(R (R Z5155 u84 84) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,Z6154,Z1316,Z1316⟩,Z2207,Z3647⟩,⟨⟨Z657,(R Z5321 u114 114),Z657,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),Z6614,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u80 Z2487 80),Z4060⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4668 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z5606 u124 124),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u100 Z1851 100),Z6946,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z3019 57)⟩,⟨⟨Z298,(R (R Z5049 u115 115) u124 124),Z298,Z298⟩,⟨(R u7 Z1149 7),(R (R Z5852 u124 124) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z7490,Z2030,Z2030⟩,Z3501⟩,⟨⟨Z485,Z5195,Z485,Z485⟩,⟨Z1370,Z6358,Z1370,Z1370⟩,Z2237,Z3694⟩,⟨⟨(R u7 Z725 7),Z5375,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1566,Z6725,Z1566,Z1566⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4729 u124 124) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,(R (R Z5646 u115 115) u127 127),Z1044,Z1044⟩,⟨(R u109 Z1899 109),Z7043,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u71 Z327 71),(R Z5077 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u56 56),Z5982,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2076 120),Z7568,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3546⟩,⟨⟨(R Z540 u76 76),(R Z5234 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1394,Z6426,Z1394,Z1394⟩,Z2269,Z3780⟩,⟨⟨(R u80 Z800 80),(R Z5413 u124 124),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1606,Z6796,Z1606,Z1606⟩,(R Z2766 u125 125),Z4274⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4936 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z5752 u124 124) u127 127),Z1076,Z1076⟩,⟨Z1951,Z7158,Z1951,Z1951⟩,Z3353⟩,⟨⟨(R u71 Z363 71),(R Z5102 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),Z6058,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7644,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3593⟩,⟨⟨(R u12 Z570 12),(R Z5283 u124 124),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u12 Z1410 12),Z6522,(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R Z2425 u45 45),Z3835⟩,⟨⟨(R u65 Z847 65),Z5474,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),Z6844,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 Z2854 120),(R Z4415 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4584 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z915 u114 114),(R Z5549 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1788 u36 36),Z6900,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2952 121)⟩,⟨⟨Z270,Z5014,Z270,Z270⟩,⟨(R Z1127 u94 94),(R (R Z5806 u114 114) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),Z7262,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3446⟩,⟨⟨Z436,(R (R Z5164 u84 84) u127 127),Z436,Z436⟩,⟨(R Z1336 u94 94),Z6190,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2219,Z3663⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5339 u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1490,Z6638,Z1490,Z1490⟩,Z2507,(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4687 u114 114) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,(R Z5615 u124 124),Z973,Z973⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6955,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z312 7),(R (R Z5056 u124 124) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),(R (R Z5859 u114 114) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u56 56),Z7501,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3509⟩,⟨⟨(R Z489 u76 76),Z5201,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1375,Z6374,Z1375,Z1375⟩,Z2241,Z3710⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5381 u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1580,Z6738,Z1580,Z1580⟩,(R Z2635 u52 52),(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4904 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,(R Z5715 u124 124),Z1053,Z1053⟩,⟨(R u109 Z1905 109),Z7084,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u71 Z331 71),(R (R Z5082 u84 84) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),Z5998,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2112 121),Z7587,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3563⟩,⟨⟨Z545,(R Z5241 u114 114),Z545,Z545⟩,⟨Z1398,Z6446,Z1398,Z1398⟩,(R (R Z2291 u76 76) u124 124),Z3786⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5429 u124 124),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u80 Z1640 80),Z6808,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u126 (R u120 Z2800 120) 126),(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4947 u115 115),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1088,(R Z5759 u124 124),Z1088,Z1088⟩,⟨Z1969,Z7203,Z1969,Z1969⟩,Z3373⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5116 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1274 121),Z6074,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z7691,Z2171,Z2171⟩,Z3606⟩,⟨⟨Z620,(R Z5296 u124 124),Z620,Z620⟩,⟨(R u12 Z1414 12),Z6542,(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R u109 Z2429 109),Z3858⟩,⟨⟨(R u65 Z854 65),(R Z5492 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z6858,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 Z2908 120),(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4616 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R Z5571 u127 127),Z926,Z926⟩,⟨(R u100 Z1793 100),Z6907,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z290,(R Z5019 u124 124),Z290,Z290⟩,⟨(R u7 Z1135 7),(R Z5813 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z7308,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3454⟩,⟨⟨(R u12 Z454 12),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1340 u94 94),Z6210,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2224,Z3671⟩,⟨⟨(R u80 Z689 80),Z5345,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6674,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u57 Z2521 57),(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4692 u114 114) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z981,(R Z5632 u114 114),Z981,Z981⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6983,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z318 71),(R Z5063 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 (R u100 Z2062 100) 120),Z7512,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,Z3522⟩,⟨⟨Z493,(R Z5207 u127 127),Z493,Z493⟩,⟨Z1384,Z6390,Z1384,Z1384⟩,(R u12 Z2246 12),Z3716⟩,⟨⟨(R u71 Z748 71),(R Z5389 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1585,Z6751,Z1585,Z1585⟩,Z2738,Z4200⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4917 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1060,(R Z5736 u124 124),Z1060,Z1060⟩,⟨Z1924,Z7114,Z1924,Z1924⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u7 Z335 7),(R Z5088 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1224 120),Z6014,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7591,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3569⟩,⟨⟨(R u12 Z554 12),(R Z5266 u124 124),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u12 Z1402 12),Z6490,(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3806⟩,⟨⟨(R u1 Z814 1),(R Z5441 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z6817,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 (R u120 Z2813 120) 126),Z4316⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4965 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5773 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1975 u110 110),Z7207,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3382⟩,⟨⟨(R u1 Z392 1),(R (R Z5125 u84 84) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z6118,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2187 u110 110),Z7742,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3613⟩,⟨⟨(R u109 Z629 109),(R (R Z5305 u115 115) u124 124),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1443 u76 76) u124 124),Z6566,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R u109 Z2438 109),Z3863⟩,⟨⟨Z868,(R (R Z5501 u115 115) u124 124),Z868,Z868⟩,⟨Z1729,Z6887,Z1729,Z1729⟩,(R u120 (R u116 Z2917 116) 120),(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4652 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R Z5582 u124 124),Z943,Z943⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6912,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z294,(R Z5040 u124 124),Z294,Z294⟩,⟨(R u7 Z1143 7),(R (R Z5845 u115 115) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z7332,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3477⟩,⟨⟨Z473,(R (R Z5188 u84 84) u124 124),Z473,Z473⟩,⟨Z1363,Z6254,Z1363,Z1363⟩,Z2233,Z3679⟩,⟨⟨(R u7 Z719 7),(R Z5368 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1557,Z6713,Z1557,Z1557⟩,(R (R Z2556 u114 114) u115 115),(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4714 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z992 u52 52),(R (R Z5641 u114 114) u124 124),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1871,Z6996,Z1871,Z1871⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u71 Z322 71),(R (R Z5071 u84 84) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5962,Z1182,Z1182⟩,⟨(R u120 Z2072 120),Z7523,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3531⟩,⟨⟨(R u12 Z503 12),(R Z5220 u124 124),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1390,Z6410,Z1390,Z1390⟩,Z2254,Z3763⟩,⟨⟨(R u80 Z788 80),(R (R Z5406 u114 114) u124 124),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1602 u127 127),Z6767,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2755,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4927,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1072,(R (R Z5745 u115 115) u124 124),Z1072,Z1072⟩,⟨Z1937,Z7133,Z1937,Z1937⟩,Z3321⟩,⟨⟨(R u7 Z341 7),(R Z5095 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),Z6034,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7596,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3575⟩,⟨⟨(R u12 Z561 12),(R Z5272 u115 115),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u12 Z1406 12),Z6506,(R u12 Z1406 12),(R u12 Z1406 12)⟩,Z2401,Z3823⟩,⟨⟨Z833,Z5464,Z833,Z833⟩,⟨(R u65 Z1689 65),Z6833,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2848 u56 56),(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4981,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,(R (R Z5782 u115 115) u127 127),Z1109,Z1109⟩,⟨(R u7 Z1984 7),Z7223,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3388⟩,⟨⟨(R u65 Z418 65),(R (R Z5147 u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6134,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2196,Z7778,Z2196,Z2196⟩,Z3635⟩,⟨⟨(R u109 Z641 109),(R (R Z5312 u124 124) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1447,Z6586,Z1447,Z1447⟩,Z2459,Z3875⟩,⟨⟨Z882,(R (R Z5508 u124 124) u127 127),Z882,Z882⟩,⟨(R u100 Z1739 100),Z6891,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u57 Z2940 57),(R Z4548 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4581 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u114 114),(R Z5520 u127 127),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R Z1763 u114 114),Z6896,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z267,(R Z5010 u124 124),Z267,Z267⟩,⟨(R Z1123 u94 94),(R Z5800 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z7258,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3439⟩,⟨⟨(R u65 Z428 65),(R (R Z5156 u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,Z6158,Z1317,Z1317⟩,Z2212,Z3649⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5325 u124 124),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6618,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u80 Z2489 80),Z4062⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4670 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u115 115),(R Z5607 u127 127),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6949,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z5050 u115 115) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2051 u36 36) u56 56),Z7491,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,Z3503⟩,⟨⟨Z486,Z5197,Z486,Z486⟩,⟨Z1372,Z6362,Z1372,Z1372⟩,Z2238,Z3696⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5376 u114 114),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1574,Z6726,Z1574,Z1574⟩,Z2629,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4730 u124 124) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,(R Z5648 u124 124),Z1046,Z1046⟩,⟨Z1900,Z7044,Z1900,Z1900⟩,(R u64 Z3221 64)⟩,⟨⟨(R u71 Z328 71),(R Z5078 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1206 u56 56),Z5986,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2083,Z7578,Z2083,Z2083⟩,Z3547⟩,⟨⟨(R Z541 u76 76),Z5236,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1395,Z6430,Z1395,Z1395⟩,(R u100 Z2270 100),Z3782⟩,⟨⟨(R u80 Z804 80),(R Z5414 u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1611,Z6797,Z1611,Z1611⟩,(R Z2767 u125 125),Z4276⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z5754,Z1077,Z1077⟩,⟨Z1957,Z7176,Z1957,Z1957⟩,Z3357⟩,⟨⟨(R u71 Z364 71),(R Z5108 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1268 121),Z6062,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7646,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3594⟩,⟨⟨Z599,(R Z5284 u127 127),Z599,Z599⟩,⟨(R u12 Z1411 12),Z6530,(R u12 Z1411 12),(R u12 Z1411 12)⟩,Z2426,Z3840⟩,⟨⟨(R u65 Z849 65),(R Z5475 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6847,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2855 120),(R Z4416 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4586 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u114 114),(R Z5550 u127 127),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R Z1789 u36 36),Z6903,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 Z2953 121)⟩,⟨⟨Z286,(R Z5015 u114 114),Z286,Z286⟩,⟨(R Z1128 u94 94),(R (R Z5809 u115 115) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),Z7266,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3447⟩,⟨⟨Z440,(R (R Z5172 u84 84) u114 114),Z440,Z440⟩,⟨(R Z1337 u94 94),Z6194,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2220,Z3665⟩,⟨⟨(R u80 Z679 80),Z5341,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6642,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 Z2509 57),(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4688 u114 114) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z975,(R Z5616 u127 127),Z975,Z975⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6961,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z314 7),(R Z5058 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2055 u36 36) u56 56),Z7502,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,Z3515⟩,⟨⟨(R Z490 u76 76),(R Z5202 u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1376,Z6378,Z1376,Z1376⟩,Z2242,Z3712⟩,⟨⟨(R u71 Z742 71),Z5383,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1581,Z6739,Z1581,Z1581⟩,(R Z2637 u52 52),(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4905 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,(R Z5716 u127 127),Z1054,Z1054⟩,⟨(R u109 Z1911 109),Z7085,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u71 Z332 71),(R (R Z5083 u84 84) u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1217 120),Z6002,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7588,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3564⟩,⟨⟨(R u12 Z548 12),(R Z5242 u115 115),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1399,Z6450,Z1399,Z1399⟩,(R u109 Z2334 109),Z3801⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5430 u127 127),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u80 Z1649 80),Z6809,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u126 Z2806 126),(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4950 u124 124),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5760 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1971 u110 110),Z7204,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3375⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5117 u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1276 121),Z6078,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,Z7693,Z2177,Z2177⟩,Z3609⟩,⟨⟨(R Z621 u45 45),(R Z5297 u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1421,Z6550,Z1421,Z1421⟩,(R u109 Z2431 109),Z3859⟩,⟨⟨(R u65 Z856 65),(R Z5493 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,Z6869,Z1706,Z1706⟩,(R u120 (R u116 Z2910 116) 120),(R Z4462 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4618 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R (R Z5575 u114 114) u124 124),Z938,Z938⟩,⟨(R Z1817 u115 115),Z6908,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u121 Z2961 121)⟩,⟨⟨Z291,(R Z5020 u127 127),Z291,Z291⟩,⟨(R u7 Z1137 7),(R (R Z5816 u124 124) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z7309,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3455⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5182 u84 84) u114 114) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1341,Z6214,Z1341,Z1341⟩,Z2226,Z3674⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5346 u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1499 u125 125),Z6678,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u57 Z2522 57),(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4702 u115 115) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z5636 u124 124),Z982,Z982⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6988,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z319 71),(R Z5066 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R Z5871 u124 124) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2064 120),Z7513,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3524⟩,⟨⟨(R u12 Z497 12),Z5208,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1386,Z6398,Z1386,Z1386⟩,Z2248,Z3754⟩,⟨⟨(R u71 Z749 71),(R Z5397 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1590,Z6754,Z1590,Z1590⟩,(R (R Z2740 u54 54) u61 61),Z4214⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4919 u84 84) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1064,(R Z5737 u127 127),Z1064,Z1064⟩,⟨Z1925,Z7124,Z1925,Z1925⟩,Z3317⟩,⟨⟨(R u7 Z337 7),(R Z5089 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1228 120),Z6018,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2123 121),Z7592,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3570⟩,⟨⟨(R u12 Z555 12),(R Z5267 u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1403,Z6494,Z1403,Z1403⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3808⟩,⟨⟨(R u1 Z817 1),(R Z5442 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z6818,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2818 126),Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4977 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z5777 u114 114) u124 124),Z1103,Z1103⟩,⟨(R Z1976 u110 110),Z7211,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3384⟩,⟨⟨(R u1 Z398 1),(R (R Z5126 u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,Z6122,Z1288,Z1288⟩,⟨(R Z2188 u110 110),Z7743,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3620⟩,⟨⟨Z631,(R (R Z5306 u115 115) u127 127),Z631,Z631⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z6570,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,(R u109 Z2440 109),Z3864⟩,⟨⟨Z875,(R (R Z5502 u115 115) u127 127),Z875,Z875⟩,⟨Z1732,Z6888,Z1732,Z1732⟩,(R u120 (R u116 Z2923 116) 120),(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4660,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R Z5586 u124 124) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1848 100),Z6913,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z295,(R Z5041 u127 127),Z295,Z295⟩,⟨(R u7 Z1145 7),(R (R Z5846 u115 115) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z7334,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3489⟩,⟨⟨Z476,(R (R Z5189 u84 84) u127 127),Z476,Z476⟩,⟨Z1364,Z6278,Z1364,Z1364⟩,Z2234,Z3689⟩,⟨⟨(R u7 Z720 7),(R Z5371 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1560,Z6714,Z1560,Z1560⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4715 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z994 u52 52),(R (R Z5642 u114 114) u127 127),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R Z1893 u45 45),Z7005,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z5072 u84 84) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1183,Z5966,Z1183,Z1183⟩,⟨(R u120 (R u100 Z2073 100) 120),Z7527,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,Z3533⟩,⟨⟨Z519,(R Z5221 u127 127),Z519,Z519⟩,⟨Z1391,Z6414,Z1391,Z1391⟩,(R u12 Z2255 12),Z3775⟩,⟨⟨(R u80 Z794 80),(R (R Z5407 u114 114) u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1603 u127 127),Z6793,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2757,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4931 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1073,(R (R Z5746 u115 115) u127 127),Z1073,Z1073⟩,⟨(R (R Z1945 u46 46) u54 54),Z7137,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3326⟩,⟨⟨(R u7 Z344 7),(R (R Z5096 u84 84) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z6046,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z7601,Z2136,Z2136⟩,Z3579⟩,⟨⟨(R u12 Z562 12),(R Z5275 u124 124),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1407,Z6510,Z1407,Z1407⟩,Z2411,Z3824⟩,⟨⟨(R u65 Z840 65),(R Z5468 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z6835,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2849 u56 56),(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4982,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,(R Z5784 u124 124),Z1112,Z1112⟩,⟨(R u7 Z1986 7),Z7234,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3390⟩,⟨⟨(R u65 Z421 65),(R Z5148 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u58 58),Z6138,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2198,Z7779,Z2198,Z2198⟩,Z3642⟩,⟨⟨(R u109 Z644 109),Z5314,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1458,Z6602,Z1458,Z1458⟩,(R u64 Z2460 64),Z3881⟩,⟨⟨Z885,Z5510,Z885,Z885⟩,⟨(R u100 Z1740 100),Z6892,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u57 Z2941 57),(R Z4550 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27664 ok27664)
