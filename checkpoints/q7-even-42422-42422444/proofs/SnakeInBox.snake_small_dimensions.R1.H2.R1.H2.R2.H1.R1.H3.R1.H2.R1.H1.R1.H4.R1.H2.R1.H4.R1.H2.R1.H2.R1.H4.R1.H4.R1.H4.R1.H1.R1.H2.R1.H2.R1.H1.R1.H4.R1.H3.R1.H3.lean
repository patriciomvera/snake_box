import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s17278 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8633913994989921583156) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 7453205266386399789082) (lf 1400875) (lf 1400875)) (lf 122610245066907) (lf 3539307)) (node (node (lf 1269899) (lf 1053954470104891464) (lf 1269899) (lf 1269899)) (node (lf 12282405043) (lf 7674728344649111994430) (lf 12282405043) (lf 12282405043)) (lf 130857656139946) (lf 1144008871808172043)) (node (node (lf 12013723795) (lf 7305586267904576503816) (lf 12013723795) (lf 12013723795)) (lf 1144019321196232862) (lf 17114710238) (lf 774704903452196892)) (node (node (lf 6375858207) (lf 8191048000041778364428) (lf 6375858207) (lf 6375858207)) (lf 114912724082829) (lf 3391797) (lf 7516782632))) (node (node (node (lf 1335431) (lf 98963563479092) (lf 1335431) (lf 1335431)) (node (lf 11068262641749675245580) (lf 8781650062872800903194) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 105785658228184424664121374) (lf 3449251)) (node (node (lf 385055) (lf 7516979272) (lf 385055) (lf 385055)) (lf 3691405335) (lf 62129856929839) (lf 100064618414134)) (node (node (lf 10256632915856606773254) (lf 6272640657369000624136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 13624729795) (lf 3178765) (lf 85768618442780)) (node (node (lf 6509830173) (lf 7453340366678639755276) (lf 6509830173) (lf 6509830173)) (lf 7449862223) (lf 3211591) (lf 128649974775848))) (node (node (node (lf 4630618117) (lf 100062269702198) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 7305793446681575456800) (lf 4228243495) (lf 4228243495)) (lf 13060772240729089523746) (lf 3539327)) (node (node (lf 1695903) (lf 7517012052) (lf 1695903) (lf 1695903)) (lf 434217) (lf 1657386792527724592) (lf 6443040779)) (node (node (lf 50031738707987) (lf 7231979435594699227144) (lf 50031738707987) (lf 50031738707987)) (lf 13222035588) (lf 3195163) (lf 981879282806915112)) (node (node (lf 15235113123) (lf 7010483405318030360596) (lf 15235113123) (lf 15235113123)) (lf 62128917192781) (lf 3391829) (lf 837764093523214380))) (node (node (node (lf 1237127) (lf 102262098165818) (lf 1237127) (lf 1237127)) (node (lf 3288702993) (lf 7674701309857208188966) (lf 3288702993) (lf 3288702993)) (lf 15235342503) (lf 102258474024971)) (node (node (lf 11879456909) (lf 792721503602212896) (lf 11879456909) (lf 11879456909)) (lf 1482909) (lf 958517) (lf 139646433230859)) (node (node (lf 1279038238836817932) (lf 7305577262904345001996) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 99740291233317385788735498) (lf 3309863) (lf 981884780365135912)) (node (node (lf 10846928735012546469894) (lf 7305766419586253045782) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 14698569875) (lf 3408225) (lf 94565516869676)))) (node (node (node (node (lf 155659) (lf 98962489540660) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 7010528444612839030810) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 122060489244826) (lf 3285391)) (node (node (lf 42334217805837) (lf 6443139144) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856883) (lf 8191291221909447508030) (lf 12550856883) (lf 12550856883)) (lf 7584194667) (lf 98965106786356)) (node (node (lf 7748434236364146507923) (lf 6125039683181291503624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 516129) (lf 3187075) (lf 810733701544968220)) (node (node (lf 14966595743) (lf 7010483400919983849484) (lf 14966595743) (lf 14966595743)) (lf 112713499443340) (lf 3277113) (lf 112156897542184))) (node (node (node (lf 1597579) (lf 1053941276368257076) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 7010510433512864399392) (lf 97318390292645) (lf 97318390292645)) (lf 122610177917086) (lf 3391869)) (node (node (lf 1187979) (lf 139646433263688) (lf 1187979) (lf 1187979)) (lf 7986405399) (lf 17114718443) (lf 100062001020939)) (node (node (lf 819742003734659206) (lf 7305658325498614562824) (lf 819742003734659206) (lf 819742003734659206)) (lf 15235375299) (lf 3162383) (lf 918820092333621276)) (node (node (lf 2617548835) (lf 8781587004781436207116) (lf 2617548835) (lf 2617548835)) (lf 16040730831) (lf 3408201) (lf 7517012008))) (node (node (node (lf 11074084997) (lf 100062269800502) (lf 11074084997) (lf 11074084997)) (node (lf 11879702695) (lf 8191147092427720228900) (lf 11879702695) (lf 11879702695)) (lf 15772442819) (lf 837755296490422283)) (node (node (lf 1140957193) (lf 1053962166686482522) (lf 1140957193) (lf 1140957193)) (lf 11585104751532957909034) (lf 1007699) (lf 128651921014856)) (node (node (lf 120407060603027) (lf 8781505937789120135176) (lf 120407060603027) (lf 120407060603027)) (lf 113263053914246) (lf 3375389) (lf 94565516541992)) (node (node (lf 55528894308389) (lf 7010510426915794632724) (lf 55528894308389) (lf 55528894308389)) (lf 101553901283135817486237712) (lf 3539285) (lf 837764096207568940))) (node (node (node (lf 9740061023700435124228) (lf 1144016568389894202) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318457409680) (lf 7674728331454972461094) (lf 97318457409680) (lf 97318457409680)) (lf 59930565173291) (lf 6442778635)) (node (node (lf 14026940553) (lf 936845487368699952) (lf 14026940553) (lf 14026940553)) (lf 4228341807) (lf 1040507) (lf 774704900767809564)) (node (node (lf 10537361549) (lf 8781316788803793485836) (lf 10537361549) (lf 10537361549)) (lf 8043708269824413548682) (lf 3162411) (lf 1144014369366392872)) (node (node (lf 819750800901554310) (lf 8781505945485701529622) (lf 819750800901554310) (lf 819750800901554310)) (lf 1531287650685304852) (lf 3514795) (lf 1053936877919043628)))) (node (node (node (node (lf 548899) (lf 1144013269854912564) (lf 548899) (lf 548899)) (node (lf 8633859947400709554314) (lf 8781415875692177211418) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1826911) (lf 3408241)) (node (node (lf 112710479126669) (lf 139646433132616) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 7584194661) (lf 98961684070411)) (node (node (lf 46732801187861) (lf 7305631303900850290696) (lf 46732801187861) (lf 46732801187861)) (lf 1597507) (lf 3318163) (lf 819740901605031964)) (node (node (lf 12819095703) (lf 8781370831999322030092) (lf 12819095703) (lf 12819095703)) (lf 5436465223) (lf 3506491) (lf 6711574568))) (node (node (node (lf 7158066364012550996100) (lf 837769592960401462) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 7231916398394055458848) (lf 1433647) (lf 1433647)) (lf 1144036915530023070) (lf 3506557)) (node (node (lf 1695889) (lf 1144026463994544204) (lf 1695889) (lf 1695889)) (lf 100617327796375) (lf 1144045712696787118) (lf 1144014369970962486)) (node (node (lf 1237129) (lf 6494019600652427411464) (lf 1237129) (lf 1237129)) (lf 46734412161093) (lf 3293455) (lf 85768618639388)) (node (node (lf 11208532131) (lf 6125012668180596998164) (lf 11208532131) (lf 11208532131)) (lf 14966972615) (lf 3260747) (lf 810742495758942252))) (node (node (node (lf 13221601413) (lf 1144014369366769718) (lf 13221601413) (lf 13221601413)) (node (lf 12819226795) (lf 7674611237864660615206) (lf 12819226795) (lf 12819226795)) (lf 107598678076771388835266596) (lf 85768349646859)) (node (node (lf 2214731785) (lf 666609718516678668) (lf 2214731785) (lf 2214731785)) (lf 12819325099) (lf 679987) (lf 7516782603)) (node (node (lf 8043618172539877081226) (lf 5682263784414951669772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 44535120437257) (lf 3522845) (lf 981883680853491752)) (node (node (lf 98967590576290) (lf 7010510428015306260502) (lf 98967590576290) (lf 98967590576290)) (lf 114912791199888) (lf 3359067) (lf 94564443029548))) (node (node (node (lf 9731907717) (lf 102262098395194) (lf 9731907717) (lf 9731907717)) (node (lf 11879694480) (lf 7231979457584931782704) (lf 11879694480) (lf 11879694480)) (lf 109412288176133265261609002) (lf 9060614184)) (node (node (lf 7674638256168252833928) (lf 5460866824533992112136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 69823216705591) (lf 1007725) (lf 85767544438812)) (node (node (lf 2214846487) (lf 6125012663782550487052) (lf 2214846487) (lf 2214846487)) (lf 1679437) (lf 3309867) (lf 102261292744744)) (node (node (lf 3288670247) (lf 8191291199919214952470) (lf 3288670247) (lf 3288670247)) (lf 1540295950055653398) (lf 3391845) (lf 819754093060210740)))) (node (node (node (node (lf 1204357) (lf 98963563380788) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 8191147086930162090010) (lf 1417261) (lf 1417261)) (lf 6510338079) (lf 3506545)) (node (node (lf 385041) (lf 119854284357704) (lf 385041) (lf 385041)) (lf 12148056213) (lf 7315693613) (lf 98965107114036)) (node (node (lf 12147925125) (lf 7231862342004387381256) (lf 12147925125) (lf 12147925125)) (lf 13356277955) (lf 3227913) (lf 918820090991411228)) (node (node (lf 2214846493) (lf 8191120057635816423436) (lf 2214846493) (lf 2214846493)) (lf 6375989323) (lf 3522881) (lf 119853479051304))) (node (node (node (lf 2483101701) (lf 100063074910262) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 7231979448788838760480) (lf 7449485359) (lf 7449485359)) (lf 1585320401457250336) (lf 3408255)) (node (node (lf 1302663) (lf 119853210615892) (lf 1302663) (lf 1302663)) (lf 100617260679318) (lf 1657386792662171728) (lf 1053944574500093963)) (node (node (lf 87970997764232) (lf 7453277314084833198088) (lf 87970997764232) (lf 87970997764232)) (lf 55531042021381) (lf 3227927) (lf 1144000075715608604)) (node (node (lf 11476983971) (lf 7674539170375017906196) (lf 11476983971) (lf 11476983971)) (lf 62127843434569) (lf 3178833) (lf 8633886968994110799916))) (node (node (node (lf 188423) (lf 981886979388538938) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 7453277330577507614758) (lf 16040583343) (lf 16040583343)) (lf 1859751) (lf 98965106622504)) (node (node (lf 5436088337) (lf 855766400424722454) (lf 5436088337) (lf 5436088337)) (lf 1532085) (lf 1728691) (lf 119853210615819)) (node (node (lf 15944730714125) (lf 6272559594774731063308) (lf 15944730714125) (lf 15944730714125)) (lf 58829979623499) (lf 3162407) (lf 1144013269854748712)) (node (node (lf 1368103) (lf 7010528442413815775254) (lf 1368103) (lf 1368103)) (lf 696403) (lf 3277151) (lf 1144008871808401452))) (node (node (node (lf 221195) (lf 112155823800392) (lf 221195) (lf 221195)) (node (lf 3959857203) (lf 7305793455477668479024) (lf 3959857203) (lf 3959857203)) (lf 131407411962027) (lf 918828887084204043)) (node (node (lf 1812127763) (lf 5903624711100845686792) (lf 1812127763) (lf 1812127763)) (lf 140200551833759) (lf 14093884496544902529118) (lf 1053928081825529884)) (node (node (lf 4228112411) (lf 7231817308207136849932) (lf 4228112411) (lf 4228112411)) (lf 12249124497688531386380) (lf 3506477) (lf 112155286896680)) (node (node (lf 26940786647049) (lf 6493974574551758274586) (lf 26940786647049) (lf 26940786647049)) (lf 12765696389844703002650) (lf 3539301) (lf 819754095744565300))))) (node (node (node (node (node (lf 155653) (lf 918833285130944564) (lf 155653) (lf 155653)) (node (lf 32438747504683) (lf 7674566195271317061658) (lf 32438747504683) (lf 32438747504683)) (lf 122610245001371) (lf 3162479)) (node (node (lf 1400971) (lf 112157702848584) (lf 1400971) (lf 1400971)) (node (lf 12550840499) (lf 8781532989073698357310) (lf 12550840499) (lf 12550840499)) (lf 130857655943338) (lf 819754091852234763)) (node (node (lf 14161207443) (lf 7674521149379438624776) (lf 14161207443) (lf 14161207443)) (lf 1144019320927797406) (lf 17114710206) (lf 774704904525938716)) (node (node (lf 10805829787) (lf 6051252709085342334988) (lf 10805829787) (lf 10805829787)) (lf 114362968260804) (lf 3473717) (lf 139646433034280))) (node (node (node (lf 1597575) (lf 1053941275965554740) (lf 1597575) (lf 1597575)) (node (lf 11068532859376786292772) (lf 6125057710773940551712) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 140202699612367) (lf 3187075)) (node (node (lf 647199) (lf 139646433230920) (lf 647199) (lf 647199)) (lf 4228309031) (lf 13503521126143666798638) (lf 100064618512438)) (node (node (lf 12282159251) (lf 6494001586253917896712) (lf 12282159251) (lf 12282159251)) (lf 14161600707) (lf 3195149) (lf 1053928081825792028)) (node (node (lf 10625756950164884652048) (lf 7674701295563557027852) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14027448523) (lf 3227975) (lf 7516979240))) (node (node (node (lf 4630814725) (lf 100063075008566) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 7674728328156437577760) (lf 7449468967) (lf 7449468967)) (lf 1925347) (lf 85764591550475)) (node (node (lf 1695919) (lf 139646433263700) (lf 1695919) (lf 1695919)) (lf 171527438237736) (lf 974947) (lf 6711476231)) (node (node (lf 85231410240267290920763402) (lf 7305766411889671651336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 13691822212) (lf 3244315) (lf 94564442800168)) (node (node (lf 1351717) (lf 7231844334202947633172) (lf 1351717) (lf 1351717)) (lf 62128917192777) (lf 3424597) (lf 837764094328520748))) (node (node (node (lf 1368199) (lf 918836586081779770) (lf 1368199) (lf 1368199)) (node (lf 7583703085) (lf 8191210143922015158310) (lf 7583703085) (lf 7583703085)) (lf 16040648871) (lf 9060286504)) (node (node (lf 14026940557) (lf 792723702625468452) (lf 14026940557) (lf 14026940557)) (lf 1417373) (lf 1040503) (lf 7517011979)) (node (node (lf 1279039888305586188) (lf 7453151215494289850380) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 129206509478091) (lf 3326247) (lf 100062001020968)) (node (node (lf 10846928735012479320070) (lf 7453340372176197894166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 119860928987282) (lf 3440993) (lf 1144008871808499756)))) (node (node (node (node (lf 286731) (lf 98962757976116) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 7453250302382673575962) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 122060489179290) (lf 3309935)) (node (node (lf 80999653353768227677749252) (lf 6711574600) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 7674737355146901635140) (lf 12282388643) (lf 12282388643)) (lf 7315742821) (lf 98960878764043)) (node (node (lf 1220629) (lf 6493974564656153624584) (lf 1220629) (lf 1220629)) (lf 4228259873) (lf 3195139) (lf 8633886960198017777692)) (node (node (lf 10671579287) (lf 7231844329804901122060) (lf 10671579287) (lf 10671579287)) (lf 114362968211596) (lf 3359035) (lf 112157702848552))) (node (node (node (lf 1335443) (lf 1144013269855240244) (lf 1335443) (lf 1335443)) (node (lf 11611234469) (lf 7674593220167616217120) (lf 11611234469) (lf 11611234469)) (lf 139652943790238) (lf 3416479)) (node (node (lf 1187975) (lf 128650377510984) (lf 1187975) (lf 1187975)) (lf 34638307581975) (lf 140203773485263) (lf 100064618643510)) (node (node (lf 1237141) (lf 7453232278088559411208) (lf 1237141) (lf 1237141)) (lf 1613893) (lf 3211535) (lf 85768350105628)) (node (node (lf 2885984291) (lf 8781650055176219508748) (lf 2885984291) (lf 2885984291)) (lf 13893198023) (lf 3162443) (lf 139646433263656))) (node (node (node (lf 13221568645) (lf 100063075106870) (lf 13221568645) (lf 13221568645)) (node (lf 12819243183) (lf 8191210142822503530532) (lf 12819243183) (lf 12819243183)) (lf 59930162520133) (lf 85766739034123)) (node (node (lf 2214731789) (lf 7517012064) (lf 2214731789) (lf 2214731789)) (lf 11585104751532957909018) (lf 1007667) (lf 128652189450312)) (node (node (lf 120409073868947) (lf 7674728314962298044424) (lf 120409073868947) (lf 120409073868947)) (lf 44535120453701) (lf 3391773) (lf 1144008871808172072)) (node (node (lf 55528894341157) (lf 5903651740395191353366) (lf 55528894341157) (lf 55528894341157)) (lf 101553901350691461298454544) (lf 3408215) (lf 918828887084433452))) (node (node (node (lf 9740205138888510980100) (lf 8634058113476532584506) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879694508) (lf 7674737338654227218470) (lf 11879694508) (lf 11879694508)) (lf 61030076801067) (lf 9060515880)) (node (node (lf 11879587985) (lf 936845487771353136) (lf 11879587985) (lf 11879587985)) (lf 4228341791) (lf 1007723) (lf 819740897712603164)) (node (node (lf 10805813389) (lf 7010438364923710062604) (lf 10805813389) (lf 10805813389)) (lf 8634004080183119200394) (lf 3195179) (lf 102259413696552)) (node (node (lf 26940786663461) (lf 7305793441184017317910) (lf 26940786663461) (lf 26940786663461)) (lf 1531287650685190164) (lf 3539297) (lf 94565517000748)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98962489638964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695816810634) (lf 7010555466210603302938) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 6510338139) (lf 3441009)) (node (node (lf 6346382602072256233604) (lf 119853210615880) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 3557072917) (lf 7584194637) (lf 981883680853491723)) (node (node (lf 10182836931262867980292) (lf 7674566185375712411656) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4765294659) (lf 3350935) (lf 9371765730346996776988)) (node (node (lf 14966579351) (lf 7010510422517748121612) (lf 14966579351) (lf 14966579351)) (lf 6376005711) (lf 3522875) (lf 7516880936))) (node (node (node (lf 1089541) (lf 837769593765707830) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 7305703374689027883040) (lf 3288719403) (lf 3288719403)) (lf 53332689952801) (lf 3539325)) (node (node (lf 1302667) (lf 1053954470105088076) (lf 1302667) (lf 1302667)) (lf 105015642742935) (lf 62129856946225) (lf 1144014369366392843)) (node (node (lf 1319061) (lf 7010555456314998652936) (lf 1319061) (lf 1319061)) (lf 55530505183301) (lf 3326223) (lf 85769423945756)) (node (node (lf 11476967587) (lf 7010456383720266088468) (lf 11476967587) (lf 11476967587)) (lf 16040714439) (lf 3342667) (lf 810742496564248620))) (node (node (node (lf 13221666949) (lf 1144014369366868022) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 7010555472807673069606) (lf 16040452267) (lf 16040452267)) (lf 13134604257418382180388) (lf 1053928081825431563)) (node (node (lf 3288473609) (lf 666609718919331852) (lf 3288473609) (lf 3288473609)) (lf 105015911276699) (lf 111830139851395718072385586) (lf 1144026463994478603)) (node (node (lf 1286173) (lf 5903624713299868942348) (lf 1286173) (lf 1286173)) (lf 1477220814650114056) (lf 3211553) (lf 98962489376808)) (node (node (lf 94569074278532) (lf 7453232285785140805654) (lf 94569074278532) (lf 94569074278532)) (lf 14027440272) (lf 3391835) (lf 94564711465004))) (node (node (node (lf 79174032212100) (lf 1144016568390025274) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879678096) (lf 7453340386469849055280) (lf 11879678096) (lf 11879678096)) (lf 109412288176133265261412394) (lf 139647037456424)) (node (node (lf 1204243) (lf 5682227753418909384712) (lf 1204243) (lf 1204243)) (lf 105015911309471) (lf 208915397509228) (lf 981870486713860124)) (node (node (lf 4228128799) (lf 6272586616372495335436) (lf 4228128799) (lf 4228128799)) (lf 44535388921925) (lf 3375405) (lf 1053944574500093992)) (node (node (lf 26940786663433) (lf 6051252716781923729434) (lf 26940786663433) (lf 26940786663433)) (lf 1794139) (lf 3424613) (lf 819754093865517108)))) (node (node (node (node (lf 1335429) (lf 1144013269855010868) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 7231979445490303877146) (lf 26941055131685) (lf 26941055131685)) (lf 8523604059) (lf 3359091)) (node (node (lf 647185) (lf 1144034160575987784) (lf 647185) (lf 647185)) (lf 99517749035156) (lf 7315497005) (lf 98963563118603)) (node (node (lf 1237015) (lf 7305649318299359805448) (lf 1237015) (lf 1237015)) (lf 13624713411) (lf 3260681) (lf 85767544700956)) (node (node (lf 6509830175) (lf 8781415867995595816972) (lf 6509830175) (lf 6509830175)) (lf 7449731147) (lf 3547567) (lf 119854284357672))) (node (node (node (lf 4630585349) (lf 1144014369366540342) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 7305766425083811184672) (lf 3154468903) (lf 3154468903)) (lf 193520556703776) (lf 3441023)) (node (node (lf 1433735) (lf 128649974775892) (lf 1433735) (lf 1433735)) (lf 104465886920854) (lf 1657386792662171696) (lf 102262098051083)) (node (node (lf 1269787) (lf 7674638242969750470664) (lf 1269787) (lf 1269787)) (lf 97926090784102505085681668) (lf 3277079) (lf 819749693805658152)) (node (node (lf 12013854883) (lf 6051252713483388846100) (lf 12013854883) (lf 12013854883)) (lf 62128917192783) (lf 3244369) (lf 810742498443296812))) (node (node (node (lf 319495) (lf 102261024423994) (lf 319495) (lf 319495)) (node (lf 3288719405) (lf 8781442903887011250214) (lf 3288719405) (lf 3288719405)) (lf 1958087) (lf 98959536488459)) (node (node (lf 5436219409) (lf 855766400827375638) (lf 5436219409) (lf 5436219409)) (lf 1532077) (lf 15168323762) (lf 1144034160575987723)) (node (node (lf 18143888187405) (lf 6493920523659648335884) (lf 18143888187405) (lf 18143888187405)) (lf 99739700883462732043010058) (lf 3211559) (lf 837769590141796392)) (node (node (lf 88858040197222780681601030) (lf 7010555464011580047382) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6107603027) (lf 3318163) (lf 918828888695078956))) (node (node (node (lf 352267) (lf 981896874993221704) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 7674728336952530599984) (lf 3959873587) (lf 3959873587)) (lf 131407411765419) (lf 981879282806915083)) (node (node (lf 10134659219) (lf 6493929528659879837704) (lf 10134659219) (lf 10134659219)) (lf 860289795624386718) (lf 14093884496544902529086) (lf 85769423487004)) (node (node (lf 6375596059) (lf 7305604284502109274124) (lf 6375596059) (lf 6375596059)) (lf 12249124496039062568972) (lf 3522861) (lf 5637734440)) (node (node (lf 2751766537) (lf 7010483408616565243930) (lf 2751766537) (lf 2751766537)) (lf 12765696389844702937114) (lf 3359083) (lf 837768491569725492))))) (node (node (node (node (node (lf 286725) (lf 98961684234292) (lf 286725) (lf 286725)) (node (lf 32438613270563) (lf 7674593216869081333786) (lf 32438613270563) (lf 32438613270563)) (lf 120410684874907) (lf 3244399)) (node (node (lf 1663115) (lf 1144026463994478664) (lf 1663115) (lf 1663115)) (node (lf 12148170915) (lf 7674737351848366751806) (lf 12148170915) (lf 12148170915)) (lf 129207784521898) (lf 837768490630152203)) (node (node (lf 12013756563) (lf 5903651732698609958920) (lf 12013756563) (lf 12013756563)) (lf 9371806279240076607646) (lf 17114579134) (lf 774704905331245084)) (node (node (lf 10805829783) (lf 6125039685380314759180) (lf 10805829783) (lf 10805829783)) (lf 936861435992506508) (lf 3522869) (lf 112155823800360))) (node (node (node (lf 1204363) (lf 98963563511860) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786292748) (lf 6493992592248802672672) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 140202699612319) (lf 3219847)) (node (node (lf 647215) (lf 128649974808648) (lf 647215) (lf 647215)) (lf 4228309015) (lf 13503584177088541343790) (lf 981884780365135883)) (node (node (lf 12282224791) (lf 7010510420318724866056) (lf 12282224791) (lf 12282224791)) (lf 15235342531) (lf 3244301) (lf 85769423749148)) (node (node (lf 88521290514576) (lf 8191210129628363997196) (lf 88521290514576) (lf 88521290514576)) (lf 14027448519) (lf 3293511) (lf 139646433230888))) (node (node (node (lf 9463472261) (lf 1144014369366638646) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 7674737335355692335136) (lf 7449600047) (lf 7449600047)) (lf 1859779) (lf 810733698323546123)) (node (node (lf 7600842271574581133446) (lf 128650377510996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1531963) (lf 974899) (lf 9060515912)) (node (node (lf 85232590831888008332066826) (lf 7674701293364533772296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1630279) (lf 3277083) (lf 94564711235624)) (node (node (lf 29140078370853) (lf 7305631310497920057364) (lf 29140078370853) (lf 29140078370853)) (lf 62128917192721) (lf 3473749) (lf 837764095133827116))) (node (node (node (lf 1630343) (lf 102261024522298) (lf 1630343) (lf 1630343)) (node (lf 7583703081) (lf 8781505954281794551846) (lf 7583703081) (lf 7583703081)) (lf 130857051930790) (lf 9060384808)) (node (node (lf 10805715081) (lf 855775196517744678) (lf 10805715081) (lf 10805715081)) (lf 1564735) (lf 8523800631) (lf 128650377510923)) (node (node (lf 88521223397517) (lf 7674512144379207122956) (lf 88521223397517) (lf 88521223397517)) (lf 120410282221763) (lf 3408169) (lf 100062269456424)) (node (node (lf 12282290339) (lf 7674701301061115166742) (lf 12282290339) (lf 12282290339)) (lf 46734814781461) (lf 3473761) (lf 94564711661612)))) (node (node (node (node (lf 548875) (lf 1053941275965325364) (lf 548875) (lf 548875)) (node (lf 90068884532267569981440010) (lf 7674611231267590848538) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 120410617757850) (lf 3342703)) (node (node (lf 81000833945388945089052676) (lf 128649974677576) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 8191291225207982391364) (lf 12282388627) (lf 12282388627)) (lf 7315742797) (lf 918833285130780683)) (node (node (lf 46732801122323) (lf 7010483398720960593928) (lf 46732801122323) (lf 46732801122323)) (lf 401441) (lf 3252619) (lf 810733702350274588)) (node (node (lf 12819095707) (lf 7305631306099873546252) (lf 12819095707) (lf 12819095707)) (lf 1695823) (lf 3391803) (lf 119852807913512))) (node (node (node (lf 1597587) (lf 837769591886659638) (lf 1597587) (lf 1597587)) (node (lf 11611185293) (lf 7010528447911373914144) (lf 11611185293) (lf 11611185293)) (lf 1144036915530023070) (lf 3441021)) (node (node (lf 1302673) (lf 1144042956669141064) (lf 1302673) (lf 1302673)) (lf 105015642841255) (lf 140203773485231) (lf 100062269456395)) (node (node (lf 10805764233) (lf 7674593206973476683784) (lf 10805764233) (lf 10805764233)) (lf 46734143692867) (lf 3244303) (lf 85768618541084)) (node (node (lf 6644080675) (lf 7010438369321756573716) (lf 6644080675) (lf 6644080675)) (lf 14966972619) (lf 3195211) (lf 128650377510952))) (node (node (node (lf 10000375941) (lf 1144014369366736950) (lf 10000375941) (lf 10000375941)) (node (lf 16040468655) (lf 6494019617145101828134) (lf 16040468655) (lf 16040468655)) (lf 13134604257418382426180) (lf 85767544340491)) (node (node (lf 3288473613) (lf 139646433263712) (lf 3288473613) (lf 3288473613)) (lf 11585104751532957843482) (lf 811091) (lf 7516782599)) (node (node (lf 6862900449933387776138) (lf 8191291192222633558024) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 40136939708425) (lf 3473693) (lf 98960878764072)) (node (node (lf 88253503491431971867082756) (lf 7010456384819777716246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14027440332) (lf 3424599) (lf 94563637723180))) (node (node (node (lf 79791760605864921497911300) (lf 1144016568389992506) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318457409680) (lf 8191291208715307974694) (lf 97318457409680) (lf 97318457409680)) (lf 61030076604459) (lf 128651921014824)) (node (node (lf 14027071633) (lf 999903578733396030) (lf 14027071633) (lf 14027071633)) (lf 8523341883) (lf 1007707) (lf 837755296490520604)) (node (node (lf 1302559) (lf 5903651734897633214476) (lf 1302559) (lf 1302559)) (lf 8634058123378647646346) (lf 3244331) (lf 102260219002920)) (node (node (lf 2751782949) (lf 7674728322658879438870) (lf 2751782949) (lf 2751782949)) (lf 6375923735) (lf 3309923) (lf 1053936878321745964)))) (node (node (node (node (lf 1106053) (lf 98962758074420) (lf 1106053) (lf 1106053)) (node (lf 8633913990596238000266) (lf 7453277323980437848090) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 69825498701915) (lf 3457393)) (node (node (lf 7527046280383705464964) (lf 119853479051336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 11363716796102272647188) (lf 7584194605) (lf 98965106982964)) (node (node (lf 12147925139) (lf 6125057697579801018376) (lf 12147925139) (lf 12147925139)) (lf 5033730115) (lf 3482023) (lf 837755297430192156)) (node (node (lf 14966841503) (lf 7010528436916257636364) (lf 14966841503) (lf 14966841503)) (lf 7449747535) (lf 3350935) (lf 139646433132584))) (node (node (node (lf 872488965) (lf 100062001168438) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 7674638256163890004000) (lf 3288719399) (lf 3288719399)) (lf 193520556818512) (lf 3359103)) (node (node (lf 1433739) (lf 112157703045196) (lf 1433739) (lf 1433739)) (lf 104465887019174) (lf 62129856716849) (lf 981886979388424203)) (node (node (lf 1220745) (lf 7231916385199915925512) (lf 1220745) (lf 1220745)) (lf 55531042054213) (lf 3227925) (lf 1053928081826021404)) (node (node (lf 12013838499) (lf 7231817312605183361044) (lf 12013838499) (lf 12013838499)) (lf 16040845519) (lf 3457357) (lf 810742497369554988))) (node (node (node (lf 13221798021) (lf 918836583665827898) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 7231916401692590342182) (lf 12819226791) (lf 12819226791)) (lf 1958115) (lf 1144000075715018763)) (node (node (lf 5435957257) (lf 1071933684980760588) (lf 5435957257) (lf 5435957257)) (lf 105015911211163) (lf 1859795) (lf 119852807913483)) (node (node (lf 18143888236565) (lf 6051198665889813790732) (lf 18143888236565) (lf 18143888236565)) (lf 1477224663142137864) (lf 3326241) (lf 98962757812264)) (node (node (lf 98967120789636) (lf 7674593214670058078230) (lf 98967120789636) (lf 98967120789636)) (lf 14027423888) (lf 3490139) (lf 1053936877918814252))) (node (node (node (lf 1138699) (lf 1053944574903140410) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 7674701315354766327856) (lf 1466419) (lf 1466419)) (lf 109412288167125515646877738) (lf 139646432772107)) (node (node (lf 1543675923) (lf 5903588682303826657288) (lf 1543675923) (lf 1543675923)) (lf 140200551866551) (lf 2089087) (lf 85768349745180)) (node (node (lf 6375612447) (lf 6493947545257412608012) (lf 6375612447) (lf 6375612447)) (lf 44535388921869) (lf 3391789) (lf 102262098051112)) (node (node (lf 2751782921) (lf 6125039693076896153626) (lf 2751782921) (lf 2751782921)) (lf 52232909840411) (lf 3457381) (lf 819754094670823476)))) (node (node (node (node (lf 1597573) (lf 98962758172724) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 7453340374375221149722) (lf 26941055131661) (lf 26941055131661)) (lf 8523604047) (lf 3424627)) (node (node (lf 253963) (lf 6711672904) (lf 253963) (lf 253963)) (lf 1499191) (lf 1957999) (lf 1144013269854748683)) (node (node (lf 2080563219) (lf 7674584199774221926408) (lf 2080563219) (lf 2080563219)) (lf 14161584323) (lf 3293449) (lf 981870486714122268)) (node (node (lf 2214830097) (lf 7674638245168773726220) (lf 2214830097) (lf 2214830097)) (lf 6375989319) (lf 3227973) (lf 1144034160575987752))) (node (node (node (lf 1409392645) (lf 918834387058524214) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 8191210140623480274976) (lf 4228243499) (lf 4228243499)) (lf 1859683) (lf 3473791)) (node (node (lf 1695879) (lf 7516979284) (lf 1695879) (lf 1695879)) (lf 450613) (lf 13577312605488510795824) (lf 1144016568389681163)) (node (node (lf 50031738724379) (lf 8191147077034557440008) (lf 50031738724379) (lf 50031738724379)) (lf 13691822274) (lf 3293463) (lf 94562832187432)) (node (node (lf 15235080355) (lf 6125039689778361270292) (lf 15235080355) (lf 15235080355)) (lf 53331750395977) (lf 3342673) (lf 9371756731943835041836))) (node (node (node (lf 581639) (lf 102261292859450) (lf 581639) (lf 581639)) (node (lf 3288703017) (lf 7305766428382346068006) (lf 3288703017) (lf 3288703017)) (lf 1958055) (lf 100064618266664)) (node (node (lf 9731940489) (lf 765696606900404250) (lf 9731940489) (lf 9731940489)) (lf 1532061) (lf 958565) (lf 128649974775819)) (node (node (lf 1279039888305635348) (lf 7010429357724455305228) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 99740291179273090748661770) (lf 3227943) (lf 100060390408232)) (node (node (lf 10846892702916925472774) (lf 7231916392896497319958) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 745555) (lf 3342687) (lf 918828889500385324))) (node (node (node (lf 614411) (lf 112156629106760) (lf 614411) (lf 614411)) (node (lf 3959840803) (lf 7674737344151785357360) (lf 3959840803) (lf 3959840803)) (lf 129207851638955) (lf 94564442800139)) (node (node (lf 10403094675) (lf 7010438362724686807048) (lf 10403094675) (lf 10403094675)) (lf 1144019321196298414) (lf 14093884496544902398014) (lf 1144000075715117084)) (node (node (lf 4228112407) (lf 7453178237092054122508) (lf 4228112407) (lf 4228112407)) (lf 12249124497688531337228) (lf 3211569) (lf 6443040808)) (node (node (lf 3288670217) (lf 7231844337501482516506) (lf 3288670217) (lf 3288670217)) (lf 12765696388194831515674) (lf 3441003) (lf 837768492375031860))))) (node (node (node (node (node (lf 548869) (lf 981883680853655604) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 6494019610548032061466) (lf 58827831877675) (lf 58827831877675)) (lf 122060489244874) (lf 3260783)) (node (node (lf 1155085) (lf 119852807913544) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 8191246185913173721150) (lf 12148170899) (lf 12148170899)) (lf 1071985919098699946) (lf 98960878764039)) (node (node (lf 14161240211) (lf 6051252706886319079432) (lf 14161240211) (lf 14161240211)) (lf 516145) (lf 140203706269886) (lf 810733699665920028)) (node (node (lf 12819112095) (lf 6493974566855176880140) (lf 12819112095) (lf 12819112095)) (lf 114362968260748) (lf 3178809) (lf 112156629106728))) (node (node (node (lf 1335435) (lf 1144013269855141940) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786243596) (lf 7674584212968361459744) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 139652943790286) (lf 3375485)) (node (node (lf 81605370723245044590002182) (lf 7517012040) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 3691307031) (lf 13503584176538449985582) (lf 100064618610742)) (node (node (lf 100615985488019) (lf 7231871349203642138632) (lf 100615985488019) (lf 100615985488019)) (lf 14161633475) (lf 3260685) (lf 1144000075715379228)) (node (node (lf 1335331) (lf 8191291194421656813580) (lf 1335331) (lf 1335331)) (lf 14966989007) (lf 3342663) (lf 128649974808616))) (node (node (node (lf 10000343173) (lf 9371927874227233570870) (lf 10000343173) (lf 10000343173)) (node (lf 11879702699) (lf 6494001601647080685604) (lf 11879702699) (lf 11879702699)) (lf 1859747) (lf 819740897712504843)) (node (node (lf 1187857) (lf 139646433362004) (lf 1187857) (lf 1187857)) (lf 34638576050203) (lf 1007715) (lf 9328951368)) (node (node (lf 85232590957989897410068490) (lf 8191210127429340741640) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 12027628456416746422278) (lf 3293467) (lf 1053936877918584872)) (node (node (lf 55528357437477) (lf 7674566191972782178324) (lf 55528357437477) (lf 55528357437477)) (lf 101553310987325458780586000) (lf 3490133) (lf 837764095402262572))) (node (node (node (lf 1122313) (lf 102262098264122) (lf 1122313) (lf 1122313)) (node (lf 91882494582086001678942224) (lf 7305793449980110340134) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1925227) (lf 9060483112)) (node (node (lf 11879456905) (lf 855775196920397862) (lf 11879456905) (lf 11879456905)) (lf 4228341815) (lf 974903) (lf 139646433361931)) (node (node (lf 10805813403) (lf 8191020978444014092300) (lf 10805813403) (lf 10805813403)) (lf 129207314784459) (lf 3506473) (lf 100063074762792)) (node (node (lf 12282355879) (lf 8191210135125922136086) (lf 12282355879) (lf 12282355879)) (lf 1531287650685304900) (lf 3490145) (lf 94565516967980)))) (node (node (node (node (lf 286739) (lf 98963563282484) (lf 286739) (lf 286739)) (node (lf 6862972516324592599178) (lf 8191120065332397817882) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 999919527894007962) (lf 3375473)) (node (node (lf 81000834017446539126980612) (lf 7516880968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6863008549520194945170) (lf 8191291226307494019142) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7315742765) (lf 98965106884660)) (node (node (lf 46731190509573) (lf 7231844327605877866504) (lf 46731190509573) (lf 46731190509573)) (lf 175926021586976) (lf 3260675) (lf 6863008536317934354460)) (node (node (lf 14966579355) (lf 7674566187574735667212) (lf 14966579355) (lf 14966579355)) (lf 5436465227) (lf 3473723) (lf 6443139112))) (node (node (node (lf 1597603) (lf 837769592691966006) (lf 1597603) (lf 1597603)) (node (lf 792728653582860428) (lf 7010555469509138186272) (lf 792728653582860428) (lf 792728653582860428)) (lf 139652943691934) (lf 3473789)) (node (node (lf 1433745) (lf 112156629172300) (lf 1433745) (lf 1433745)) (lf 105015642841239) (lf 17114718415) (lf 100064618741814)) (node (node (lf 1319063) (lf 8781397851398063046664) (lf 1319063) (lf 1319063)) (lf 55531042021443) (lf 3260687) (lf 85769423847452)) (node (node (lf 2886000675) (lf 6051225691885624573972) (lf 2886000675) (lf 2886000675)) (lf 16040714443) (lf 3244363) (lf 139646433361960))) (node (node (node (lf 11074117765) (lf 100063075139638) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 7010528451209908797478) (lf 11745452199) (lf 11745452199)) (lf 13134604257418382426148) (lf 981870486713761803)) (node (node (lf 5435957261) (lf 128650377511012) (lf 5435957261) (lf 5435957261)) (lf 11585104749883086422042) (lf 811059) (lf 9060614216)) (node (node (lf 8043618172539944263818) (lf 5534689831825006821388) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 44535120453641) (lf 3490077) (lf 98961684070440)) (node (node (lf 810742502000967812) (lf 7010483406417541988374) (lf 810742502000967812) (lf 810742502000967812)) (lf 114912791199888) (lf 3490135) (lf 981879282807144492))) (node (node (node (lf 9740205152083120300038) (lf 1053944574500438074) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318457409680) (lf 7674701312056231444522) (lf 97318457409680) (lf 97318457409680)) (lf 109412288176133265261609034) (lf 128652189450280)) (node (node (lf 14027202705) (lf 936856482887630916) (lf 14027202705) (lf 14027202705)) (lf 8523341879) (lf 1007675) (lf 85766739132444)) (node (node (lf 2214846491) (lf 6051225687487578062860) (lf 2214846491) (lf 2214846491)) (lf 8634058124478159274122) (lf 3260715) (lf 102261024309288)) (node (node (lf 22542605918217) (lf 7674737329858134196246) (lf 22542605918217) (lf 22542605918217)) (lf 1540295950055653446) (lf 3375461) (lf 1144008871808729132)))) (node (node (node (node (lf 1138821) (lf 1053941275965423668) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 7674638252865355120666) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 8523620447) (lf 3482023)) (node (node (lf 139275) (lf 1053962166686400584) (lf 139275) (lf 139275)) (lf 99517816152213) (lf 7315693645) (lf 98965107015732)) (node (node (lf 12147990677) (lf 6493992579054663139336) (lf 12147990677) (lf 12147990677)) (lf 5033746499) (lf 3178761) (lf 9371783744745506291740)) (node (node (lf 1318945) (lf 7453250294686092181516) (lf 1318945) (lf 1318945)) (lf 5302214727) (lf 3408193) (lf 119853210615848))) (node (node (node (lf 1409359877) (lf 100062269603894) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 8191147090228696973344) (lf 4228259887) (lf 4228259887)) (lf 193520556818464) (lf 3383707)) (node (node (lf 1695883) (lf 1053954470507790412) (lf 1695883) (lf 1695883)) (lf 104465887019158) (lf 62129722499121) (lf 102261292744715)) (node (node (lf 1319049) (lf 7305703361494888349704) (lf 1319049) (lf 1319049)) (lf 55531042086981) (lf 3162391) (lf 85769423978524)) (node (node (lf 15235063971) (lf 7305604288900155785236) (lf 15235063971) (lf 15235063971)) (lf 1712209) (lf 3490125) (lf 810742497637990444))) (node (node (node (lf 73735) (lf 102260219117626) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 7305703377987562766374) (lf 16040452263) (lf 16040452263)) (lf 1859783) (lf 94560953106443)) (node (node (lf 3288604689) (lf 1071933685383413772) (lf 3288604689) (lf 3288604689)) (lf 855786745484361882) (lf 1859763) (lf 139646433132555)) (node (node (lf 18143888236557) (lf 6124985642184786214924) (lf 18143888236557) (lf 18143888236557)) (lf 1663051) (lf 3309861) (lf 98963563118632)) (node (node (lf 98967590576260) (lf 8191102048734865047574) (lf 98967590576260) (lf 98967590576260)) (lf 1728595) (lf 3539291) (lf 94565516771372))) (node (node (node (lf 106507) (lf 9371999934020294885434) (lf 106507) (lf 106507)) (node (lf 3691421747) (lf 8191210149419573297200) (lf 3691421747) (lf 3691421747)) (lf 131407411962059) (lf 819749693805658123)) (node (node (lf 1812111379) (lf 5682263782215928414216) (lf 1812111379) (lf 1812111379)) (lf 140200551833775) (lf 69826438225983) (lf 85768618180636)) (node (node (lf 2080595991) (lf 7010456379322219577356) (lf 2080595991) (lf 2080595991)) (lf 44535388872717) (lf 3457325) (lf 1144016568389681192)) (node (node (lf 3288670245) (lf 6272613645666841002010) (lf 3288670245) (lf 3288670245)) (lf 12765696389844703002698) (lf 3506533) (lf 819754094939258932)))) (node (node (node (node (lf 1204359) (lf 1053941275965521972) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 8191291202118238208026) (lf 59926672416805) (lf 59926672416805)) (lf 8523603999) (lf 3252619)) (node (node (lf 647179) (lf 128649974775880) (lf 647179) (lf 647179)) (lf 3691405351) (lf 69826572574827) (lf 837769590141796363)) (node (node (lf 3691241495) (lf 8191093033839028895752) (lf 3691241495) (lf 3691241495)) (lf 15235326147) (lf 3326217) (lf 85768350007324)) (node (node (lf 53328528777233) (lf 8191147079233580695564) (lf 53328528777233) (lf 53328528777233)) (lf 7449731143) (lf 3162439) (lf 6711672872))) (node (node (node (lf 2483134469) (lf 100062001266742) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 8781505950983259668512) (lf 7449468971) (lf 7449468971)) (lf 7181475939) (lf 3506559)) (node (node (lf 1433759) (lf 139646433230932) (lf 1433759) (lf 1433759)) (lf 450601) (lf 1657386792661942320) (lf 6443040775)) (node (node (lf 50031738740763) (lf 8781442887394336833544) (lf 50031738740763) (lf 50031738740763)) (lf 112163408068740) (lf 3326231) (lf 94563637493800)) (node (node (lf 12013887651) (lf 6493974571253223391252) (lf 12013887651) (lf 12013887651)) (lf 62127843418185) (lf 3375445) (lf 819749697698054188))) (node (node (node (lf 1122439) (lf 1053944574500208698) (lf 1122439) (lf 1122439)) (node (lf 62125695672361) (lf 7453340380972290916390) (lf 62125695672361) (lf 62125695672361)) (lf 1630375) (lf 100059182333963)) (node (node (lf 10805715085) (lf 792721503199559712) (lf 10805715085) (lf 10805715085)) (lf 1482925) (lf 958549) (lf 7516979211)) (node (node (lf 1279039888305635340) (lf 7231790286609372577804) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 99740291233317385855918090) (lf 3260711) (lf 100061195714600)) (node (node (lf 10846928731713944436742) (lf 7305703369191469744150) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 14698569923) (lf 3375457) (lf 94564443127852))) (node (node (node (lf 1155211) (lf 112156897542216) (lf 1155211) (lf 1155211)) (node (lf 3959840787) (lf 7305793463174249873470) (lf 3959840787) (lf 3959840787)) (lf 130857656139978) (lf 94565516541963)) (node (node (lf 10403111059) (lf 7231799291609604079624) (lf 10403111059) (lf 10403111059)) (lf 1144019321196298398) (lf 140203773386943) (lf 774704902646890524)) (node (node (lf 6375596055) (lf 7674539165976971395084) (lf 6375596055) (lf 6375596055)) (lf 114912724082885) (lf 3309873) (lf 6711476264)) (node (node (lf 10920688686960707141640) (lf 7305631313796454940698) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 122610245066955) (lf 3457387) (lf 837768493448773684))))))
set_option maxRecDepth 524288 in
private def p17278 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11d6275847488e313ac238446f89d611ba1fdc4ed07f50fde27683f688a31374228414380f2050a0edc05b03b5082e03d820a828b01e40a2414780f2051a1a3c05d068d022e03b808a86bb01f41ae41df80b6077a0f1c05b03c5077602d81dc83c3016c0f0412180b204821adc07d06b50d7e03e835e811b01dc046429589c20a521f5c4df07d50fa626f83e8841b01ec106436180fa0d8227cc4e909f10b2627782c887fb13b41fe43f989da0fe2167c4ef059d0b3627782cc859713bc16543e789be0f9a27dc4e909f5114e26e8452889b1374226444f89ba113a2ffc6210c39173631085cc8be718842f945e98c56189a2bac62b0ae9152e315854a8a6b187c29a45298c4614a22d5c6230c05166e31185aa8b33166c2cc45938b36164a2c2c59b0b0915ee2cd857a8aa3166c2a845e78bd2179a2eac5e90ba9173e2f485ce8b8f17a42e345b78bd216da2a7c5e90a9d17ee30b85fe8b6b185c2da45f58c2e17d2269c63709a5177631b85fa8b2b165430645db8b2a17722dec5950b7911062ed84408c13176c30545578bb6155a2ecc6090bb1162630485888a17189428544f38c6613ca314c63109e5189e31484f28c37189c27945ed8c5e13ca287c62d09e5134e30d84d2888317b422040138a1e004a285c50b00252b9602d8ae495eb03e402c8af4968705bc5a14b0b80c62c2a27ec4e909f92b2e0418aca9593020c564422b810608aa553c065154d2af60768ab486d302141b4409580fe02520f4c06303d10dae042836a86db02141b642178106085a107c083041d084604182108427020c1094a9d81062a7210ac083042904a60308128812701fc049414d810205321a4c06506910c861908abc968b03a45814afd84b22bf25a1c07901ee05540a145778c2e15da2c5c0d30b1508b606f807f045a024a587c17900b60aac5874b3f83e62cfa5a0c0ed07a12cfe0698560927307c449c4b3d854e158249cc1f51271274e15182a513a516ce2ca85b2967703d40904b39805a00641a04aaf80922aba59bc1b103a52a7e0418a9e8a5f0ec423240a78a5e029a59ac0ef074a0312599c0ef0a270e9c062408f8a26023a387c2ef0e1d2cc625a83c8965f167c28b451180ae01f42888b1e965b0c5c58d45598ab2029a572c23b15c92cae0778b288b5b18942d64b298106091c062436f810a0dba593c06304920312592c2ab0ac12c8e01a808e963f0e3c02b8317163d2c8602b8b1f869e0d1a58ec5b9079114ce29980a6963711b41b045298a52029a573cae703b91d6e176875a9633015c0f7803900d12c5e06881f3046a1582577c0ad017e09c22b0c057160a176c2b081db001e00145774b0580ae147429e8b048ab315640f04269843209a258acaff0a852bc600980a715e2142a2b8c5db0ae1167630f859c8b4f16542d345138a26029a295c52b014d2c4e0568268962314642924b0f81f20482104c2c704112b7e0318ade961b01ec104458d8c7218ac2c64b0b849207a256fc24915bd174e31c862b0ba514c629880a6960f173c2f4863e8b8318ac2e044fd89c6105c27e4afd875203122b4c6230ad12a860d781e28abb187c2ae45198c3e14622c5c05b03e62a822bec6370b1515ae2b5857d04cd2a8601b80688a471894291463589fa13cc550863495f318942b5455995fa1572290c05b160d144e29486230a4114462d380a70a2614ca284c5590ac2142428885170b4a2be2296c52d014d2be657c806c9613029c1a3852d0b47187c2d14b07835e077229cc059006a0324571450d80b2034c0fe80a70a5214b4284850d0a2e14e4582c06900060482581c049155915f6312857c960302141d180c495f72bec0534aff8c3e14e257ec61f0a592bee2978ac3024115fe288857e95f3001c1a345378c4614da57bc05900720344571c069014e2b8c28b45458c121512575caeb0ab12bd60bb812095e7188c2ac45418c4a15022cfc6230b3d2bc6312852a829f02040a7453b8a7618242af4aef824201a4576c53715d7188c28b41d78106075a55dc08515752ba6288856095cf158405385110a61075e128821283a3074400d81d695cb06bc0ed4ae38c4614a2570c06304aa2b7e0d881e88c2b12ec28ac5150c292aae0258aaa85ff0edc1c141518102054217ec2ff017e0bf20dec1bb037a136a0aec13d02b91606315858095ab030c217443989e610e456a862895bb0b043db4adb886e137c1ec85e30b860fa256cc2650fd52b5e2e08ad58c561782569c4e909f9187630e84d28b8718842e145d18ba218dc2a44ad18baa17a42c84acf8c6e1742566c0eb04d12b2e0e0825304212b26128820e87ab0d9c1c143cd879a02c41ea4ac789be0f641f3422b836608ac1074aa986422aa2562c08507560c841b74ac38c1214ea560c45709b52afe26e8453036f13cc2f986210c5906d60da81b709b52af603283ab06912aee1d6836e95730ed40624ab7831210a255ac3a707a52ace1388ab1817e0692557c05f01ce01ca556c05f00e52aa604283ab06d110ae042831b1551109e21580c1084d2aae02f80e900e52aa61bf83a306d12a9e1d28348954b13b41ac848d15470fdc27985d1154318dc3134a9f84a6084a54ec1b9041d17c631585f0953713b41ac83fc953318dc31a4a97892a098c2604a9589de09ec17382c8952713b420983dd07ed2a4613184950445) (ReplayFast.packedGroup 6 0xf9a597c5c1151f178421d4523807a148a47cc1a911f12a365d1843a94830fcc21449ff85a208aa4c6c29d04e525ee1f184da92231354240452382b6148a487c90f12260d2c48849038696240a4a5c2ab0c1924160d7862c8a4308ec290408f83de2d5a01fc03f011d23e60f58b1691ef29041a78a4291eb10fc245844e91e716b42ad46af84822c92268c4d113fe05644c644d182b605544bd44c589a213141f746ab8a6e0482350c36708fd1a6634c88f911e2055c47b46998d3223d40ac89048d33056c0aa88f2817b1aac4a586a1017a0b0434c86a707861aba34cc6a1017a253434a83c30d31252e15f86ab817a1a8c33346a192961aac350494b929a252a536c011000a2cba4f8c1f514cd1a8e33183c30ce119761898b64817b1a8c05e80bb017202ac0318061085e27c41e9865d05760ae414483008c5f2b4c317863e929b018c030828105711a8e3518bdb00c629b402f894d03ea01945478023002a198c1a6834115191a8e05e80ab07a61a8a4f2c1d505be074a351c06500c601844f286a30cba0ae426b846497bb2e1c5bc494b8cc60b0434446a380ca018c02f8023002a1a8c535892d17ba1aae15f86628d470194030805f00460054153890313de07d41a089ed069a198a32ec05f0046005435086a317be1974355834103ea0cd44a549e580c6018427f82bb13ca2f7c4f280bb0156017c32e81f103ea09c449d4bdf8d420194031805f00460054535892d17bb0d341a08a6893cb018c4f282a5054e29824f2c06300c2275415189e493e3018c0308bdb14da0a9c4f84bdb817a02ac1e94bd9803607a258bc2350c59142628481dc8423085c16d82108b7706a42d7c24303b9167658b85ba86770e3c1b9835b067616742d74bd786360da25eac40102a12f4e0de81e897a30fd40a340f582fa03d45b04bcf8652136a5e6c40315512f2e11d81e2979317b42fd846e8bab16442ea83f8978f17440af4bc5866a2f0e21f844c970f124419a8b8687cb13341f2845094cb0d9c1c4437d8bda16d41be46138be6184a52dc46d14b527a64f482a714c92f064f382a714c52efe5d18436977b2a6427d4bbb8b8e0f9a5dcc49d09f5160e22785f50b052ede4dd815712a900d601a806888ab115426d4bb38bda145425c4b238bf6163a30ac6150bd912f62f68515097926262778b2292ef25dc5d989c102b226224bbc97713f518ee0ad815512fd17fe2ff863a976b2dfc1f349b38be217a4263844e92ef26cc0ad8976976705540ab895c97632bb40904baf8f221e14199877a9647123c1038b22837f06fc0e084da839b07bc0d481cc975b063416a814c9757061c0624ba9848e08a45d3c1b3041d174e02a8b4a86eb0dd41b9895e8a4f174c1fc40df81da037c4b2408d8a8a149c0464ba584960bea5d1c5e70c512e86041825101892e7e07a80f912a12e7610e81af16192e6e02a80309733111426d4b97816202bc27f84b0972b08cc0d5821b04152e4e00d8aac9723062c07f812884e7063416a825105f509ae13980af04d52e3e1ec83e88bfb0f642fe4b8d882e13f421b85e70c7d17f627e83e90b8618ea07ec0fd0299152e2a585e0868717cc2fe433d867a00741a14b8b87020f325c4c5ed0a2a130204ac0e301292dbe2458b6e970f17042f8844d099a0f9a239c48908e52e1617682cc88eb17b42fd847497070a0414d4b8187d22dfe2e3862888e7127c2394b7d86ce101a5bdc5c1082e2de62f0843487f710541fd42cf89a20b3a5bbc25106010de6249837896eb098c1124161822205825b9c2590a090e0e195838296e309e41674b6f80fa01ec5b74a5f80f201dc4f1c1a102bd274e4f189d3054e297a5b7c43f08e92db61ed83fc8017016c2d285a315d214b400581dc965f0d1c597806c96d70ec40c1840108512da60c480ed0a252d9e221847e96cb00ec1a68347165e01aa4f1c9d313c52d8e0c580ff02992d86152812096bf0414141814c96bb039c5adc04b155915b60be82ab024115ae06981f3047606bc2b64325843606ac2b54323864a0c8c26d4b5983ea2b925abc1a916322bac0ed4b5581de09c21bbc03506a20ddc0358b11011912ae255850096a70a9c0904b51802e2ab231ac23b035e01ec02d852d0a6215742b886348b1316241614b4f832a0bea0a1c2c702f2050a5a6c24b032a2cca55cc19515712bf62ca856281f703ec09445538322018457e452383460234291855296970c741a04b2396460b225a4c3b116412ae612c8ab88117022c08985350a492d1e1d8834896770a9c57a4b3584f20b22596c37701192c8e2be861a96430c641a44b1d836a074a58dc52916392bde57b82fa8adb087401a856c8c6b076c31a820c962f14640364af784b21402573c313068d2ace2cc84f28ad708cc2b5820a954313fc12c83028c6f2b3c1fb40dd81ba2ab231ac29d063f0b1417d431d863e0c7426d463380d22bb457a456d841615b428c80688c6318a4317c5e7086908b6027816b0459023e03b808e8c5b016c573455980b61562315c4e90c6914461cb85108a130174284462782e22bda29cc0770a71082603d82088c4b01f458d462380fa2cb2310c05d1541187e0758ab28c3b05c459d407380ca01ca30bc065166918360b88b168c170e44590460380ee2c8a036c05700d901a602b806880d7015c035406f80ae01ba239c4eb08e5)) (q (ReplayFast.packedGroup 6 0x9943f045ef87b2138c27e84170fd110fe1ed843f066e2d941ac85ee92e3056c0aa897093fb0e7c284498b89be17a24bcc97902b205544c5497992f2056c4fe49b7936e25824d8c9b112ad26f64da8157138526de4e28157136d26c64d8815713791b2e23686ca991300e46444c8f807201aa646c1bf041d2f5e1d68bd6991706fc56449cd82e62732644c1f900d1321e24a84910fa53216081812897ef09ec1654bdb831e05324b9c07b00f225ca4ebc2a713ad2d6607483d3008a0f341d18388966306e412781e895a7039c12482708017002c1a3800d002218b2545c3a1094d27c6209843693c70e3c1e446a389aa1024206832918a917fe2ff8ad28d2f09ec4f182e70a9215f4165468f80aa0c6a344c23517ed19960c1814c8cb3036c5984013862a010c00941cf839e0b645644513836207a21a9c2a716b1008e074805f032a144a00ac023002a0b04331401580460d4c16080bd0cce2f6c00a86a30cb20cd4335465980ca018402f88ff07da2a2a1a9c2c10cc9008e32c80bd17b61a2434780150d2e0d4c56385c10b510056011801506810d4e032806300c2017c34b88ff07da27c41a94697866a1a5a641c491187f0f6461f4c81882e02f252ec2790595275e1528a5c8d2b0a9415189d68ccf1a5433346a78b822b1a34ac2c1057e1a544a686a6967f0a9c59f446f891611ba5e1c48b178521de274887695f7016457d4c7f86a200ec03549b389ba26ca5b9cb730a0131f6131830e896302fc06084b098f7120454e846498db31b409c4631882e18c25ccc281173121de27784eb10ed3096612820e8637021418d4c6b848e09342404b13817e2c4a067c041019d0c6e18d8030841711b41054a7d864e0da253dc0ad18d524ee49d8a7b069a29f263cc28b09b531de3b482e70eed1d6e177875a98eb2f4409c4c738206136a638c0af015a0c021f5c4df07d531be142828700610a2e145828d006116361768ad30b1a0b32600c2ed18020b3251bca37060e0c3451e4a3794ee0c2451b4c6d830e0c02474c8e917110de61df837893db0cd40db49eb87b60fe247fc9ed11fe0d3c4f5446f887e11ba1fcc3f90c3531ae058843098d30cdc19a887a953713ac54d4be7888a2f9a60bcbbb00612c1e01781d28fd32c1c1f8463783961fa22f7c6370bdd2ef6160879e8c1f2ef4307452789c60f7420d852715a51fa660b87bc891f1fa4244848f09161faa0dbc4eb036d17e62bd85f88c27184c2604c499892140a464c4ed09d623225eec3c317b9319e1d6842898cb0ebc5e7836e98c700bc1f14c2f89ba30ba630cc1f08a5317e058842e98bb1274208850098b7179c21a42ff86ae0bfa25ec26309792dee184862a8c2b098c30a43f9959e0fe230ccb7b158d179e2f3861898b31044172850498af098c25d4c55875a0daa629c3c304be2e22111c25f044531461318b88989f0eb41d78500989b02c42144c4b87862a5a54dc61b159e2a6a61ec4ed1879312624e84ba8fd3312424a84910fd1312646784990fd901360268092988f068421b43f787ba0fda0dbc1b7178531160e581c90e85310e26782949777111c26d4b2d866a2cb42fbcbbb0bed310619b833511010f9e19a83e6987f0cd45da4c3d87b62ed260bc1c90e9513e620b84f88b6f13842db45cf8bce173c2e384e307b2105c60b4bb589be2ed261dc5c3171d30e61608744986f06844f1821d061d2f3e1938bce8b6f072c617408981120dee31485b706f52dfe1d1836a95b7105c56d43eb96fe0faa61ac3d9170130ce19b8ac69863105c5df4c2f89d610fc2458c2d836e113a5e4c4eb087e122c5e44c1398262db2615c3a307a530a6015802d042e030c1b74c1d817e030460e4c2784a206341804c2580560542611c2c10f55308627282ef09f52b465688b6c983f171c2fb4c1d842e00bc1b740ed81da0f4a60dc2c1057a1d9a60cc2411679305e1f383ef069610d260ac0550681304e2e8816098230b043d44c0f85821e9a559cab3061d30360888b8e98170cd45634c0986921192597c11103422cbc5c74c0783422a3223ac4dd08e930160dc824f042d27064df83071381300e0c181a49803163427d447589d6122c21f8474900313bc275880097ff2ffc411848910492ffe248848b10512ff602a833e97a3064c09445238196148a59ec1f516790cee18a833a967f08d459f451181aa14425e2c17b17a12cb62458bc4839b00e40e640cf819e2cb25f5c189085d2f56077826c96c305f45b04377819e0dda104c23d041118961cd86248c470e5c3114621847e1882565c05517d50d6e1c7835a885b063c2164aa1832a2a8230ec0590c3901ce07380728c07032430149ff831e2f5206ec25113fd011602280dc88f311e45654a9d849e2a725b8c07900f62dc25fdc3c108692fe6248844c94db29b40ef4bf781a61422575c1e115d601a25facaed00d52fce26c82b88a1329b42844bcb835207b40ed48b7835e2f2a459cbf3116e124c24888b2916f2fcc4678497116d2fce244848d091622d25f8c0e704e12fbe405888b02221c823bcc337066a1de25eac10717a92fb60d4824103b52fae11481b303a52fa60c780fc97cf111c018435b862a0dcc1ad4be584820a8c2ac4be3820e10140a84be181a201a2216c3ad080610b201bc03701a601a25efc19106052e8e00e834896cb125c2264b5787b6) (ReplayFast.packedGroup 6 0x256c1148bd486eb030405683d28623035c06982f38622254a136c191032a33244a7418381a63222093c18503062bd44a7411d826e2f5a011c023030a254c0c8837480470474136845d12d2253c22f8022823b253c4788127023a253a093c953030e25740c489670306254422e89690742091422380d317d104765fe88f101a2049c0b68cdb023a1294000800300722bec4aa8239047e0dd44ad82f312b11296093811d01a205b4252806900122ec2252c057024e05b4068811d0c662b8c4a88245031a2572158c0c1015a2e8c556426d815a02fc57e412784da253c098812684db0ac41368126856302fc0f4801b015a2ab4093426d88ba117c4b4802392c20a7409b895304da25940118cc112b909b606c8bc112ba0654664412791e2015c0b680ad017e117422f896912c20e7c670894f0322062c0c9818512ba25444b38953048a13dc03c80d10cba14ac298895f15f21824252812703d22cc40d389590412086412f826d12b5049e05c80b303ca07ec158812717362552670c45f19ba337e1f6896099bb259c0ca818906ea254a66dc39f073632d44b04be995de256a5c9c5170a6e2d8208ec29d015a02fc0f48b31036225644aa807b047e2fa408e8b9311e12fa6152895c978305b4122839f07da259c0c78951173e2eee03c8afa95eb2bd44a84627861625722d0c22904d9111e07c807902da0a9457d42f395be0bcc5d441bb9642257a08ec187032a254c5e08966804306e44ac807b036225544a78cdb04aa0fb44b38195034e11744b4839f004206ec4b1811d12ca037c077895312b607e431341bb816206e40dd8447177614462408be8804325544a783ed12ce069c0138021003603141d383ad12ca258c08e850b955a23c208ec31700ba00e458f85110b4204742854cdb837233664ac8cd7847e2ff266ac1fb12a9334e159842c99a303a41f68ccf956a259a011c255125e008a666c1ed03ee255c665cad312b5008e0118cc987da259a663c2a5035207b412081db198b157c2ae8ac30a5a330e0048120998304dc6544cbf854a253a65ecbcb12a932ee22f895698e70c2c4a94b0d856604a40808c7283df06ac11d81ef03b90c7e119821b063e2c3265cc3ed17b132de206843097c32cf44ab4b1788ce085a2cdc05f01ce03121bac30912b90d6e077896501d6254c06380b1015a257c1ba8c7f06a2145c28f859b0b7a0d6c1e383f3086610a44b3406792b607f40cb806701e2031c5f08c89006600144aa8081162e2c944ab4cb380f608f4296442f95e60782096c12d11e2026c052838d15d610bc4b04aeb853a2c841a4895f064600ec158895703ea2baa217c42f12ba04bc6544b2b846a08ec4ad8b2b12b110be092838d073a0e7c4b38969055f13fc217412d825a32cc4b28ca912ba0abc65b8961073e181412c8968996f0c8c5534cb58642258a659c391072a2584657c45b12d132a6184895297370c745cd4b5d96ba32bc6548cad82e20f2a654c0e701b20c5c02e838f00fa0d1c2d1852d046209c264bc3ed07952ff622e896896bb0d2c5ae4bdf826e32a21e5c131129d003600683ca97b304a44a74bd7995e254a302c39d0c0a259a59fc2c5060901b606a806c964b06c44f24419869e0c4609b88f0801b0d3c3058b1f001a258c20c831112cd2bf65ec8aac920b049415b48d386422582200c31516b6257a0dac07b1209020602a816d02ea05cc0b8816f12ce25744a78951074e018404080ff08522e4420082af036a32b2468c1e10ab22bcc0008c9683d707ac0f9895511e2196632c8b4512c9196606d88f11606039465440db81b6090c0f9834f13f918161cb839112c6259404280228b570a741814595967e253a216c30712b90c96592894e86230e4421686050b56168c2dc83470cb20c44008831306e20c944af442d847212d41c884a509ea10b44a8817902ee25744a7825505662f7a192c3ad010a08e425a839117ae3154201846712a22ff40bc816f02ee25544ae8953129e0c944ab81eb09462bf40ee432580c205b425a80db04aa0acc06280e511e207f4192837b96622562006c00d047212d406d839100ba14cc58d859509460c5c18988d111a612341bd437f82760dfc658c13111e12d764af8b5d195f0c344ad437f83220d341a7895f12ca0e9c5e88429003200b4081833f06fe1032656c31d006132ae55781ed12a932a61868952994f0b441718ac88b3b13ac2ce49e390a20b9c439486b85de0bb4418459d89da13bc435437381aa16741b989e297830e8431346958d2a2f02652c44308c9328e17682ef105d2f26082814c976f2114173886896a3006c01783409537123454d49f984f60b9c4c449f3816602a40d249bf89ba2f224ddc9bf136f261c0ac89f8935f2edc4d74983930627cc0ac89ba930b05644c244d189a226da497c0a916a12486490846d125d0a3e017802d051d328601683df193f10345ed8406993b1194190847e9623011409c46039622180a547c3c3170e2a3a64dc403156d31160d481ef03bd1ed63a9881d038e1ed20e2cc450fca07143cf4c999112044438f4c978a2e01a20dbc48b036d325622184809927110c25484809923119464882ad09b517e610388f50bf22a42648c25517a52fa619383ff06dd2d962068be9080d06f60de8255055a07a2309c4a90a01114e24881fb03fa184c22947e98e7e))) (q (q (ReplayFast.packedGroup 6 0x259a091c47709b5002e03c855900160a741bf410180b601e40bd8559014e0a742a28305058a2f1206bc1030202035c560896081af009401180110abe255c22a896903d6256c2cd82b081a311dc16b4011833e25742af895700b603fc4a8807901320094058838d01a2035c0088961024625a42a983b5075e25944b3896302f60c5c29685a30629004606b855f12ae03440088959071a02c402d80ff12a201e404c83b107560ecc4b3896312d205ec1fa85330b66189420082b183ea23c206bc55f12ae03440088959071a067c4ae80ff12a2008c06b896107620eac1d9896712c625a40bd846d0c69035e06b89650abe255c068801112b206bc1c680ff12a201e404c82b112d20ed44b3817b0c590ac60d7838d01fe254404c85af0ac606d42d3817b062a259c18b83ad12c5035e068801112b20e342af895701fe254404c83a712ce05ec0da40d181ae23c4068818a81af03544b2813712a6035c158895a824707ac4ad81f5195623c2008c38d0abe255c07f8951013200440bd816f12ce254c1d883a7026e25844b288f10832111a008c38d0162157c4ab805b01fe254403c8099014e14c429685330a8a2ba42d185b3085625a409183ab074625844b28315002216bc0f5827112b50c563058cb0824703fc4a8807901320e342af895700b6029c2a285330b6610ac29685a3033e2574079802b12c60c5410b82c5178a259c1d88961062e0d1c091837e862b258c4b4838d00f2026402d85330b6614b42d185310c12119c18a83f512ce0ec41d3896112ca0c5c2518347077e0d7218ac38d005a00641b0835f062a0dc419f895e88570e34079802b07660ed41d7896112ce258c1fa8bc5062e10aa0cfc19f08ab040c080845485af10241b74211803e009401180c701aa03141d48964833f03fc4a88179013203cc00f80250056008c4b482d7018e03540628965074a0e9c1d1896112ce258c27b83f5033e181c2d88a8b0c46119c1088958833f03544b283a712ce0e8c4b183f5013615142ec81450842067c0c542d792d203fc4a8817905ca157c4ab805b00f2040c080809901e600b400c802b09b6110c108895905ae06bc163856d0412083410c846d12c615bc05381b50a8a051c0e983f312aa2aec0e389670a0e13dc439456f805a0bce1ca839f05e625922b6c079013203cc2b78af90a8a14ac0a3839f07360fcc4b08ac512c5157e091855e88c3118426d455f805607a2215c36105a30b1458b4099813215b44b440998abe12745b382d1046200ac0f4855f047e256423e823912b609144ae861712c20b4405280a1013203cc14e828d0566136c4a783e108562b4c478442b8cba04844af8ac308562b2c28d896512aa0d3c64746178c2e258c1d58af5805a0d2230bc55f05a20d5c231845908fd157e168856d12d208fc4ac8c05048a157a2b6c45d05a3255c120823b12ba25641688957004608c4120895d0476256412189690056085c2548b768abf0b444ae453f872a0e7c1cd896512c2258c04286168a7705f402c80d50a2e0024294824108ba255a252c30901d6254a1e5c0d500d60d3c22f896084db05f402c80d50002001c00181210a7e2bfc2d3860b12c2118c4b48395048a14b20efc05b01aa07d41518ae50aba32cc0b9817d03bd01ce1d98023049a166c00b8072824f2584136895712c206a42d7855f158615741cf824300b604dc4a9812712ca03540988cad129e14b41538cc2856303bc556801d05620bce55389608563049c136cc9712cd082e4b08cd1129d05d60bf817503bf253c0c5c12f12a505b611f820a824f0e9c07483d28047008c0c588f08047008c093896504da258406083510375008e093896500460e4c66e402385e6254c0b688f1056225740c8894f031a25440118957054e2cec29e830d15d2256c5578955035207b40ef42b185e632a20c5c26d056225820b6c12712ca0354011895702da01e4000800912a2062c0c6894f12ba2fd42b6416d84da2584657812712ca035413689610046255c02d816d0182090c296851918fe06ea179c12712ca0354011895702da04dc0c2818711e2253c60c895c81ab035406c82f284db008c4ab826d129e06444ae8241024e25940c2895301b20f2c478834f0722111e0fa850887970f2c136c12712ca0e44011895702da09b44a980d907da259c0ca818f12ba25445cf824105562eea136c1891991049e09388f1026e254c0118957088e256c11a80d704d9111e05f8b5484db008c4ab8af512ce12942238079001225440c5818d129e257413682ab0a752bd657a8193129d2bd60c78951032a2574011895705562c3c29dc53b15e912961ce84a512c12bd60118957024e23c45a28cbc888f049c4788b4512aa008c4ab805b02da029c2988ac315d22bd4223894e95eb008c4ab819112ba0a8c5e54447824e23c45a289550046255c02d816d04da2e7c0c68cc712b909b6011895702da2d4a093c02312ae049c4ae8191031a253c4a8826d15862cea136c12712ba06544b3818d030e254c068826d12c212944a880790046255c02d816d0a362c644aa8447014d12961d08cae888f008c4ab80bf047608d4223426d824e09b44ae4127824e253c0c28ca8824f008c4ab82ab048205b4252812712a6034459e44a58046255c29e8ae903ea008c4ab82ab02da02fc3578bed15ca034c4aa844792b2) (ReplayFast.packedGroup 6 0x35458c418b92b6049c1d283d2824f062c09383d28317062c0da8958831708040c5896312c201cc4788965069e049c01181eb12ae116422e8b27090e1b2c4b441eb80e623c458f85a515d207d4290418b92c225941c8807311e20d3c06a8127004602145938957036a062c4ac41b5848e09c20c5c23b088d05262ae88b6828f091c2d0413b80e60ac2093c0c304e1048e1a7806c823b155c28e4107961a2572079c21b04cd01ce08e813712a624bc091896501aa04c44a7817100b201cc4b48395155e2554079896108be255c1538243198a2f2a079c34501e6333409340738246259409b8953004601cc083896116ba258a091c12301d22ab400e8aa6824704c41054107875e09342cd410587220d2c57340f397be332a06bc94f02fa0c9204dc09b076e035c06f8bd681af0ea41e940a78b2a23c204dc3a9013303bc1e9405b8492117c4b0802308ba25a429f865d01aa2d544b2402d994e2eb200fc15112a10046478809b0146029400f8025004600441268b32804b02144b1839708b6258200fc06317c100464a9895b0c4e0e3401182ae801700b406b896100222544082810700160e341cf839d072e25a44b389630806048c1b7400b828e255c05389670046002c06a8311027625944ad80c303160934123842912d2256445b88f30411002e06b89610016253c0a38957014e259c00889510132007c012805b02e205f44a9895d026e052c478896901e62da44b2841903ea27f2079c0af01862adc0a48c0280b7002c4a7814712ae0a9c005894f013203cc0da81eb12d2016c57d41eb8016253c04c80f315f6035c0a3849d014e259c0088951005a01ec03e895912c60eb40f541b5828e029c4b3801112a2035c01680c3036a01ec03e895912c6094c0f5c40306de11f423241b5801607ac4a74147836a09244ad825512ba051c63942098022254406b896107e6100c3118962828f06d4127895900f60264124895b0622002c4a7805904aa25740be85330b66095c4b480c3014e259c008895101ae25840a38ab712c60fcc31141b580222544083802d0032007c012802b03d2116463c414b876a13fc5f54147875a326a09dc01f004a008c06380d5018a0e9c4b2405b80222544016802b00f601f44ac805b12c5029e005894f01ae337a02dc3af08f6085c0a5836e8023035c4b0800b129e332409d895d004a08444ad8011003e008c0da80c5014e25a402d89570016035c4b0894f09fe051c1c8860501be23c44a985ab0c19051e05389690276257427f80250422256c008801f00460c440da80c50016253c0bb807900b20264079852b0a82082414e8305058a051c1f98a7a841308444ad8311041104ee108895b00b6255c005894f055604ea108c0a712d2016c4ab800b129e05dc04c80250046093410881b50b362cf447841b5814e25a4005894f01ae25841da8cc882770044188805b12ae082406b89610016253c00f802500460e341c880c512ca03a406f88f11296254a008c311014e25a402d89570016253c0bb80d712c20264079802d0046030c12c825312ba256415582c7002208240a3839d072e0fcc4b3896306de12b421840a780b6255c005894f02ee01e406b896101320e7c09d828d12b60c44053825111e20aac0da895c851b04ec06180d712c2016c4ab800b129e05dc0798023048e092c4ac895d058e0aac1f6862112ce156c2a08a41028d04ee151800b129e016c4ab82a704a104261d3842880b704ec06b89610016007c012802b0046016c12a82a303d20a74146810907c208241c6839f073a03144b4896709fe29ea151c0d712c2002c4a7801f004a008c06380d5018a25941d38cc880b7002c015805b0622256c585828d056d016e4ae845d12d2016c128c0d712c20e7c104c00b129e01e40bb81eb81e6026457d40d781ae32ea0dac24b04a2256c4ac831103e606d206bc00b129e0a9c06b419f83ea255a0c5c00b129e007c0128023169a03bc4ae8b270556255a081c03b01aa0dcc1e4896306e22f32080c2d512b103fe153895681af2bd41d889670016253c1c6817f074a259406a80f301320eac4b1807d15f5016e0058cbe8023151c2b885430aba06bc155820904ba076a005c00b08aa25a2005c00b00b6256c1258247049225744ac89570022156c15188b6802303fc4a8800b00b6256c125895d048e2564163824912ae06bc00880c3013203cc0168af90a8208340a3846708da0fcc1b7896280b7002c02d895704aa10b202dc00b015e006402d81f30a15029e18888f90cb22552002c00515c5016e01682f300b60c44008800b01fe254403c80990a622ba4053895d002203fc4a8807917c9029e1288959035e16ba008c0ff12a205bc0c5400b805a0044005834912c1002e080896308aa25a406b8025003e008c00880c5018e067c4ae855f12ae016c07f895100f2040c04c80f3005a0e7c18a895302de029c298800b0ab21514304896705ae0a7423384a7083613d459f8146820311544b480d7004a007c0118011018a031c0cf895d0abe255c02d80ff12a201e404c80f300560e6c08084f503d6258418a895302de029c298800b036a1514304896712b22f1416884a6862b031c09b80df083227f447841eb80222bd2080c45512d20e6c1ab80d7004a007c0118011018a031c0cf895d0abe255c07f8951020602640798101196e)) (q (ReplayFast.packedGroup 6 0x3c4ad80070016037c00482ad00462584036895500de007c4ac406f800e031c5ca80d508ce12d45cb896880db001c06f80ab0152002c040810512bd008e006894f02fe259c0bb895116d61182004c007000601ac28b8569001a253c0bb8951000200144ab8067001e256c057802304e625640048ae112a900260d5831e80070004002895700ce00344a78007018e01cc478805715c6000c01c8afb12aa0a740044067801601ec03c895912a2007e0dc802c800b00344a7813b000a25540d4801f0a2e2bcc15381da803f00144aa807311e200e409d8007018e01a2002c01f12b604ec000800d129e001c057807311e2008c033800502ee05fc0b8895112ce254c06f806b0a2e147c57985bd00da258406d8969154213fc14e830115ca0402036c007001a253c0b8895301be05fc4b3817712a204ec05580a900e623c4005806d00de257c08184b5195d01be02a83190062069c0ee406d800e00344a7817112a6037c0bf896700e623c41a88b4912bd01ae003800d129e05c44a980df02fe259c063807311e231fc037895f08322d244b040058276001c0638073000a23c2033c00d129e001c063807311e201ec03c809d12b225444c68560803f00344a78007018e01cc47880eb12a605c459e400f801a253c00380eb12a605c40778965018e02c403988f100ae14a45718517007601bc4af834f16422582000c00d129e001c063807311e2015c4ae817d0002256c00f89570556023c0078954803f00044ad801f12ba01cc4788adf12aa00e4003800d129e03bc4b2817d018e015c5988959196614641e54001803e01cc478800103f207cc03689550362255a000c007018e01cc478800d129e25740be80010d5e255a000c01f00e623c4000803912aa00260d88007015e07a2000c00d129e25740be807311e2015c00380c715c6007c4ae800d129e01ec000800912b2019c4aa81b300da2e4c035406d800e02bc03988f103e607a44ab406b800e031c039806911e1019e4ae807311e20024006894f02fa001c06382a50109007e4ae806712ae007c035895f001601ec4ac81b900fa258c00380ab0d1e2554004829d001a253c0be80c700e623c4036895b010b04845768c8880db0034003807301d604e2035c01f0012000414e800d129e05f400380c700e623c4036895b01de25941a88bb100d501b600f8009001a253c0be800700da037c639406d853a00344a786ab00e623c428b81fd00d9007e006894f02fa01cc478829d003e14344ad408183622e6a007c0810a5a2bec2ae800f03c5020600380ef12ca00344a780c700e623c403d800912b204845658ac312be146c63f4067801a076415d400d8016008c094808112b600346698956801b02044ad823500e623c40f9800d12c2002c0118129025a0a7400380c70cba14240f088d112be0d3c579809d01be145c0338952810300344b0800b004604a4096829d000e031c03988f101de25941a7801f12ba0acc4ab81f500de145c5798a6c803f1294003400d8016008c094812d000e02c403988f1025e2c8400680f106b632d2006c00b004604a400380c7016202ac03988f101de2bac4ad8aa7165608dc222810712ad001e006896101ae001c1d8817512cd001e006896100e623c4003895701ae02044a7817d12ba008c0328ba112b2007c28b8af306a50206042800712ae08d403988f103e6002c0118129053a007c2178516803f007c4b2800d12c201cc4788085000e255c0f981bb00db00ec1a8806c803f026c00f402582e2254a00fc08112c625a40068961074a008c03280d7014e2e844ac846d000e255c0d78025010a08d403988f103e6002c290855b15f216b410682c507a20dc41af83f3027e007a06bc08112c601f40128085000e255c11a807311e207cc188800580ae001431640a792ba06040b98967157a254a040c00d11a500960068961004a25a41cd8cb4804b029c4b38085000e255c11a831100e623c40f9808101ae2574006896100ca009455c40a7810a001c4ab8235062201cc47881f30102035c4ae800d12c20194011839307420e644b2896912c6096458040818016008c040400d8016008c00680a3014e02060968128801b002c011800d053a2f64006800701fd00360038957001a259403988f1010a07cc11a8123062214241a6895f011e25540408953025e253c0bf8abd12cd048e0038957010a08d403988f103e60c440058023014e04a414e88d081e7026c4b440a7810a001c4ab8073014d0036003895700e623c404281f3046a0e44188834f0a11001e22f8961000e259466780850016008c1f6894f19a632e2003c08500e623c422f896108ba25a411c84b5001a07f4188807311e2048c01980070072182c4aa85a5036215fc0e9821904cd003625a839100e623c41a783110a2e147c2cf85bd0019035611980f2810b256c0938cbb00e623c40fa818b12ca256c093806500e623c401180d512aa051c4ac85210ab62be40b681b512c60214062824d049625a44ae839503bd06d606a8955028e25644ad85210ab62be40b6818b12ca049c032807311e2008c1ab838f03be257412580c508ae116c243896908da19ba0b6c1af12b6049c06183ab0766258c4b4826902d9051e0a3895a81ab062c4b2895b024e019403988f10046035428b8af303de16ec4ac896907662ca206ac07311e2) (ReplayFast.packedGroup 6 0x146274809b112222a402882dd05b61f6439384cb09e2131c10d88110222072c2c18294817b31ac070826e813708d410d841100a213c411482db0136201438d888b11121f3462381cb1366178204dc1eb0a06127411a805104520b6c10d8411046e026c45082170e49026e208809b09e2085c39080bd0dfd026e44e8c990fa2026c3088142846f2024383880f0f62311c2f38142842f13240888216846b07ac282422985ba01420f5c05105ea07ac10d87f105821d7210dc2d900a1085e1f48ad7188d07ae15e82bf00a20b643a640bd8286072c4d9861080a313bc42b84ef10b613bc05e87fb0436014416f87c080a313bc38a81a109d6217c276885910c207ac1b3812702020edc02883d483d713bc42e885503d60f3419e8216843713bc05e82e10ff5085e19b88ee817b13bc05dc2c10ed502e6282850105ca127416484cf08e1029e2768aa280cb0d34534406387b203ba030c34d1489017e60f8bf880bb122425d84a100b9005602f894d0029017e10b821b00be1b3c362849100c2308431e851509760994331406180ca018c24e849f194a1b2202fc0bb017202f4181821704360bbc03084e5057e017c1a7866b0ce21244114849d014d0186032806300c20842114c06500c6018423284430cda127c4f4422393b60a9c529421b842e02f415f8672842f02f43588c810ccd02f605c80bd082201bc16c80148423275c4f0405f80c6018402f8925054e23f2106c1a11719082e0f8891684131a8426a8b7c83f322944c487d283df11fc2428253191907ae0f58855078221820f5c3bd0786218a0f1cbc3068611ba0f0c1950a020bf20e2c1c50f69056e0ad89ae82b307840ac8157138d07860008155131d056e4c1815b02aa25ba0dac1b512ed077e0248b2483bb01dc03e897c83b70ffc1d68a7c839f04f42934025816600920ddc26504c61ba202ec31300ba0e7c58441b985020ada0bec3e107be00c20bcc327173105de281843081332d54061809882e31c940d088a082df05bc0bb817102fa27ea0b7c1b902de05e44e741b9939a272a0dac30905ca0c1c4db89c0836706341698bc882bb0d3c34440c98192057438b41b18e8a1cfc19a873c8117071c0e487bc807b00f4066821d01ee056404541af80f608cc29641ab8926186a0d4c36716cd069e0478464833f1374248807283172aac5ac41818786301a0bac259060105ce09e83db0baa2fda00fc01f04aa2fca064c15d0e1d00d6064803482db0b9c5fb415d85da0b9c389414b9316178426f8331077a0fac21d815b06f9051e40e81a10e11051643589e28287125462b413b846a2e72096c4e309f1049e1b28ca0824701dc4b94121892a12f2083c2910c6d041644d841711250086201802081ff105c31740df820a203407f82dd1002208c26e881f0bd2184441483c3152e037a082c0ff1046126406f410385da2e32080c43b0bca145454b40ff8e16207c0d088291046207c4068a8f102d03ce2f483c30bc22ecc62e843481e3186c2be8bf681b7105c06d4039892600e2077c4df1701037e17187b881b70bc431540d7827a0fe206ac495044501461a08051070d032e5b08b150285031e2548b668157137426f888a814f183c25c40a582ba152c4f840a389be02862778ab318b22efa04dc499039617c42c08c43089d025621e84c317721202049c2ed09f9022624589ec810302040448788811f0c8c1a4408d84aa2d3a044cbaf01020cc43bf408580a62d2a040c779175d01ce27785e880df2bdc282406d80ae07cc11a8ae280d7061c0d280af05f501a628784c70899019e1408b99182d010602080cb02ae02340a2405b805600640e94039878212e2019c32906d900b614081190535009616c830080470b646384021831e319a00fc4d9056d004624d8088801f0e24006c0e30125002e276800989be27aa003c259175500161c08095003a2dfa001c36316cd0006001829d0012255c0008cd706f5000e03980050002001c001895b01e208e407940038012255c0008cd9001e25740048957000600344a7807311e2001c063800b037200b44a88633006600e44aa8229039d003e00380ef12ca00244ab8003001a253c03988f10002029405080c7048a09b44b480690a2e14ec3554009800600344a7807311e200040508007018e08d4120823b12b625744ac82a7160a2ba4004895105aa2ea46228954801300344a782a7000208ec4ac8007046a256c001807311e2031c319803b0072257c5658954800701cc478819f0002000c4ae824517f9000e03988f10012000c66a40058002001c075895b046e257411c8969001a253c002896107da052c4b34005800208e44b4823508c6255a000c00d129e001c063807311e2000405180050022037a002c00100e6007c00380f1000a258c00788d2800b00344a7807307360e64002401f8002028c006894f000e031c03988f101de2594008cbe1001e25841ca846312d1003e006894f000e01cc1c8839f073a259406f800592d200444b34003800e06c405580a900e623c400582ad173607f44af805b12b5000600380ab015201cc478800b000200144ab800300120ab40fe81fb12b62554040805b12bd00260068007015e01cc47881e908be00844b04003801a253c0018025000601ac28e857f0a2e167c2b4800d129e05fc4b3817712a20004002895700ce)))) (q (q (q (ReplayFast.packedGroup 6 0x17416d804280bb04440288c34808300e401f80090156014404384910c52171c0de809b181a01440d080a30bd2165c5df841100ba0b6c02040a3887231745d9409b90120b043be4087807200fc00480ab00a22fbc61d850f05b6321a02ec49d096a141c172830e8087126424887d6807f0b64004403985ba002601f888f1116124401c80bb00120fcc05580510a1e17cc02e888d178630bc02180870f9a0b7c053408789223144103833b08e901761b380c6807f00e41b880bb001202ac028809b007e1b4436688a7114205c4392805d0fae12642f4861b09e6165c2be8551151a028c5df826104b610441c9850516360b940bd8c3705990176392805105be203c08883d9171e2cbc5c085c9076e122c2a888ab02c60d9c0438386807f026c01c80bb06e200240558051007e321c2f486290b9618442e380a501ee098c628861501460edc1e2849d034210cc0cd85030c960b94563832b07aa1c8c4c4805d098903de055803906e202ec04d803f190e029437f81a10146099439e40a580a213cc2bd85e90b2e1afc36087d10e3e098c6288615093a0e5428182e518fa0f640ce819917020f1c29185b9044a08fc294403f815600e405d809b04320dc416f803f092203dc02886290b8e2e3c05287070342028c132874c81ef014407b871f022230d201fc0ab00a21b0c44e872110162fbc0d08279165e0f645c783c507762e042e484b70b3215442c2830f02c60a5417482eb007d029608881ea8137026c17080a4813702ac05d803905c6321c004809b07b201445c08bb50656043424e8501082201442f685f509e615ec2f485e105c6044c1318c51076e0f541c58087044a089c10381cb05c2037a089c7d1086a0edc1ea87d511ea0a4c17087b0821b02ac0288c870bd2184430a84bb04ca06c204dc2e3190e01443e9826318a213cc31483b70af6171c17187d3158e0cac1ea838b114a021c10382248083014430a87b0807302ac02881130072223c441809b0a1e170c6194039822612440558051007210442f485e1008221e45fd8888808302ec08980090072104405580510922143c2e185e90c2217841f98c3310fa2e3c6238435177e1c640cd804105ca0c2c624404180a2124428785c3158e13cc2bd861b0afa04fc25a82e30f960b8440181cb021a297402082268073044c24880ab00a2140424e85e90c22050443c8039111105060898501093a02ac09fc0510922143c2e18ac70bd218440d5411381560144453887f013617a42f0811308222fec44e411380a221fc04d88a70bd21844280849d0072227207bc7d105be2022070c1fd124d02ee42e8861015602ec3fd849100a2216c2f485e105be1f0430a849d0a02104462382e10e290366140808e8173202c160877e8027110c63d40098012223c00980a7900a0b043bd40139116124405582df0f9a01442f486150b2e127428182e518fa0b8438d81a11111002605c80ab01ee03840098009112a226440387cf0396124402886150bda16dc24e81b7112d002600480a5901e0b043c0400987b60294643811300a217a42cb85ed0aee0f6c13180a70c2a314403e8357071e12741db85030a020b94208830f0012036409f8141187a0cac1978339070a021c1128227040608140e5868715e1044e3d882c10e79029664380510fa6202c053861504f2186c1ab849d0afa140c17281f903c62cd2009c0ab01c201441718013112a2264403871d09220444031401385c602ac0708013101e1c9408888a102e20292009c0ab01c20b8c0cf83db00a212440098217027a186c06b857d0225085e15e870680270b8c0cf80ab03d604f424883db00a217b430d80d70bea1454567857d08222db4280850500fa127417284bb14ba0b2c34384cf04fe09f4132844f089a162400941eb85c606f638382c10ddd067e5f78721113a068405240e185be038444a88990f9e124402882e10e3a067c30a85e1093a14042088c471125038607081bd0fae12640f5883905ce27e445582e10e4a05cc208861283d70f6c02880ef02160b845c187250386035c61784110c2622aa0f1c201090506f624883db00a217b430d85f5159e15f40de813d01ae2db420883570a02141424e82e517660b2c1db84cf070611320dec05109220f6c1708c3d0dfe0cac62882ff014d03861ed8051114e1f4c6438615093a140420880d701c1044e62c8bf681ef217442c886101ee02ec3fd40f7892201442f485970c52171c1ed829105be1f0430a8263093a140c28082e508220c3c00483e916ae2d0c07b81550672150c29a8112836f15dc2fa84911522113c100843d0901038617087208173038445980b910f62154440887f110602ac028887907b606dc0de841101ae1c6404082e10582200a0dec1b700a217b428a8501093a06ae25d8265010102e607080ab017206ac4438c69036e225a0d5c0b90156078c0de888f06b201440d589bf159e1274280841107ed078e05c80e11166223462083db00a22ed205cc0e11166078c055888b114a22541ed88a700a206ac54d8aa50afa177409e841101721c820f1c85f10ba215c42c81bd866e0d6421f8c5d03c502e605c820705c61f4a070c0e1037a031a0edc02b18c506f653e81db0955050e0c8806e81c3031c5548c4f06d20ca407040a78c2a317405340e189b612a423281bd0a05026e2498497114d) (ReplayFast.packedGroup 6 0x6c442404d89ba013424c8359066a0674629831e809b1374026833504fe124415882a302061fba026c4dd0fc21c040ce84910301008e1ad80a50395004e04582e10502070c16c8b83005a042c08a8085025606e415c802304aa013418080c101b2137411f806708ba004c1c583d7091e21dc16280ef0bc2184431c80a703e6071c18e87de8117022c0cc800904d6074426e81c5045e09e4160830f11c603cc61f8818838b0d6c0e581c51366184462582290f250c3e132825d0f7506660cc82ad04f3072c16088090452204a0e5c77d04521e3a0ccc26b03a2072c117819884c30b04407422f858209e20ccc2c1045e09744d988e30bc218e40cc8316845f1ecc11487b083970d6c052c4dd063602920e2c34f0e79022e0e284dd03961244045800901e613ac11784110c26037c0e48352845f12441178bdd04c1072e0e5830f0e91072e0e381cb0ead0d6626e827f033a2afa1a7c4dd020e1cfa10cc4e904310a5626e831a847f0a541e641a9893a06a206bc32b09ba1cac432888901ae08fc00d88b8820f0cd413f40a58f0608a43ca408b814a022c0e381c909d21ec43d98279187d02961ad80a5020e13a41a78c3f06b10d6e24884990e910d660e5873e86a7037c0e58746869f1d3c61f874c868f29240fe891e84170d1c105424f944607d4483420b849e082c48a434783ee07b40fd8922868b09b4004434399060cd402f433f89d2320a19dc4ef19050676274819c867312441e184350bce12e2199c4ef01e50cbe1e184e90c610ca656383278b7e170454c85e103310c962f0863903310c7e18d88c68333105c0cc84fc842f137418d8216863b1f8c04987c28637138c20b84e916f630c213fc27f098e13242fb845080bf131c264805100be0f9a18cc40d0851006e1b383d514ca090c00d800c862f206c61f821a836f12740db43158f020cd43c941d5804e005c0ea43138186096460441f38f1e1e4c0f9878481db0e8c0764311884612bc2804279892212643dd41f3882e2fea0f1c27903c505760f9815c840f135410340d1875e034206dc4e301b505761c8815c81ff138c07f430f83921eea182c28f179d056e0e3815a84c3098c3f4421989de1dda0fcc2e5166900d63018034814f231c3f188b103f2224204ac0950591020e130821880ff020c03f80a9016a029a181c0ad18990bfe30983ff018d00c608a811900610bd626f8b8885e7071c61742eb892a12443a2416d8afa05b2157c497092220f2156c2ad055d0ba605783d285af125430a426d80c20c3411cc93b04da08e216ac3c3086a179c25f42d38406055c39c42d182861412107c3c3077e1ca2025c04b00b900064bc89bd0001075e54f81d70a0505de1078ac9017e030c25681770a0d063e240848308920da20a7c14f031a063c28242cb863a25ea163c44319390b1613485e885630ac424884990f910ac63e3849510e10abe46584950fc90a8e15181a1055908d6651823480c3243c47b835100c10ab624c84910fcd03a651c830d14e1021e1c5838906ea03a404342ab833603b2152cc3f0e5d0a8e24884990e090a566158388852704a409c428d939e0a9c514428b921628cc1a68a3084ff17b41f58bb50bea0f9211ac86d05ce2132032c23500c909f65db82ed05de20b2121c485048611fa13bc4dd185909be22e848084d309a424a849309221f6a134c2690fd6126c45a4269892e12643ee423f86660cd44574237847e08da0dfc69903ea06fa120c26904820d341a88a8484d32a044a0834f14fd055e2688699069a25e4000826902ae26d2136c351069e29e2134c9c3069a2712130c48b09121ea2129c253077a0f0c3c542538f460efc3c3424192860d2c4a24235854e23fc11a89031201073603281f1048224dc49d834b1269047608e81cc8487094c107405380a60d0211fc1f103ea090a11bc23703fa08fa088ca55069a295a032c065022109465838340849f07f40fd81f5148d091648d891d06962462088c2451259041608881050826228a122c927069624a2121c939127e11b4498424183ea01960328351069e299a032c06514d508fe5268a5b14b108e649a834b126d08de490892a846b0d441a689ee845f0f0c62d84c0811313740444229866a318460542258b82104c5bc421b8012204210cc7a709221eb210bc0091121081e1d6851081a31354068420589d6037a101c0091151077603c81dc80d31374034405780ae2b8a07cc4e90bfd01b6069806c819703e406540d1865203420fcc3bf152d009605a802481af0f7420d80d683d7098c39f41e384ee20ca0dfc9b112e226144fa41bd89de13ac3b941b189de13ac43a41ab8eb613ea0d3c2d905f9067e17c8904833b13bc4344175831a05d20cdc0b1018206920ccc309086d05f6017801d03a50506277814082f702b462f4107820e1d620b8c12f0571058e16f805a802b0054033414189d621ba09fcc9f0851044e48884088223106c082409584020252086c1bf042903de214806e818b2f1c1fe40bb8136136a055c0af15610296052874c814f09c411740a583961cf201fc03f0571028e26a84d9034d005600a817c813700545f34067802a019a043c0151601001e00a800680bb005418d4041802a31ba01fc015051500e600a80c4806300540184009801200e416c80a6807300240558039007e01044538725101e)) (q (ReplayFast.packedGroup 6 0x117400a4043829e002409c8b11031600b42ce8177192500b6021802d0112012424c80730e66056c3d1407383420a92024c7370342232a016c26b004600b438181a10fc900b624a804904be02cc1e182bf1091008e26e849101e6008c641802c808709ac03f809509ba12440798023005a098c0398042812b09ac04a87030fca0f0c0534095892a012412f80b313760f0c398407f84d6022403f87a901270afc42740898f7e0afc3a4407f893201fc61f879280ff071c12e8a2480e7071c512406985ba084a027c4cf012900fe3208092806702bc05682fa806303340d74027830e06242824025974a092c0568270803f1d6c63b40178186023a00ac503011a1402009c4dd09be1e42007c3b50a5d000e001806905c227cc14080b7016a02a400b801304e20f4c55680d9002e2d2c13686c6801b020c024400380d20a040018119022a00340cf80bb026a04ac0998009010a0ae400f81e508ba117c00a850102120c0c138826c801b01a416f806900060a04006812b0571003600980690006042c039826b022a046404d82e10502079459b845f00620054165842702f204d40078088800701a4170828100260a7416c829b05be070c02d817d004e067c001814d001200cc15a8171007e03746498141001a013c02481bf0e5a1cdc38184df07b20092024c79f0dee1e443d484df0301003600982d905020a6c01982b501ba324c0a0817105be05f460a800900b60b840cf814d000609ac4f28b1d03b60c4406c8049039a0edc006815700521cb417a8736809302e437b403385020a6c16f817d182a0024135805b05b2004c59281df153a116422e845f009e136c281850107c60acc103842302720e245a08239005300a412e8ad880531d1413187a8804f01a416f826b05020a6c0be82d905c2004c60a8027009e012401482b9056a05c40928b6318e20374180823f01860c4c12c838b01b2110c351803300fe08dc0df87348053004c170828105360b7c0be8c1505b209ac01480a508be06e4247812f16c606d4169872d0e62137c18d400f801e0f3205cc157001a09b2039c79f0f5601443c8406980e60b8c0344001800213441a580a782b2280c0ac863b137102861848a7481130284082808880d3004c06a80df0172029c03480f5018e046c07984eb181e0812063c0c7088612a417f83211922140a07ac01300d2035407a80df119203cc08dc08305822ffa07ac0c70c2612a4627842905f2140a053c01301aa037c05c83c300d2051c05384e9082e138c18d80ff07b2173c30c843509120b9431f8567065a17842f185df025a17042e684b3171e0fc41f780f502360d3429e82bb056e076413a828909a611040d681ff019e1dc2053c0a70f21051e10188cd0e72209c46183c3165d040e29b861c8203126c0a540cf8b9e18fc04940b391d623a2039c0b300e60022053c2c1102901ce08180b3002603541e18013014e01a403980f3002613bc06782c102021ffc16e814680e701a41e187550e8a1e445978c4b0dee184416e80730ee102ce05981038026037e60888248167004c05980d5977a2072067cc390f6d02ce00980a700d20c6c6118826814f0bac24a8adc804b17a42798bb50af60092052c443153a09ba01fc049026200fa050c23903ee07f4122408b849e07b40fd890881130d1c0fd81f7127901fe3bf81570ded01a626f84e11029009e5928027056900a60f382b318d9009e02d817d166e026c15c819106260c02012c6110aca097c06a84c1044e033c1bb8525029207fa009c06905be01a41708013002e00a41a080a9016e0f4c1a48aad016a09c405981a5004e074c5c1812b03720d1401240698026075403f808a80cf02243d6404d838e08a2009c01305be0132028c5fd06122b6a026c013009a019c05280670142124413c81c910120cd40288c0a80cf1e3c3be83430f4501462e285c30bea01a2026c0a7009a01441308c0b011217042f080670582037c3098411188e0b8c386406780ce03be1938c0a80a3006c06b8050809b029c26e80ef009a1244083810301e613bc16082db0ff9041e26e8491065d040e160881a81df0b0440240a7814e03bc00481030eae302c04485bf0f5a15f42548c9305b6140c10081f90ee9040e1a1800881df03bc3c183430f5d03be06b83150651035e2488294814f13743bd879309220c6c3ca80f309de0b6c3b6405f80be2ed2052c2c110410286160881280cf0b0441540518582086a026c2c11031006e19a8b87078616a422983548027022c00982d90502067c00484dd0036000c011802d066a010c0e3827e80871dbc19d87a2805b137445e878f10ca071c27785f90bda0b5c0db88ba80471f7c3e2833b0fcd006e045801305b20a040cf800905c2137401181c5000600b408384dd04ba26cc3088c4b0e5e006c433402d801208a40164003891e09a422186130952000c3508428805b13743f087c309220cca011c08b00260a040cf800903862e0c0168115010a04cc09581350572079422e845f04d60054280810904d9006e0d080a08027022c00982e109ba008c00d82d9055a30bc1ac89b30c22010c19a805111421f4444f85ed04ca06dc25d4043833a22fc45d844301ad006e01182e10502137416c8c2f009a0144021862904ee085c1ac85c7087a1334195833707d2136c085829b02fa016c1f1831b115a) (ReplayFast.packedGroup 6 0x2e2c05e8a0d140e10cc33e82630dbd015623d81d6807300840298c4f05c601e403d805500ba140c5048065000600e2032c07b00f22824091847702d602f403589f680730004182807900f6048c03a8065084a31540b5809113ee00e4126806b8616281a032cc65051e2aea02ec07900f60084171805300aa048c02e8005141a13fc508819505ca2374627800100ea10a403286a3012200e412582f7140e12d433f86e50d36078c4c486ba80cb081c26d8003051e0234604405d80a60b8c02a84ff1929015662781d708f6140c0ca8c8b07fe10a2010c053004214145b9818d00060bea029c2e300a605a403e807900f6282c1718055159207040eb805302d602f4500830d14290156171805300f201f403d850300aa282c50e81d708f205ac05e8a010616285202ac2e302d2014e03e807700f6265c0ee81d700a6141428189ff08f207ba029c07700fa01ec4cb81dd000609ca026c4f70d7a0106173802d80061aca014c6e705da1aea013c07900fa01ec36c80a9012a2b445c2402580f201ec2be80250db62e1435a40258afa2b3c03c807d00f60fec1fe82cf0d79007660e8c2902a1005e272858c802b01f45494013964611ca007c0030d3d00360018646801302cc3d2800185be003c09a8013001a09ac007813500260b6402282e1002e065c0168b03168a015405780ad006601cc22d800900b605340438001041e06ec050401381c2077c5c1400f800600942088015005a0024032810b02320454009801d001e01041db809905be082c58e83d70146127401482d5004d010605281cd04160a5c047400f816e026c007401d80260194012801505c2021419e805309ae0a0c14b800f024e082c57780f68027019400e800905c2005c01680410026020c03084eb00ba0cac042833d00a60a0c09380f30099017600b82e1003a01842758083002601940958009004a005402e845b06422d1c1d8850301460c8c0ca828316ca10a2032c025002e065c065800c80bb005c1708041002a00b4032809900ba0b7c07980f4804b0b6401240618df206843d0405d81aa035c06e4027812a0fa42e2851501f212fa012c027022a0464095850108b6141400a82e1002e00b4037802506ea063402e82df00860214082405d8216136414282970416010c020806506560174207804d0786068437886f3044a2e3a026c09501522b1c37a87970b7e04f40b64041819a1d8a013c505002e065c16c81430271005e1708043005a000c00a802700e2013416c800d026601ac2088017093a116c030809905be00a414540178006009c038804d05b20034099806b002a022c08c850300e600cc00b8195016a030c55a804101ee049c129808114850136038802705320132014c0290672025406c80f4802f00cc0ca8ab505f6005c030406b8a0201bc22d837500c1013600182d9009a04e406582d0809b000c055806b009a024a065c13902c62f42049c61f055608e4183824080e3009c0018015005a04dc09a813102020b640068b03168a02bc056803300e6116c16f8045174e016c0a680870002083c0658a43146a07c404040278006009c5ad82d9015a01c40374027814a0cac0018015005a009c1e1809501be0b6410580a9012613bc1ec84951769024e16f8742804f00b40018015004e0cac049837505be0b6402a806f04162ad40578073093a042439f874308762b5c56341098212098c47082d68127244c51a8a2b04c60a440498a2701bf0b7c02a4093823a060a013c003004e04bc09980ab05b2024c03784ff03720b7c02a800c81270b6406f8072809b116c039402d80060b7c01680bb003a01343f088c105e62312026c48f01760f640888093009a233a049c3d901762cb404941118fd62cb43f6401d89520072084c4df03d6237a080c2d90201036619a80d8820b09ac11c81cd00ca02ec131873a802b0b6400a410197e20094126850281f3099412e87e681eb098c3a140e1850204c415c40df850202142e98b8281bb0a9c4ee40d981b224d40fa8a5481b307c407040d781aa0a9c47d834d13bd035608889228197298452889d501962812038c33d16b601c416c8303024e0d02066c1a10dd502ee06680bb0ead033606682d90ee903363c982df0e92000c3b3827b05ce13bc26f89890f5a1ea417086fb0f4600b43a481010f16137c0d0833506b62efc5da8c3d08220f5c5be879a818f12545ba405580aa094205dc003183502e607c863908961a9a027c2ed009d02ce05980030ec60af43a940b380060afc16087f481531dbc00182bf105d029e11e8a52814b0b7c1354095800620fc15f878e811311ec54f407f8aaa068a039c501169e140a033c2bd0e9d012e1f984268093104c0b940438006010c0248009107501260018043106a00b406b883680870afc3be82bf005a1dec26f80090efe1e0c248831a805b1e0400182bf1071008e00182fc803b325459882c6801b0b6400a82df05c20a6c26c84d7050e0074006850308ca14040f083b1064204fa006c009095206f4006802300ce1e4a00ec29b09ae136416c801505be09ac170820b003a140c232850103c206cc1d883210631007622d84af095204dc022829b050a0a1c26c82df05c20b640c581310086327c00e804b0715007624780450536002413582d9067a0dac00e8aad015a2d7c01680010362083c0dd80b2802b))) (q (q (ReplayFast.packedGroup 6 0x4c4072804505b20bf400f402d826a000c098804500020b6417e84d916be2f4c00fc00f12ee007c34a8211001a1bc437a86fd07da17ba00fc003001a1baa007c2d900060004011400b800205ec001813101ce039402280b1015a0b6417e845f0642023c59084d916be0e14020801f001e00b411a827d028a0324157800a803f0e14001800105b20bf434a89d307ea003400f8081143500b64bb802d0dd609943884051854e00fe006800300021da43b180510ebd00ae05f8ad4804f00fc121804d004e00ac5ed4053807e014a021c3b9008501561a68042800f102400340538816001a026c40d000d01062078006807f0d9c0034039801a14e2014c23b005100ce00682c2805f13bc078402d94e6284c1fa8a76805308cc0534027880e001a012c3310085008e006801e800f003400180070ea20af43b04007804a010c000800709d2008c0068c3f09320b7c3a04025801a1e32011c00d0f3100861a88042803b0cd4021401b81d60692005c4ed0826002c0318155177d0016002806c802f001402b401585e209ec26e84e507b2105c27e80b901b5004e00081a6801b0afc0068042801f137426f8840801b000c00682c10ff2003c00680030002214a007c00d0006212c0068003108603bc427400d8582003c001800d109a212419f8094801b000c0068013108a006c42840138006041c42080cf05b220c2006c0030019003e0018001016600363f9801b0fed001e0018847057e1e72002c007000a00340018676801b001400382bf0cad0016002800d001e0684334400f800a01e403b815f001a01ec001865f0a9215f454a8661057a0b6432d400d800600340e382bf0d590036002825d00ee01ec11085790a9e297c00182bf0d5100160028016800f003400084f5000e001403c807d00ee003c3498645016600741ed81a10189003e0018013000e0054010800e802b1b5404a80150ba2297a010c07900fa01dc6094013800e001403c807d0c9e19345b685d70b262dc4010400d800e001403c807d00ee003436d86550dae2db42eb855102c2008a006c00d000e009c16c80b2801f0af4352400d85be004c014869c800f001c006802d001a001c15f8674801b003c006800105b61a12007c2bd001a0b6c007402185b61922006c005000e008432a80010c8a0af40064021800e0084012802300530af40164025800202ca011c2df0d390086003807900ee01ec52f86970a9215f416682e5005a297c2a885eb0a0a1044623401d8dae000434840078026001a00bc64300060afc3234013800a0b6c0098649003a164c01f401394be15442f58417188d001e16d80a9000a01e403b807b170a16442a786df000e19440b08094800f01e403d8b850b1e16d400982df0d16138c0038c0103521a32009c0130dca0b6c00b802100f201ec5c282df0d09008600b82db00fa01ec5b884750d6d005e009858f0bf62dbc371401385b6001403e807b002e008432980130039008603c807d00f6297c2a685490bf615f42398b850d71005e16d80170db90076002807900f62e14324401780fa01ec23986010b2601e45c280a8800f01f403b8378800b0b740018005000e01e403e807705fa007435e869f05de005a00ec007000a0bf403c807d00ee007435982e7002d0076003800505fa01e403e807705da005e50e8169134100161708003003a0014208807900f6008434280170d05008600182bd0582197a00ec00700061acc15e82e10d39001603d8021003a001403b81691331008600382e30066001c00e8021000a01dc03d800305fa26540b28b8b145a10cc5374021803a001401082ef00060bb434f4021800e01dc03d81690042008c026899480431af403b807b133605d40208994803b00141718021003a10140864021800a05a41718007011200840128005184e01dc4d289ab134e00a425a826b133d009623e82e3011200141d182e3005d0086171800500420dd41d18be305d23232010c03900420b8c002826b05c6001c0198c2700ee014c2198025096a059c4c34025804a00ca029c077133a268c27b802904c61a0201cc169000900860108004805f0f4c1e68375015e1a84612402180ee0b8c0038033011205a446b88d500420edc012841702421a02010c08900ee26a4219816713210016171800501120b8c0028a9d004201a410a80c3005e07046044021800a001c171807900ee01ec23e8021130228845c58a1f017a286425a86e70d76138c2c64021800a0b8c0108039048e2f5201cc07900ee03b45c58975061a25b2010c00508fa0b8c03c8077004225fc05e8a17061a05ac5014021800a11f4171800700660084012c4170dcd00861e080210cf21a0435084150cf5008603b807b018e15cc2ba802504120c94369400580f201ec0918a0f007200140298a0d000e0b8c010803280a70e041d18113031d0086091807900f60082002c07b00f2284400380050dc21b7424f86de800b01e403d812305c600140108a0c807301e403d8a0f075e048c00382e300f201ec0b589f7006610cc506838101c60f3a019c07900ee01ec37080a90cfa2e142c78577018e1b7a010c43302d627da003c2e302a6025c04f809d00ea01e403d84f50002014c62780210072141428080d100aa048c507800300660c1400389f700ba00141b78a0d07e610cc21085db00fd0176091807900f6) (ReplayFast.packedGroup 5 0x20451b8009000f014c00384b101450046002812901f6321400c801105be2c7200ac005001a003c00a80bb0016007c2898adf015e030c12b83d3002e006a00ac005003e144c0618014803f04ac0084015801a02ec002800f0a262b7c05780bf04ae0f4c0948b39003d001600280150266004428982e10155007e5388a83096a2a0200dc949126612d44a2401780aa008422f8a84802b0034002800b05b2005400780010272243408b8017003628e402a845f1475005e4e780bf018608c4015824904ae03f451e8a2f147e05bc06983a107da005c51d803b164228e200ac1970002003410c800f001604e40858117004e00fc3d2809509ce02a426f83d907d2018c13d85bf153215f4269804f059211a40304005801e00544e888d911b600140cb800b0272042c01f84e7053e00b2002c015001e273c4e8800d00020b8416f819b01562b345f589db13ce04cc4d6801f0f4a025437a841f083a043c002800b11f9007e0058015001e26b44e782e101560b7c56689db05b223644e8800d00020a4447e858b003e004428b822b045a15a44ec896b027600f42b5821d005e123401a4015801a003c0008059004a0b8416c82df0066007c153828d026e04cc0cd80ab159a2494011801117d6088c115822d0d2a034c01b8a4f132605fc28e8519005208742bf8031002a010c1334033804a0b7c170800d001e00043b187a50e86047c153828d026e04cc0cd80ab159a24940088beb044608b434a825b1326107401c4025801e00041488025054e0aa415088e711ca00b60cb800d001e000416c800b0272042c08b80270f4a02a404a83d907d216fc54c857d09a606ac164804f08d60182013c0270bfa068437840278002068437e4025801a1d8c3b480330ebe161c08185fc804701444e4401f971a1da200dcb5103d10026209841b00110046170800b05b2000c000829b05be1364143801f004a006c011801080372c4c00d829280230b7c000800d00221ba43a5820d0e850046000804b0536135c13a84d905be000c16c82fd0432004401387950dfa1da40248776804f10545258a77043e0c344768bbe804b013400383ad17d631d200fcb630cca04e2008c00105b2086404a80a90dea002426f81cf13121e8401381ef0f0e0d5c0128010802b00043a580ff0e85002e0c582e1008a000c00082d905fa002c5818aad16b6011c16f829b071604dc00a8bc91626008c006808101d100560058aad008e04dc02282d90006000417e800f12ee007c00686ed0de21bf437b80150dd5007e00686f48017039405680af05b2000409a817b001600b414d82df03be007c02d814c803f00040bd81350006)) (q (ReplayFast.packedGroup 2 0x34001800507b2002415e80070ea900263b28007803a124402f400580060034033875e8003000c0098015000a2e44006800f0002002c00880c1032606141ba8aef002e0064590833d000e0024531894714ee2a1c0ae8a88800f03040034019801e03a200bc005002206140c9801517222bbc060800d0002) (ReplayFast.packedGroup 0 0x680bb0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17278 : (runProg 6 (evenMask 217) (s17278,get4 s17278 0) p17278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h32 h43 h46 h64 h76 h94 h96 h100 h115 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u107 := (R u43 Z2189 43)
  have u51 := (R u115 Z2613 115)
  have u52 := (R u116 Z2666 116)
  have u114 := (R u124 (R u116 (R u115 Z2694 115) 116) 124)
  have u120 := (R u124 (R u116 (R u115 Z2697 115) 116) 124)
  have u84 := (R u124 (R u116 (R u115 Z2701 115) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u115 Z3046 115) 121) 124)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have good : Claims4 f s17278 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5336,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,Z7301,Z1023,Z1023⟩,Z2334,Z3809⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5659 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1265 121),Z7771,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2767 u118 118) u125 125),Z4251⟩,⟨⟨(R u65 Z427 65),Z6757,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1603 u96 96),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4927 u106 106)⟩,⟨⟨(R u7 Z725 7),Z6929,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1954,Z3564,(R (R (R Z5135 u84 84) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5400 u112 112) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1097 u30 30),Z7396,(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2425,Z3861⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5690 u100 100) u112 112) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u28 Z1344 28),Z2829,(R Z4322 u100 100)⟩,⟨⟨(R Z514 u12 12),Z6806,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u65 Z1698 65),Z3372,(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R u32 Z774 32),Z7003,(R u32 Z774 32),(R u32 Z774 32)⟩,(R u7 Z1997 7),Z3644,(R (R Z5174 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5467 u106 106) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),Z7461,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2530 u51 51),Z3886⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5776 u106 106) u114 114) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u32 (R u28 Z1405 28) 32),(R (R Z2904 u52 52) u64 64),(R (R Z4487 u100 100) u112 112)⟩,⟨⟨Z618,Z6848,Z618,Z618⟩,(R (R (R Z1762 u100 100) u106 106) u114 114),Z3443,(R Z5065 u84 84)⟩,⟨⟨(R u65 Z856 65),Z7073,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2044,Z3708,(R Z5223 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5529 u100 100) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u32 Z1196 32),Z7600,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u115 Z2655 115),(R Z4135 u84 84)⟩,⟨⟨(R u71 Z363 71),Z6307,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 (R u94 Z1545 94) 126),(R u62 (R u57 Z2972 57) 62),(R Z4671 u112 112)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6894,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1897,Z3505,(R Z5094 u84 84)⟩,⟨⟨(R Z942 u51 51),Z7258,(R Z942 u51 51),(R Z942 u51 51)⟩,(R u121 Z2128 121),Z3759,(R (R Z5274 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5356 u100 100) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,Z7334,Z1044,Z1044⟩,(R (R Z2344 u110 110) u125 125),Z3823⟩,⟨⟨Z267,(R (R (R Z5665 u100 100) u106 106) u112 112),Z267,Z267⟩,⟨(R u121 Z1274 121),Z7788,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 Z2774 62),(R Z4266 u100 100)⟩,⟨⟨Z436,Z6780,Z436,Z436⟩,(R u32 (R u28 Z1612 28) 32),Z3318,(R Z4946 u114 114)⟩,⟨⟨(R u71 Z740 71),Z6937,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1975 u110 110) u118 118),Z3585,(R (R Z5142 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5412 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,Z7414,Z1103,Z1103⟩,(R (R Z2449 u107 107) u112 112),Z3874⟩,⟨⟨(R u71 Z318 71),(R (R Z5697 u100 100) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u28 Z1351 28),(R u115 Z2862 115),(R Z4343 u112 112)⟩,⟨⟨(R Z545 u107 107),Z6811,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u65 Z1704 65),Z3382,(R Z5005 u112 112)⟩,⟨⟨(R u1 Z814 1),Z7030,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2013 71),Z3653,(R (R (R Z5180 u84 84) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5488 u112 112) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1161 71),Z7519,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2550 121),Z4067⟩,⟨⟨(R u7 Z335 7),(R Z5824 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1469 u30 30),(R u57 Z2943 57),(R Z4498 u100 100)⟩,⟨⟨Z632,Z6855,Z632,Z632⟩,(R (R Z1813 u100 100) u107 107),Z3451,(R (R Z5070 u84 84) u120 120)⟩,⟨⟨Z879,Z7098,Z879,Z879⟩,Z2053,Z3715,(R Z5232 u120 120)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5550 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1229 u84 84) u96 96),Z7607,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2726,(R (R Z4163 u84 84) u112 112)⟩,⟨⟨(R u71 Z367 71),Z6513,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u32 Z1555 32),(R u62 (R u57 Z3125 57) 62),(R Z4904 u84 84)⟩,⟨⟨(R u94 Z686 94),Z6900,(R u94 Z686 94),(R u94 Z686 94)⟩,Z1919,Z3517,(R Z5101 u84 84)⟩,⟨⟨(R Z964 u84 84),Z7264,(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R Z2159 u44 44) u46 46),Z3763,(R Z5299 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5362 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1072,Z7342,Z1072,Z1072⟩,Z2401,Z3827⟩,⟨⟨Z288,(R (R Z5671 u100 100) u106 106),Z288,Z288⟩,Z1288,(R u62 Z2783 62),(R Z4275 u106 106)⟩,⟨⟨Z459,Z6786,Z459,Z459⟩,Z1659,Z3326,(R Z4963 u120 120)⟩,⟨⟨(R u71 Z748 71),Z6945,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1984 7),Z3595,(R (R (R Z5151 u84 84) u106 106) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5425 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,Z7436,Z1129,Z1129⟩,(R Z2453 u107 107),Z3878⟩,⟨⟨(R u71 Z322 71),(R Z5716 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1381,(R Z2875 u120 120),Z4366⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z6818,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,Z1723,Z3388,(R (R Z5036 u112 112) u114 114)⟩,⟨⟨(R u65 Z840 65),Z7055,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2021 71),Z3666,(R Z5196 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5498 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),Z7573,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2585,(R Z4095 u112 112)⟩,⟨⟨(R u7 Z339 7),Z6029,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u94 Z1475 94),(R u57 Z2947 57),(R (R Z4503 u100 100) u120 120)⟩,⟨⟨Z651,Z6885,Z651,Z651⟩,Z1831,Z3458,(R Z5080 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u114 114),Z7218,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,(R (R Z2079 u100 100) u120 120),Z3733,(R (R Z5251 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5574 u114 114) u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z7697,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,Z2741,(R (R Z4178 u84 84) u120 120)⟩,⟨⟨Z386,Z6713,Z386,Z386⟩,Z1566,(R u62 Z3181 62),(R (R Z4911 u84 84) u106 106)⟩,⟨⟨(R u7 Z710 7),Z6919,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1924,Z3524,(R (R Z5109 u84 84) u114 114)⟩,⟨⟨(R u28 Z975 28),Z7284,(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R u43 Z2212 43) u44 44),Z3776,(R Z5315 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5379 u106 106) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z7350,Z1076,Z1076⟩,(R u43 Z2408 43),Z3831⟩,⟨⟨(R u7 Z305 7),(R (R Z5684 u100 100) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u94 Z1331 94),(R u62 Z2790 62),(R Z4302 u120 120)⟩,⟨⟨(R u76 Z480 76),Z6798,(R u76 Z480 76),(R u76 Z480 76)⟩,(R u65 Z1689 65),Z3353,(R Z4991 u100 100)⟩,⟨⟨(R u32 Z761 32),Z6979,(R u32 Z761 32),(R u32 Z761 32)⟩,(R u7 Z1992 7),Z3619,(R (R Z5166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5451 u100 100) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),Z7453,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2478 u46 46) u64 64),Z3882⟩,⟨⟨(R u71 Z327 71),(R (R Z5761 u106 106) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1391 u92 92) u123 123),(R (R Z2899 u52 52) u64 64),Z4407⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z6833,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,Z1732,Z3425,(R Z5046 u114 114)⟩,⟨⟨(R u65 Z849 65),Z7063,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2036,Z3689,Z5204⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5524 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),Z7582,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u116 (R u115 Z2643 115) 116),(R Z4126 u84 84)⟩,⟨⟨(R u7 Z343 7),Z6197,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u126 (R u94 Z1533 94) 126),(R u121 Z2963 121),(R Z4623 u112 112)⟩,⟨⟨Z657,Z6889,Z657,Z657⟩,Z1879,Z3498,(R Z5087 u84 84)⟩,⟨⟨Z917,Z7229,Z917,Z917⟩,(R u57 (R u43 Z2086 43) 57),Z3754,(R Z5257 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5653 u100 100) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),Z7705,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2758,Z4211⟩,⟨⟨(R u1 Z398 1),Z6733,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1598,(R Z3232 u64 64),(R Z4917 u84 84)⟩,⟨⟨(R u7 Z719 7),Z6924,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1948 u46 46),Z3533,(R (R Z5127 u84 84) u100 100)⟩,⟨⟨Z982,Z7296,Z982,Z982⟩,(R Z2318 u46 46),Z3783,(R Z5324 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5352 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,Z7302,Z1025,Z1025⟩,Z2336,Z3818⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5660 u100 100) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1268 121),Z7775,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2769 u118 118) u125 125),Z4255⟩,⟨⟨(R u65 Z428 65),Z6759,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1604 u96 96),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4931 u114 114)⟩,⟨⟨(R u71 Z733 71),Z6932,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1971 u110 110) u118 118),Z3568,(R (R Z5137 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5404 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1098 u30 30),Z7398,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2441,Z3866⟩,⟨⟨(R u7 Z315 7),(R (R Z5692 u100 100) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u28 Z1346 28),(R Z2848 u51 51),(R Z4330 u106 106)⟩,⟨⟨(R u76 Z522 76),Z6807,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u65 Z1700 65),Z3373,(R Z4998 u100 100)⟩,⟨⟨(R Z780 u12 12),Z7004,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u71 Z2007 71),Z3645,(R (R (R Z5175 u84 84) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5470 u106 106) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),Z7463,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 (R u115 Z2544 115) 121),(R Z4051 u84 84)⟩,⟨⟨(R u71 Z332 71),(R (R Z5778 u106 106) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R u28 (R Z1418 u12 12) 28) u60 60),(R u57 Z2939 57),(R (R Z4489 u100 100) u114 114)⟩,⟨⟨Z620,Z6849,Z620,Z620⟩,(R (R (R Z1764 u100 100) u106 106) u114 114),Z3445,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨Z864,Z7074,Z864,Z864⟩,Z2047,Z3710,(R Z5225 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5539 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u32 Z1197 32),Z7602,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u115 Z2658 115),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u71 Z364 71),Z6359,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u126 (R u94 Z1546 94) 126),(R u57 (R u43 Z3030 43) 57),(R (R Z4683 u114 114) u120 120)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6895,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1900,Z3506,(R (R Z5095 u84 84) u112 112)⟩,⟨⟨(R Z943 u51 51),Z7259,(R Z943 u51 51),(R Z943 u51 51)⟩,(R (R Z2131 u106 106) u107 107),Z3760,(R Z5276 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5357 u100 100) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,Z7337,Z1046,Z1046⟩,(R (R Z2345 u110 110) u125 125),Z3824⟩,⟨⟨Z268,(R (R (R Z5666 u100 100) u106 106) u114 114),Z268,Z268⟩,⟨(R u121 Z1276 121),Z7798,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2777 62),(R Z4267 u100 100)⟩,⟨⟨Z440,Z6782,Z440,Z440⟩,(R u32 Z1614 32),Z3319,Z4948⟩,⟨⟨(R u71 Z742 71),Z6938,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1976 u110 110) u118 118),Z3589,(R (R Z5145 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5416 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1107 94),Z7418,(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R (R Z2450 u107 107) u112 112),Z3875⟩,⟨⟨(R u71 Z319 71),(R (R Z5702 u100 100) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1358,Z2865,(R Z4346 u114 114)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z6812,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,Z1712,Z3384,(R (R Z5014 u106 106) u112 112)⟩,⟨⟨(R u1 Z817 1),Z7035,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2016 71),Z3661,(R (R Z5182 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5491 u112 112) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1163 71),Z7536,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2566,(R Z4075 u100 100)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5840 u112 112) u114 114) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1470 u30 30),(R u57 Z2944 57),(R Z4500 u100 100)⟩,⟨⟨Z644,Z6858,Z644,Z644⟩,Z1819,Z3452,(R Z5072 u84 84)⟩,⟨⟨Z882,Z7173,Z882,Z882⟩,Z2055,Z3718,(R Z5247 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5562,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z7613,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,Z2732,(R (R Z4166 u84 84) u114 114)⟩,⟨⟨(R u71 Z368 71),Z6515,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u32 Z1556 32),(R u62 (R u57 Z3129 57) 62),(R Z4906 u84 84)⟩,⟨⟨(R u94 Z692 94),Z6908,(R u94 Z692 94),(R u94 Z692 94)⟩,Z1920,Z3519,(R (R Z5103 u84 84) u100 100)⟩,⟨⟨Z971,Z7265,Z971,Z971⟩,(R (R Z2162 u44 44) u46 46),Z3764,(R (R Z5300 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5375 u106 106) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1073,Z7344,Z1073,Z1073⟩,(R u43 Z2402 43),Z3828⟩,⟨⟨Z294,(R (R Z5680 u100 100) u112 112),Z294,Z294⟩,(R u28 Z1302 28),(R u62 Z2786 62),Z4283⟩,⟨⟨(R Z461 u12 12),Z6788,(R Z461 u12 12),(R Z461 u12 12)⟩,(R u1 Z1663 1),Z3328,Z4965⟩,⟨⟨(R u71 Z749 71),Z6962,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1986 7),Z3596,(R (R (R Z5154 u84 84) u106 106) u120 120)⟩⟩,⟨⟨⟨Z35,(R Z5428 u120 120),Z35,Z35⟩,⟨(R u7 Z1132 7),Z7437,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2463,Z3879⟩,⟨⟨(R u71 Z324 71),(R Z5739 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1384,Z2882,Z4367⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z6830,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,Z1724,Z3390,(R (R Z5039 u112 112) u120 120)⟩,⟨⟨(R u65 Z843 65),Z7059,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2022 71),Z3670,(R Z5198 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5507 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),Z7579,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2586 u52 52),Z4107⟩,⟨⟨(R u7 Z340 7),Z6031,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1485,(R u57 Z2948 57),Z4551⟩,⟨⟨Z652,Z6886,Z652,Z652⟩,(R (R Z1842 u44 44) u52 52),Z3470,(R (R Z5081 u84 84) u112 112)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z7221,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3735,(R (R Z5252 u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5576 u114 114),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z7699,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,Z2743,(R Z4186 u84 84)⟩,⟨⟨Z387,Z6715,Z387,Z387⟩,Z1591,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z4913 u84 84)⟩,⟨⟨(R u7 Z713 7),Z6920,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1925,Z3527,(R Z5111 u84 84)⟩,⟨⟨Z976,Z7293,Z976,Z976⟩,Z2295,Z3778,(R Z5317 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5381 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z7362,Z1077,Z1077⟩,(R u43 Z2413 43),Z3833⟩,⟨⟨(R u7 Z306 7),(R Z5686 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1338 u92 92) u122 122),(R u62 Z2792 62),(R Z4303 u120 120)⟩,⟨⟨Z493,Z6799,Z493,Z493⟩,(R u65 Z1692 65),Z3355,(R (R Z4992 u100 100) u106 106)⟩,⟨⟨(R u32 Z768 32),Z6981,(R u32 Z768 32),(R u32 Z768 32)⟩,(R u7 Z1993 7),Z3620,(R (R Z5169 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5453 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),Z7454,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3883⟩,⟨⟨(R u71 Z328 71),(R (R Z5770 u106 106) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2900 u52 52) u64 64),(R Z4411 u120 120)⟩,⟨⟨Z599,Z6834,Z599,Z599⟩,Z1734,Z3427,(R Z5058 u84 84)⟩,⟨⟨(R u65 Z851 65),Z7068,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2038,Z3691,(R Z5205 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5525 u100 100) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u32 Z1184 32),Z7587,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u116 (R u115 Z2645 115) 116),(R Z4127 u84 84)⟩,⟨⟨(R u7 Z344 7),Z6199,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u126 (R u94 Z1535 94) 126),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z4647⟩,⟨⟨Z663,Z6890,Z663,Z663⟩,Z1893,Z3500,(R Z5088 u84 84)⟩,⟨⟨Z938,Z7239,Z938,Z938⟩,(R u57 Z2089 57),Z3756,(R Z5262 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5655 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),Z7707,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2761,Z4223⟩,⟨⟨(R u65 Z415 65),Z6753,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1600 u96 96),(R Z3233 u64 64),(R (R Z4918 u84 84) u120 120)⟩,⟨⟨(R u7 Z720 7),Z6925,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1949 u46 46),Z3534,(R (R (R Z5128 u84 84) u100 100) u106 106)⟩,⟨⟨(R u28 Z984 28),Z7298,(R u28 Z984 28),(R u28 Z984 28)⟩,(R Z2319 u46 46),Z3801,(R Z5328 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5353 u100 100) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1028,Z7327,Z1028,Z1028⟩,Z2339,Z3821⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5662 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1270 121),Z7777,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2770 u118 118) u125 125),Z4259⟩,⟨⟨(R u65 Z430 65),Z6764,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1605,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4934 u120 120)⟩,⟨⟨(R u71 Z736 71),Z6933,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1973 u118 118),Z3570,(R (R Z5138 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5405 u114 114) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1100 u30 30),Z7400,(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2443,Z3868⟩,⟨⟨(R u7 Z316 7),(R (R Z5694 u100 100) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u28 Z1347 28),(R Z2850 u51 51),Z4339⟩,⟨⟨(R u76 Z525 76),Z6809,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u65 Z1701 65),Z3375,(R (R Z4999 u100 100) u120 120)⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z7006,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R u71 Z2010 71),Z3649,(R (R Z5177 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5472 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),Z7469,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 (R u115 Z2547 115) 121),Z4059⟩,⟨⟨(R u71 Z333 71),(R (R Z5783 u106 106) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1447,(R u57 Z2941 57),(R (R Z4490 u100 100) u114 114)⟩,⟨⟨Z621,Z6851,Z621,Z621⟩,Z1765,Z3446,(R (R Z5067 u84 84) u114 114)⟩,⟨⟨Z875,Z7075,Z875,Z875⟩,Z2050,Z3712,(R Z5228 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5544 u106 106) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u32 Z1200 32),Z7604,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R (R u115 Z2665 115) u123 123),(R (R Z4150 u84 84) u106 106)⟩,⟨⟨(R u71 Z365 71),Z6413,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1553,(R u57 Z3031 57),(R Z4711 u120 120)⟩,⟨⟨Z680,Z6896,Z680,Z680⟩,Z1902,Z3509,(R (R Z5096 u84 84) u114 114)⟩,⟨⟨(R u115 Z958 115),Z7260,(R u115 Z958 115),(R u115 Z958 115)⟩,Z2145,Z3761,(R (R Z5292 u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5359 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1049,Z7338,Z1049,Z1049⟩,(R (R Z2346 u110 110) u125 125),Z3825⟩,⟨⟨Z269,(R (R Z5668 u100 100) u106 106),Z269,Z269⟩,⟨(R u121 Z1277 121),Z7809,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2780 62),Z4271⟩,⟨⟨Z450,Z6784,Z450,Z450⟩,(R u32 (R u28 Z1623 28) 32),Z3322,(R Z4949 u120 120)⟩,⟨⟨(R u71 Z745 71),Z6939,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1977,Z3591,(R (R Z5149 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5421 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1119 94),Z7425,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R Z2451 u112 112),Z3876⟩,⟨⟨(R u71 Z320 71),(R Z5704 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1378,Z2866,(R Z4347 u114 114)⟩,⟨⟨(R u76 Z577 76),Z6813,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1714,Z3385,(R (R Z5015 u106 106) u114 114)⟩,⟨⟨(R u1 Z821 1),Z7044,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u71 Z2018 71),Z3663,(R (R Z5187 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5493 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1165 71),Z7567,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2581 u52 52),(R Z4083 u106 106)⟩,⟨⟨(R u7 Z337 7),(R (R Z5842 u112 112) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1471 u30 30),(R u57 Z2945 57),(R (R Z4501 u100 100) u120 120)⟩,⟨⟨Z646,Z6875,Z646,Z646⟩,Z1822,Z3455,(R (R Z5076 u84 84) u100 100)⟩,⟨⟨Z885,Z7179,Z885,Z885⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3719,(R (R Z5248 u100 100) u106 106)⟩⟩,⟨⟨⟨Z164,(R Z5571 u112 112),Z164,Z164⟩,⟨(R (R Z1231 u84 84) u120 120),Z7624,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2735,(R Z4174 u84 84)⟩,⟨⟨(R u71 Z369 71),Z6589,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u32 Z1557 32),(R u62 (R u57 Z3130 57) 62),(R Z4907 u84 84)⟩,⟨⟨Z705,Z6917,Z705,Z705⟩,Z1922,Z3521,(R (R Z5105 u84 84) u106 106)⟩,⟨⟨(R u28 Z972 28),Z7267,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u43 Z2207 43),Z3773,(R Z5307 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5376 u106 106) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1074,Z7347,Z1074,Z1074⟩,Z2404,Z3829⟩,⟨⟨Z296,(R (R Z5681 u100 100) u114 114),Z296,Z296⟩,(R Z1313 u30 30),(R u62 Z2787 62),(R Z4286 u112 112)⟩,⟨⟨(R u76 Z469 76),Z6793,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u1 Z1666 1),Z3335,(R Z4967 u100 100)⟩,⟨⟨(R u71 Z751 71),Z6973,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1987 7),Z3613,(R (R Z5156 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5447 u100 100) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),Z7439,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3880⟩,⟨⟨(R u71 Z325 71),(R (R Z5740 u114 114) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R Z1389 u92 92) u123 123),Z2888,Z4391⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z6831,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,Z1726,Z3415,(R Z5043 u114 114)⟩,⟨⟨(R u65 Z845 65),Z7060,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2023 71),Z3675,(R Z5201 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5521 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z7580,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u116 (R u115 Z2640 115) 116),Z4119⟩,⟨⟨(R u7 Z341 7),Z6097,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1487,(R u121 Z2961 121),(R Z4559 u106 106)⟩,⟨⟨Z653,Z6887,Z653,Z653⟩,(R (R Z1844 u44 44) u52 52),Z3475,(R (R Z5082 u84 84) u114 114)⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z7222,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3739,(R Z5254 u100 100)⟩⟩,⟨⟨⟨Z194,(R Z5581 u120 120),Z194,Z194⟩,⟨Z1235,Z7700,Z1235,Z1235⟩,Z2744,(R Z4187 u84 84)⟩,⟨⟨(R u1 Z389 1),Z6716,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1592,Z3211,(R (R Z4914 u84 84) u112 112)⟩,⟨⟨(R u7 Z714 7),Z6921,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1928,Z3528,(R (R Z5112 u84 84) u120 120)⟩,⟨⟨(R u28 Z978 28),Z7294,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2310,Z3780,(R Z5320 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5397 u112 112) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z7364,Z1079,Z1079⟩,(R u43 Z2418 43),Z3837⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5687 u100 100) u112 112) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1341,Z2825,Z4311⟩,⟨⟨(R u43 Z506 43),Z6801,(R u43 Z506 43),(R u43 Z506 43)⟩,(R u65 Z1694 65),Z3357,(R Z4994 u100 100)⟩,⟨⟨(R u32 Z772 32),Z6987,(R u32 Z772 32),(R u32 Z772 32)⟩,(R u7 Z1995 7),Z3635,(R Z5171 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5461 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),Z7458,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2507,Z3884⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5771 u106 106) u112 112) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u32 (R u28 Z1395 28) 32),(R Z2902 u64 64),Z4419⟩,⟨⟨Z609,Z6836,Z609,Z609⟩,(R (R (R Z1759 u100 100) u106 106) u114 114),Z3428,(R (R Z5061 u84 84) u100 100)⟩,⟨⟨(R u65 Z853 65),Z7069,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2041,Z3696,Z5207⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5526 u100 100) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u32 Z1193 32),Z7598,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u116 (R u115 Z2646 115) 116),(R Z4130 u84 84)⟩,⟨⟨(R u71 Z361 71),Z6245,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u126 (R u94 Z1536 94) 126),(R u62 (R u57 Z2970 57) 62),(R Z4659 u112 112)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6892,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1894,Z3501,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R Z940 u51 51),Z7240,(R Z940 u51 51),(R Z940 u51 51)⟩,(R u57 (R u43 Z2095 43) 57),Z3757,(R Z5265 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5656 u100 100) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1253 57),Z7713,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2764,(R Z4227 u112 112)⟩,⟨⟨(R u65 Z418 65),Z6755,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1601 u96 96),(R Z3234 u64 64),(R Z4920 u84 84)⟩,⟨⟨(R u7 Z722 7),Z6926,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1950 u46 46),Z3546,(R (R (R Z5131 u84 84) u100 100) u112 112)⟩,⟨⟨(R u28 Z987 28),Z7299,(R u28 Z987 28),(R u28 Z987 28)⟩,(R Z2320 u46 46),Z3805,(R Z5330 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5355 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,Z7332,Z1032,Z1032⟩,(R (R Z2342 u110 110) u125 125),Z3822⟩,⟨⟨Z247,(R (R Z5664 u100 100) u106 106),Z247,Z247⟩,⟨(R u121 Z1271 121),Z7779,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2771 u125 125),(R Z4265 u100 100)⟩,⟨⟨(R u65 Z431 65),Z6779,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u32 (R u28 Z1611 28) 32),(R (R Z3263 u123 123) u125 125),(R Z4940 u100 100)⟩,⟨⟨(R u71 Z739 71),Z6935,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1974 u110 110) u118 118),Z3581,(R (R Z5141 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5407 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1102 u30 30),Z7406,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R (R Z2448 u107 107) u112 112),Z3873⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5695 u100 100) u114 114) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u28 Z1349 28),(R Z2851 u51 51),(R Z4342 u112 112)⟩,⟨⟨Z531,Z6810,Z531,Z531⟩,(R u65 Z1703 65),Z3376,(R Z5001 u100 100)⟩,⟨⟨Z811,Z7028,Z811,Z811⟩,(R u71 Z2012 71),Z3651,(R (R Z5179 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5487,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1158 71),Z7490,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 (R u115 Z2548 115) 121),Z4063⟩,⟨⟨Z334,(R (R Z5787 u106 106) u120 120),Z334,Z334⟩,Z1461,(R u57 Z2942 57),(R (R Z4492 u100 100) u114 114)⟩,⟨⟨Z625,Z6853,Z625,Z625⟩,(R Z1788 u51 51),Z3447,(R Z5069 u84 84)⟩,⟨⟨Z877,Z7077,Z877,Z877⟩,Z2052,Z3713,(R Z5229 u114 114)⟩⟩,⟨⟨⟨Z141,(R (R Z5548 u106 106) u120 120),Z141,Z141⟩,⟨Z1205,Z7605,Z1205,Z1205⟩,Z2719,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u71 Z366 71),Z6415,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u32 Z1554 32),(R u57 (R u43 Z3034 43) 57),(R Z4727 u120 120)⟩,⟨⟨(R u94 Z681 94),Z6898,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1905,Z3514,(R (R Z5099 u84 84) u120 120)⟩,⟨⟨(R u115 Z961 115),Z7262,(R u115 Z961 115),(R u115 Z961 115)⟩,(R (R Z2157 u44 44) u46 46),Z3762,(R (R Z5295 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5360 u100 100) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1070,Z7340,Z1070,Z1070⟩,(R Z2347 u125 125),Z3826⟩,⟨⟨Z270,(R (R (R Z5669 u100 100) u106 106) u120 120),Z270,Z270⟩,⟨Z1282,Z7824,Z1282,Z1282⟩,(R u62 Z2781 62),(R Z4274 u106 106)⟩,⟨⟨Z458,Z6785,Z458,Z458⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z3323,Z4952⟩,⟨⟨(R u71 Z746 71),Z6941,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1981 7),Z3594,(R (R (R Z5150 u84 84) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5424 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1125 u118 118),Z7435,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R Z2452 u107 107) u112 112),Z3877⟩,⟨⟨(R u71 Z321 71),(R (R Z5710 u106 106) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1379,(R u115 Z2868 115),(R Z4358 u120 120)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z6817,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,Z1720,Z3386,(R (R Z5018 u106 106) u120 120)⟩,⟨⟨(R u1 Z823 1),Z7054,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2019 71),Z3665,(R (R Z5191 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5496 u114 114) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),Z7569,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2582 u52 52),Z4091⟩,⟨⟨(R u7 Z338 7),(R (R Z5857 u114 114) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1472 u30 30),(R u57 Z2946 57),(R (R Z4502 u100 100) u120 120)⟩,⟨⟨Z649,Z6884,Z649,Z649⟩,Z1825,Z3456,(R (R Z5078 u84 84) u106 106)⟩,⟨⟨(R Z911 u84 84),Z7193,(R Z911 u84 84),(R Z911 u84 84)⟩,(R (R Z2078 u100 100) u112 112),Z3722,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5573 u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1232 u96 96) u120 120),Z7655,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2740,(R Z4176 u84 84)⟩,⟨⟨(R u71 Z370 71),Z6611,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u32 Z1560 32),(R u62 (R u57 Z3131 57) 62),(R (R Z4909 u84 84) u100 100)⟩,⟨⟨(R u7 Z707 7),Z6918,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1923,Z3522,(R (R Z5108 u84 84) u112 112)⟩,⟨⟨Z973,Z7273,Z973,Z973⟩,(R (R u43 Z2210 43) u44 44),Z3775,(R Z5311 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5378 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,Z7348,Z1075,Z1075⟩,(R u43 Z2407 43),Z3830⟩,⟨⟨(R u7 Z302 7),(R Z5683 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1322,(R u62 Z2789 62),(R Z4290 u114 114)⟩,⟨⟨(R u76 Z478 76),Z6795,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u1 Z1672 1),Z3351,Z4978⟩,⟨⟨Z758,Z6976,Z758,Z758⟩,(R u7 Z1990 7),Z3615,(R (R Z5165 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5448 u100 100) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),Z7441,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3881⟩,⟨⟨(R u71 Z326 71),(R Z5747 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1390 u92 92) u123 123),Z2894,(R Z4399 u114 114)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z6832,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,Z1729,Z3422,(R (R Z5044 u114 114) u120 120)⟩,⟨⟨(R u65 Z847 65),Z7061,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2030,Z3677,(R Z5202 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5522 u100 100) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),Z7581,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u116 (R u115 Z2642 115) 116),(R Z4123 u84 84)⟩,⟨⟨(R u7 Z342 7),Z6099,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1499 u125 125),(R u121 Z2962 121),(R Z4587 u106 106)⟩,⟨⟨Z654,Z6888,Z654,Z654⟩,Z1871,Z3495,(R (R Z5085 u84 84) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u114 114),Z7224,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,Z2083,Z3741,(R (R Z5255 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5583,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),Z7702,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2757,Z4195⟩,⟨⟨(R u1 Z392 1),Z6732,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1597,Z3231,(R (R Z4915 u84 84) u114 114)⟩,⟨⟨(R u7 Z716 7),Z6923,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1937,Z3531,(R Z5114 u84 84)⟩,⟨⟨(R u28 Z981 28),Z7295,(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z2316 u46 46),Z3782,(R Z5321 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5399 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1089,Z7389,Z1089,Z1089⟩,(R u43 Z2420 43),Z3854⟩,⟨⟨(R u7 Z310 7),(R (R Z5689 u100 100) u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,(R u28 Z1343 28),Z2827,Z4315⟩,⟨⟨(R u43 Z512 43),Z6803,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u65 Z1695 65),Z3359,(R (R Z4995 u100 100) u112 112)⟩,⟨⟨Z773,Z6989,Z773,Z773⟩,(R u7 Z1996 7),Z3642,(R (R (R Z5172 u84 84) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5466 u106 106) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),Z7460,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2512 57),Z3885⟩,⟨⟨(R u71 Z330 71),(R (R Z5773 u106 106) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u32 (R u28 Z1399 28) 32),(R (R Z2903 u52 52) u64 64),(R (R Z4485 u100 100) u112 112)⟩,⟨⟨Z615,Z6838,Z615,Z615⟩,(R (R Z1761 u100 100) u114 114),Z3430,(R (R Z5063 u84 84) u106 106)⟩,⟨⟨(R u65 Z854 65),Z7071,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2042,Z3707,(R Z5219 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5528 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1195,Z7599,Z1195,Z1195⟩,(R u116 (R u115 Z2649 115) 116),(R Z4131 u84 84)⟩,⟨⟨(R u71 Z362 71),Z6305,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u126 (R u94 Z1544 94) 126),(R u62 (R u57 Z2971 57) 62),(R (R Z4663 u112 112) u120 120)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6893,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1895,Z3503,(R (R Z5092 u84 84) u106 106)⟩,⟨⟨(R Z941 u51 51),Z7241,(R Z941 u51 51),(R Z941 u51 51)⟩,(R u121 Z2126 121),Z3758,(R (R Z5270 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5657 u100 100) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1254 57),Z7769,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R Z2766 u118 118) u125 125),(R Z4243 u120 120)⟩,⟨⟨(R u65 Z424 65),Z6756,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1602 u96 96),Z3257,(R Z4925 u100 100)⟩,⟨⟨(R u7 Z723 7),Z6927,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1951,Z3550,(R (R (R Z5132 u84 84) u100 100) u114 114)⟩,⟨⟨(R Z993 u52 52),Z7300,(R Z993 u52 52),(R Z993 u52 52)⟩,Z2332,Z3806,(R Z5334 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17278 ok17278)
