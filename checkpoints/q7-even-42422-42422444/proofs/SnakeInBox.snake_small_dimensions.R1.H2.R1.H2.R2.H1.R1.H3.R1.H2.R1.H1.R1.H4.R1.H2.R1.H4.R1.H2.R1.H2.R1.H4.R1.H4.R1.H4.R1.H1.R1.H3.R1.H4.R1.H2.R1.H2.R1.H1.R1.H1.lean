import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s34124 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 864776895194464284) (lf 12013854883) (lf 12013854883)) (node (lf 46734143692867) (lf 1117018059967332424) (lf 46734143692867) (lf 46734143692867)) (node (lf 1603336999258325028) (lf 8560054939110678544396) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1138699) (lf 3228009) (lf 1138699) (lf 1138699)) (node (lf 1351104630041640972) (lf 14362001480) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129207314768067) (lf 1103478675661520916) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098570) (lf 8191237156723686408214) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1204243) (lf 864785695515344940) (lf 1204243) (lf 1204243)) (node (lf 6863008549520194945170) (lf 7822284277342989189172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 7231799291609604079624) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007253) (lf 7231952430489609371686) (lf 2007253) (lf 2007253))) (node (node (lf 85231410240267290920763402) (lf 981896874993221643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11584834533905444192282) (lf 1026922976333332538) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610379350219) (lf 7969876220142187741192) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293453) (lf 8191327255104513048646) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597573) (lf 3260743) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 9150548916650155622428) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1026932878448541828) (lf 963886876006727764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808365607) (lf 6789095454835348815892) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 136353804124246) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 112713566560397) (lf 1103490771363348516) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071985919098699946) (lf 8560117997202043240474) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10182836931262867980292) (lf 981883680853491723) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638441930775) (lf 954862084565925940) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 828737101985218568) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 8560081977201117233194) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236565) (lf 1035945568885194763) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893935505438) (lf 954868679756546112) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1810645) (lf 5682263784414951669772) (lf 1810645) (lf 1810645)) (lf 3326231))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 136350985551916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035941177349128326) (lf 9150639020528540401750) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 7453367392674450538516) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385055) (lf 112159246352395) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 9150404810258172526636) (lf 11745452199) (lf 11745452199)) (node (lf 1695943) (lf 1103500669115629636) (lf 1695943) (lf 1695943)) (node (lf 16040943847) (lf 1044928579017981984) (lf 16040943847) (lf 16040943847))) (node (node (lf 10256632915856606773254) (lf 102263910432826) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 9150422830154240180278) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 6789149491433807593480) (lf 135804653068439) (lf 135804653068439)) (node (lf 16376496348) (lf 7969885249331675054128) (lf 16376496348) (lf 16376496348))) (node (node (lf 4228128799) (lf 126451354222603) (lf 4228128799) (lf 4228128799)) (node (lf 12819325087) (lf 963875880890449984) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 675616912067182604) (lf 14967038159) (lf 14967038159)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3490139) (lf 1105927) (lf 1105927)) (node (lf 102816082649251) (lf 105565599039546) (lf 102816082649251) (lf 102816082649251)) (node (lf 1663051) (lf 1103473177297993736) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 7969687076654419230742) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695903) (lf 12885426187) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 9150548925446248644652) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151171) (lf 6789032397843495747592) (lf 5839151171) (lf 5839151171)) (node (lf 811059) (lf 6789149506826970382372) (lf 811059) (lf 811059))) (node (node (lf 12416376969) (lf 112155286896651) (lf 12416376969) (lf 12416376969)) (node (lf 1405189058732695604) (lf 963870383332311094) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 16711885015) (lf 7231916385199915925512) (lf 16711885015) (lf 16711885015)) (node (lf 3227907) (lf 7969885257028256448574) (lf 3227907) (lf 3227907))) (node (node (lf 10625612834976808796176) (lf 128653330300956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 112157702848584) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 891789696731185164) (lf 7181492323) (lf 7181492323)) (lf 3522861)))) (node (node (node (node (lf 155655) (lf 3506491) (lf 155655) (lf 155655)) (node (lf 8338730055520019054755) (lf 954848888547246108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1117021358502264904) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 8191147079233580695564) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 614411) (lf 3441003) (lf 614411) (lf 614411)) (node (lf 130304007577771) (lf 917576) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634058124478159274122) (lf 1103509461987557396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355938164155175485482) (lf 8560181045397803286550) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10134659219) (lf 981879282806915083) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 864790092018352180) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 8559964864919107715080) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147479) (lf 8191183122324250886182) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407194837147) (lf 1117004865827602443) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 1116994970222919738) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 7453376393276635529224) (lf 122610245066907) (lf 122610245066907)) (lf 3244303))) (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1053928082228723740) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 9150611997831264501844) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 7969687075554907602964) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112710479093893) (lf 3539315) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (node (lf 14832738445) (lf 1103489671985922086) (lf 14832738445) (lf 14832738445)) (node (lf 15906676941) (lf 8560172040397571784730) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147925139) (lf 1116991672695062580) (lf 12147925139) (lf 12147925139)) (node (lf 65425170161703) (lf 9150548929844295155764) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641372183) (lf 909801896485847048) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121032793) (lf 7969876238833885413418) (lf 8121032793) (lf 8121032793))) (node (node (lf 1279039888305635348) (lf 1117010364392734806) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691405487) (lf 1035933474257174592) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832803997) (lf 6272559594774731063308) (lf 14832803997) (lf 14832803997)) (lf 3277083))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 1117012562409291866) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266394310) (lf 8191246162823429537812) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187979) (lf 819740903416971292) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 8633941012189639344172) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 1103509465611436106) (lf 14966972619) (lf 14966972619)) (node (lf 16040911055) (lf 972874282441244704) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546408279781031942) (lf 954868679756480523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 8633941017687197483062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 7453232278088559411208) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16040845503) (lf 8781532985775163473976) (lf 16040845503) (lf 16040845503))) (node (node (lf 6375596059) (lf 128650377510923) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 9150566950839874437184) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 6125012663782550487052) (lf 1826975) (lf 1826975)) (lf 3309863))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 136351925076026) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979639883) (lf 1103489669972656136) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 1044917583901622294) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140957193) (lf 13690830859) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 9150620983040286703660) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 7969624018563054534664) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 7969759141945038684196) (lf 2007267) (lf 2007267))) (node (node (lf 14563844233) (lf 117656804573256) (lf 14563844233) (lf 14563844233)) (node (lf 12953526453) (lf 9150611981338590085174) (lf 12953526453) (lf 12953526453)) (node (lf 1777877) (lf 7010591485112017682440) (lf 1777877) (lf 1777877)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163))) (node (node (lf 1297071879269613584) (lf 774704905331245084) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 13356277955) (lf 1035944469373550664) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 6272631652368769122316) (lf 15369789603) (lf 15369789603)) (lf 3260721)))) (node (node (node (node (lf 286739) (lf 3277119) (lf 286739) (lf 286739)) (node (lf 55528357404677) (lf 85769423749148) (lf 55528357404677) (lf 55528357404677)) (node (lf 125907840311491) (lf 963882477960216652) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 8191210129628363997196) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1663115) (lf 3162479) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 13691125836) (lf 97318390243469) (lf 97318390243469)) (node (lf 182524098199564) (lf 1103490770692259866) (lf 182524098199564) (lf 182524098199564)) (node (lf 131407411962059) (lf 882790193923620890) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403111059) (lf 1116987274648551468) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 981883680853655604) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237829) (lf 7305604282303086018568) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 7305793449980110340134) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073901723) (lf 1026937272333533268) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816283967642) (lf 9150539925943575281722) (lf 102816283967642) (lf 102816283967642)) (node (lf 999920078253867162) (lf 8781541966586139164680) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178773))) (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 105564659515436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687899719) (lf 9150639019429028773972) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 882786895388737556) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 136354877866086) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 1103483075587145776) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 792723697592205344) (lf 1957999) (lf 1957999))) (node (node (lf 14295474325) (lf 981884780365135883) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091751) (lf 1026919678603984948) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 6272631650169745866760) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531563521933528) (lf 7231952435987167510576) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86321998758028) (lf 1053962166686400523) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115691372703) (lf 918839884616663104) (lf 106115691372703) (lf 106115691372703)) (node (lf 1576312102422495262) (lf 7231790286609372577804) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 3473693))) (node (node (node (lf 11074084997) (lf 3178841) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 105565330604086) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964745) (lf 1117018059967430756) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 8191327227616722354196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695889) (lf 1116978478823964700) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 981879282807144492) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 5460866824533992112136) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913457) (lf 1044939574134423584) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429708439) (lf 1035933474257109003) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651826838) (lf 954863182198407222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 6789167505832317108232) (lf 48934106603593) (lf 48934106603593)) (node (lf 15973728446) (lf 8560181064089500958776) (lf 15973728446) (lf 15973728446))) (node (node (lf 10671579287) (lf 136348502524016) (lf 10671579287) (lf 10671579287)) (node (lf 4362592289) (lf 9150620994035402981440) (lf 4362592289) (lf 4362592289)) (node (lf 14967087321) (lf 7305604284502109274124) (lf 14967087321) (lf 14967087321)) (lf 3244331))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 8633913991695749628042) (lf 117660629778496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291233317385788735498) (lf 1103503963624030216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080093924) (lf 6789194535126662774806) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473609) (lf 15704342539) (lf 3288473609) (lf 3288473609)) (node (lf 12550840499) (lf 819754093060210740) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 6124985639985762959368) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 8560081973902582349860) (lf 2023635) (lf 2023635))) (node (node (lf 118757323341960) (lf 128649974579211) (lf 118757323341960) (lf 118757323341960)) (node (lf 1116998273120780468) (lf 9150639002936354357302) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 52232909905995) (lf 8560117987306438590472) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227913) (lf 8781560013969997512772) (lf 3227913) (lf 3227913))) (node (node (lf 3422855203) (lf 6863008536317934354460) (lf 3422855203) (lf 3422855203)) (node (lf 13624729795) (lf 117655261069384) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 6789149493632830849036) (lf 15772442819) (lf 15772442819)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 9150503880653881835548) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 1035940071998275660) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 8560172032700990390284) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3342703) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 128657088397396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14832738507) (lf 134703462531104) (lf 14832738507) (lf 14832738507)) (node (lf 1071986469458690250) (lf 6272640667264605274138) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14161240211) (lf 864790093561856052) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 918833287546896436) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406036) (lf 738665108095631368) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130743) (lf 7969885243834116915238) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618172539944263818) (lf 116557293158484) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576148511) (lf 9150620990736868098106) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810651) (lf 8560262102494514708488) (lf 1810651) (lf 1810651)) (lf 3211543))) (node (node (node (lf 872488965) (lf 3440973) (lf 872488965) (lf 872488965)) (node (lf 127005338427555) (lf 125355869110316) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 9150611998930776129622) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 8191093040436098662420) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385041) (lf 3219847) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 810742498443296812) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 1103490772705525816) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 882796790993436704) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670533) (lf 1116992772206690358) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 1053941276368257076) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976631447) (lf 7453223270889304653832) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121530463204868280) (lf 7453367408067613327408) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 120956816359564) (lf 125351842578443) (lf 120956816359564) (lf 120956816359564)) (node (lf 105015911309487) (lf 8634031095177303195712) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070935) (lf 8191020978444014092300) (lf 14967070935) (lf 14967070935)) (lf 3244321))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 126456051843126) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 1103463281693196296) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 693636808134836246) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302663) (lf 12080021515) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 954857686519414828) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 6051162634893771505672) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 1044942872669356064) (lf 974947) (lf 974947))) (node (node (lf 7896026205551422750854) (lf 105562445316160) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524279136309) (lf 9150503894947532996662) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549287205854937160) (lf 7969759126551875895304) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 925761) (lf 7305793463174249873470) (lf 925761) (lf 925761))) (node (node (lf 14966579351) (lf 100066027552796) (lf 14966579351) (lf 14966579351)) (node (lf 12953567416) (lf 954875276826345544) (lf 12953567416) (lf 12953567416)) (node (lf 14899970264) (lf 747674506507845644) (lf 14899970264) (lf 14899970264)) (lf 3375405))) (node (node (node (lf 9740205138888510980100) (lf 3506533) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 12885819456) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206375243971) (lf 1103489670241091596) (lf 129206375243971) (lf 129206375243971)) (node (lf 16644907238) (lf 8560117995003019984918) (lf 16644907238) (lf 16644907238))) (node (node (lf 1187981) (lf 16643981319) (lf 1187981) (lf 1187981)) (node (lf 12282388643) (lf 819754095744565300) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 8559955857719852957704) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 7969885242734605287460) (lf 1728691) (lf 1728691))) (node (node (lf 118759605043336) (lf 136347495497739) (lf 118759605043336) (lf 118759605043336)) (node (lf 32439015923739) (lf 918836583665827898) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275482) (lf 7969849198544423469064) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178765) (lf 8560289157077627813956) (lf 3178765) (lf 3178765))) (node (node (lf 11476967587) (lf 819740901605031964) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 119854284357704) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 8560036924712169029644) (lf 55531981545509) (lf 55531981545509)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 8412580074508629049372) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 126451354222664) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727093284) (lf 6789194529629104635916) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 106507) (lf 3309929) (lf 106507) (lf 106507)) (node (lf 1351106279510409228) (lf 15301640264) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8043708269824413548682) (lf 1103489670777962516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545429098538) (lf 8560172038198548529174) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1543675923) (lf 94567060275244) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 7896071253637961613364) (lf 1482805) (lf 1482805)) (node (lf 1531272257522516036) (lf 7305586267904576503816) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007221) (lf 7305739406784581795878) (lf 2007221) (lf 2007221))) (node (node (lf 85232590831888008332066826) (lf 1026932874287022156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 1035930175722291258) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350171) (lf 8191237149027105013768) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326221) (lf 8560262136579375169606) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049378) (lf 981870488190664732) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276495052932) (lf 9150548947436481200212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 65428391780423) (lf 7231817312605183361044) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 126458467762266) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 1103500666968145956) (lf 14832738501) (lf 14832738501)) (node (lf 15906726117) (lf 7305793443383040573466) (lf 15906726117) (lf 15906726117))) (node (node (lf 10182981046450943836164) (lf 98963563118599) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772698647) (lf 9150539922645040398388) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721031) (lf 855758700152094728) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 7305739408983605051434) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236557) (lf 1053959967663112203) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 963875879145504832) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1810637) (lf 666609712812425228) (lf 1810637) (lf 1810637)) (lf 3162395))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 100067638165556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 1117010363386036310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941351) (lf 7969876226739257507860) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647199) (lf 116557292929035) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 864785691287486508) (lf 12819226795) (lf 12819226795)) (node (lf 1827023) (lf 1103509465208782916) (lf 1827023) (lf 1827023)) (node (lf 131407411994831) (lf 828759092217905184) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256777031044682629126) (lf 1116994971498381370) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 864791188845625398) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 7010510420318724866056) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577847519) (lf 8560145035292481929272) (lf 16577847519) (lf 16577847519))) (node (node (lf 6375612447) (lf 1117019159478976523) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 9150548936441364922432) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 6051207673089068548108) (lf 1827031) (lf 1827031)) (lf 3211559))) (node (node (node (lf 73735) (lf 3539291) (lf 73735) (lf 73735)) (node (lf 129204361715875) (lf 12482838586) (lf 129204361715875) (lf 129204361715875)) (node (lf 50033081294923) (lf 1103478674856214536) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642341) (lf 855766396733489174) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695919) (lf 12886040640) (lf 1695919) (lf 1695919)) (node (lf 105564995960976) (lf 981879284283686956) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839151123) (lf 7231754255613330292744) (lf 5839151123) (lf 5839151123)) (node (lf 679987) (lf 7231889378995314442276) (lf 679987) (lf 679987))) (node (node (lf 14563860617) (lf 116553870278663) (lf 14563860617) (lf 14563860617)) (node (lf 12416639157) (lf 9150548930943806783542) (lf 12416639157) (lf 12416639157)) (node (lf 1777879) (lf 7305703361494888349704) (lf 1777879) (lf 1777879)) (node (lf 3252619) (lf 7453376426261984362564) (lf 3252619) (lf 3252619))) (node (node (lf 1297054836638056464) (lf 10469900316) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4765294659) (lf 1117004865827602504) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 972854491231813644) (lf 15504023779) (lf 15504023779)) (lf 3178801)))) (node (node (node (node (lf 155659) (lf 3522875) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 963856087936204828) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 136347495825480) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 8560081960708442816524) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1155211) (lf 3457387) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 16643981384) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1103472078725873686) (lf 1679437) (lf 1679437)) (node (lf 131407546245323) (lf 738675003700281370) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10403094675) (lf 94567060602924) (lf 10403094675) (lf 10403094675)) (node (lf 1387139475112755220) (lf 9150449850652492824628) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311307530437) (lf 693629111553441800) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 8560118003799113007142) (lf 8121147447) (lf 8121147447))) (node (node (lf 102814874558611) (lf 1117004867103031372) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155454634) (lf 7822338323837052616762) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245001371) (lf 7969885227341442498568) (lf 122610245001371) (lf 122610245001371)) (lf 3260687))) (node (node (node (lf 1335435) (lf 3162443) (lf 1335435) (lf 1335435)) (node (lf 1026919682631049348) (lf 1116978477548830748) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 47833655337027) (lf 1035944470044786772) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608643271) (lf 8191048004439824875540) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 15301738596) (lf 7449485359) (lf 7449485359)) (node (lf 15906480269) (lf 1103503965637296166) (lf 15906480269) (lf 15906480269)) (node (lf 15906676909) (lf 7969885237237047148570) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295408787) (lf 1116991672963498036) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 981883682330198068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 972852292208558088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121032761) (lf 8560172049193664806954) (lf 8121032761) (lf 8121032761))) (node (node (lf 1279038238836817932) (lf 1117010364661170262) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405471) (lf 1053947873035092032) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832738461) (lf 6493920523659648335884) (lf 14832738461) (lf 14832738461)) (lf 3293467))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 125356405981236) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259987013) (lf 9150621013826612281444) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 8560181044298291658772) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187975) (lf 864776894657298443) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 864785693971841068) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 1103509466550960216) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 1044931877552914464) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159251) (lf 963875882433953856) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 864791191529979958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 7969741112153366380552) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16510730462) (lf 7453376419664914595896) (lf 16510730462) (lf 16510730462))) (node (node (lf 4228112407) (lf 1117021359509012586) (lf 4228112407) (lf 4228112407)) (node (lf 35738356228145) (lf 1026926275673751616) (lf 35738356228145) (lf 35738356228145)) (node (lf 14967070935) (lf 6272586616372495335436) (lf 14967070935) (lf 14967070935)) (lf 3326247))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 8633859947400709554314) (lf 12885491776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99739700883462732043010058) (lf 1103490769484300296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282160193960349040712) (lf 7231862349700968775702) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2214731789) (lf 14227767307) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 1053936878321745964) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 8190984947447971807240) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 8560054952304818077732) (lf 2007251) (lf 2007251))) (node (node (lf 14564139157) (lf 125353386082376) (lf 14564139157) (lf 14564139157)) (node (lf 136902151184565) (lf 1035927977370370102) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711885013) (lf 7231952413996934955016) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 8781541999571487998020) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 9150359765465805717532) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 116555749425224) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 6493992581253686394892) (lf 15772475619) (lf 15772475619)) (lf 3309873)))) (node (node (node (node (lf 548883) (lf 3309887) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 1116978477548503068) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182403) (lf 9150548943038434689100) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003056068993060733092) (lf 7305793435686459179020) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155085) (lf 3260783) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 136353133035596) (lf 130304007577765) (lf 130304007577765)) (node (lf 1495237412451287052) (lf 1103509462390210586) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962027) (lf 891797393312579610) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013723795) (lf 1116987273641295883) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 98963563282484) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311307415701) (lf 7453178234893030866952) (lf 119311307415701) (lf 119311307415701)) (node (lf 2040055) (lf 7969876236634862157862) (lf 2040055) (lf 2040055))) (node (node (lf 120409073868947) (lf 1026937269984591883) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 963872582355566650) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253801626) (lf 7969903241739952013320) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195157))) (node (node (node (lf 1597603) (lf 3293515) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 11543314476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98530627489893313900199942) (lf 1117009263874408532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 891794094777696276) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046286980976582794) (lf 3473785) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 15704391786) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 1103489672657010736) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929895) (lf 855774093314916384) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12147925125) (lf 1035927976698888203) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091735) (lf 9150611980239078457396) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 6493992579054663139336) (lf 135804250415303) (lf 135804250415303)) (node (lf 1121531563521933496) (lf 7305739412282139934768) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120956816408724) (lf 119855828041818) (lf 120956816408724) (lf 120956816408724)) (node (lf 12953575607) (lf 9150503900445091135552) (lf 12953575607) (lf 12953575607)) (node (lf 1576312102422429726) (lf 7305577262904345001996) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3490077))) (node (node (node (lf 13221568645) (lf 3227993) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 12214403126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 1053968764158951526) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870067985174806694) (lf 8560262109091584475156) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302667) (lf 11543830572) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 94565516771372) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1695949) (lf 5534653800828964536328) (lf 1695949) (lf 1695949)) (node (lf 7584210993) (lf 891820483057057824) (lf 7584210993) (lf 7584210993))) (node (node (lf 14429905047) (lf 1053947874981527616) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 100063074910262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 7231889363602151653384) (lf 66526426882133) (lf 66526426882133)) (node (lf 135255903944894) (lf 8781541992974418231352) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 12819095707) (lf 136347495825419) (lf 12819095707) (lf 12819095707)) (node (lf 35737953509409) (lf 1053947873438023744) (lf 35737953509409) (lf 35737953509409)) (node (lf 1827037) (lf 7453178237092054122508) (lf 1827037) (lf 1827037)) (lf 3260715))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 119859653066816) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 1103509461182251016) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355080093924) (lf 7305703369191469744150) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288604689) (lf 1106032) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 7822239241346715402292) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 7231790284410349322248) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 7305793448880598712356) (lf 2023603) (lf 2023603))) (node (node (lf 118759605059732) (lf 9060614216) (lf 118759605059732) (lf 118759605059732)) (node (lf 1531963) (lf 1116992771199991862) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 7231979435594699227144) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 8191327254005001420868) (lf 3260681) (lf 3260681))) (node (node (lf 6644080675) (lf 7084369465202851627036) (lf 6644080675) (lf 6644080675)) (node (lf 14161600707) (lf 1117010363385823304) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 7231871351402665394188) (lf 15772442787) (lf 15772442787)) (lf 3473717)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 954848890426392604) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 1053954470507790412) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 7969885229540465754124) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 3441009) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 14227996756) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15906480331) (lf 134705744511008) (lf 15906480331) (lf 15906480331)) (node (lf 1071986469458690218) (lf 6789149501329412243482) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7748434236364146507923) (lf 864790088797028363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296204436) (lf 9150503893848021368884) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9002984002601856041108) (lf 747672307484590088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023655) (lf 8560289140584953397286) (lf 2023655) (lf 2023655))) (node (node (lf 8043618171440365453450) (lf 116555749425163) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96111964126363120197550110) (lf 1053944574903140410) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 8781623031379431981064) (lf 14832853205) (lf 14832853205)) (lf 3227927))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 126455380754476) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 1035945569556414550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 6789149498030877360148) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 9150395803058917769260) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 1103509464403476536) (lf 7449731143) (lf 7449731143)) (node (lf 13503521126143666798638) (lf 891803990382395424) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117110136348821) (lf 1116992772475125814) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841255) (lf 9150639001836842729524) (lf 105015642841255) (lf 105015642841255)) (node (lf 118211661586583) (lf 7969732104954111623176) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007277) (lf 7969876242132420296752) (lf 2007277) (lf 2007277))) (node (node (lf 1302559) (lf 1117018059967332363) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 954868681635692608) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070927) (lf 8559955859918876213260) (lf 14967070927) (lf 14967070927)) (lf 3277089))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 129204361732267) (lf 128655075131446) (lf 129204361732267) (lf 129204361732267)) (node (lf 57730333745161) (lf 1103464381204840456) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498697) (lf 6272586621870053474326) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 9150539918246993887276) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 6124949611188743929864) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 909835981346619424) (lf 974931) (lf 974931))) (node (node (lf 10134659209) (lf 1116998269764829248) (lf 10134659209) (lf 10134659209)) (node (lf 66524816023607) (lf 954863184077553718) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248486510664) (lf 8560054936911655288840) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3162371) (lf 7969876249829001691198) (lf 3162371) (lf 3162371))) (node (node (lf 14966841503) (lf 105563585773596) (lf 14966841503) (lf 14966841503)) (node (lf 12953567408) (lf 981896874993221704) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 792710503452639244) (lf 1859683) (lf 1859683)) (lf 3440941))) (node (node (node (lf 1188989884648439812) (lf 3539301) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941055082509) (lf 136352327729216) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314784459) (lf 1103490769752735756) (lf 129207314784459) (lf 129207314784459)) (node (lf 16644907236) (lf 8560145016600784257046) (lf 16644907236) (lf 16644907236))) (node (node (lf 11879456905) (lf 16644104312) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 9150404814656219037748) (lf 12282388627) (lf 12282388627)) (node (lf 8043744303020015894674) (lf 5682272789415183171592) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1108019663920054450) (lf 6789167522324991524902) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1269787) (lf 136348770959432) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 954865381221662778) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224209946) (lf 8191210127429340741640) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195149) (lf 8781695121958818873412) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 9150404801462079504412) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1117012562409111624) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 6789167508031340363788) (lf 57731139018789) (lf 57731139018789)) (lf 3178809))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 864776897878818844) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 1117019159478976584) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132963) (lf 7231916387398939181068) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 221195) (lf 3359083) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 15435874376) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 1103490770289606676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545428901930) (lf 7969885235038023893014) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812111379) (lf 94562832187403) (lf 1812111379) (lf 1812111379)) (node (lf 1387139475112869924) (lf 8043645206227906461748) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522515988) (lf 7969669054559328321544) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023543) (lf 7453313359374526644262) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 1035940071326973963) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 1053944574500208698) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733373595) (lf 8560172030501967134728) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162383) (lf 8781623065464292442182) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 9150611967044938924060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 981901274516242516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 7305604288900155785236) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552868493) (lf 3473779) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 14630649946) (lf 3288719403) (lf 3288719403)) (node (lf 15906480325) (lf 1103509463061299236) (lf 15906480325) (lf 15906480325)) (node (lf 15906726093) (lf 7969876230037792391194) (lf 15906726093) (lf 15906726093))) (node (node (lf 10182981059645083369476) (lf 98965107114036) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307680295) (lf 8043744285419708792884) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775720983) (lf 882780298318970888) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 8560118005998136262698) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 117656804786262) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732412989545260630046) (lf 981890277923422272) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1810589) (lf 6051198665889813790732) (lf 1810589) (lf 1810589)) (lf 3195163))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 105565196386356) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575865442438) (lf 9150612001129799385178) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143297191) (lf 8191237155624174780436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647215) (lf 126452897726475) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 7822284272944942678060) (lf 16040452267) (lf 16040452267)) (node (lf 1958095) (lf 1103500669249847366) (lf 1958095) (lf 1958095)) (node (lf 16040943823) (lf 882802288551657504) (lf 16040943823) (lf 16040943823))) (node (node (lf 10256777044238822162438) (lf 105562176553024) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322647) (lf 7822284278442500816950) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571270) (lf 7231871349203642138632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577847487) (lf 7305793459875714990136) (lf 16577847487) (lf 16577847487))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 8634058116775067467840) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 7231799293808627335180) (lf 14967038111) (lf 14967038111)) (lf 3227943))) (node (node (node (lf 188423) (lf 3162463) (lf 188423) (lf 188423)) (node (lf 129205167055019) (lf 128655343566906) (lf 129205167055019) (lf 129205167055019)) (node (lf 50032947060803) (lf 1103483072902791176) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454227529) (lf 882787994900365334) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7600842271574581133446) (lf 1105992) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995944592) (lf 9150566939844758159404) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107586627) (lf 7305541231908302716936) (lf 6107586627) (lf 6107586627)) (node (lf 1666396739890462770) (lf 7305676355290286866468) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14564139159) (lf 116557292929096) (lf 14564139159) (lf 14564139159)) (node (lf 12953526455) (lf 981884781841825846) (lf 12953526455) (lf 12953526455)) (node (lf 16711885015) (lf 7453277314084833198088) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 7969885260326791331908) (lf 3260675) (lf 3260675))) (node (node (lf 1297071879269629980) (lf 136349911810076) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 5033730115) (lf 963886874261880904) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 999876089398689804) (lf 15772459235) (lf 15772459235)) (lf 3211569)))) (node (node (node (node (lf 286731) (lf 3162431) (lf 286731) (lf 286731)) (node (lf 55528357404707) (lf 981870486714122268) (lf 55528357404707) (lf 55528357404707)) (node (lf 97926681079912863791333380) (lf 954875278705459276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 7305739392490930634764) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1269899) (lf 3506539) (lf 1269899) (lf 1269899)) (node (lf 130303739125925) (lf 116561923440716) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 1103489670912180246) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407546245291) (lf 828746997589868570) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12013707411) (lf 94565516541963) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 954862082686779444) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 6789095448238279049224) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 8781478932684030279718) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407060603027) (lf 963886874261880843) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466155454618) (lf 918836586081779770) (lf 104466155454618) (lf 104466155454618)) (node (lf 120410684874907) (lf 8191246156226359771144) (lf 120410684874907) (lf 120410684874907)) (lf 3293455))) (node (node (node (lf 1597579) (lf 3195211) (lf 1597579) (lf 1597579)) (node (lf 30239724199971) (lf 98967589650476) (lf 30239724199971) (lf 30239724199971)) (node (lf 56629748359235) (lf 9150621005030519259220) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608643239) (lf 8559982885914686996500) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 6346382602072256233604) (lf 3375481) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 136354743648356) (lf 3154468903) (lf 3154468903)) (node (lf 121509793800333) (lf 1103509463195516966) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 8191246166121964421146) (lf 15906480301) (lf 15906480301))) (node (node (lf 10537312389) (lf 864791193073483830) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 9150566944242804670516) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 999873890375434248) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543862660726840) (lf 7969885246033140170794) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1279039888305586188) (lf 1026940568519524363) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953575611) (lf 105560633049152) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 6789068428839538032652) (lf 1826911) (lf 1826911)) (lf 3375389))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 58827831894059) (lf 12080513076) (lf 58827831894059) (lf 58827831894059)) (node (lf 40136939708425) (lf 1053967664647323748) (lf 40136939708425) (lf 40136939708425)) (node (lf 8781695141208057757862) (lf 8191264177221939052564) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302673) (lf 981870486713761803) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 9150449846254446313516) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1103509466953613406) (lf 14966972615) (lf 14966972615)) (node (lf 1076488969238724782) (lf 891813885987192864) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14429642899) (lf 981890280943468608) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 9150449851752004452406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 8560036922513145774088) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16510730430) (lf 7969885253729721565240) (lf 16510730430) (lf 16510730430))) (node (node (lf 6375596055) (lf 1117021358502264843) (lf 6375596055) (lf 6375596055)) (node (lf 35738356228129) (lf 9150611986836148224064) (lf 35738356228129) (lf 35738356228129)) (node (lf 14967070927) (lf 6789095450437302304780) (lf 14967070927) (lf 14967070927)) (lf 3162411))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (node (lf 8633913991695816810634) (lf 112163071557696) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291179273090748661770) (lf 1103492968507588616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004680) (lf 6789149499130388987926) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 3288473613) (lf 15301640203) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 9150638997438796218412) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 5682263782215928414216) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 7231916400593078714404) (lf 2007219) (lf 2007219))) (node (node (lf 14564139145) (lf 125351037042699) (lf 14564139145) (lf 14564139145)) (node (lf 16711622837) (lf 9150620988537844842550) (lf 16711622837) (lf 16711622837)) (node (lf 2040025) (lf 7305739390291907379208) (lf 2040025) (lf 2040025)) (node (lf 3178761) (lf 7969903274725300846660) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 810733702350274588) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1117009263874179144) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 7969732107153134878732) (lf 15504007363) (lf 15504007363)) (lf 3375413)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 8412634117704157593628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 981896876469731404) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 7969876222341210996748) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42333143965709) (lf 3285391) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577741) (lf 117661971955796) (lf 130304007577741) (lf 130304007577741)) (node (lf 182524098150412) (lf 134701180551200) (lf 182524098150412) (lf 182524098150412)) (node (lf 131407411765419) (lf 972862187813208090) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319124) (lf 1116991671688036404) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510330671253) (lf 7969687068957837836296) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 8191237165519779430438) (lf 16712130791) (lf 16712130791))) (node (node (lf 6862900449933387776138) (lf 1035944469373550603) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 9150548933142830039098) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 8560199052099731406856) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227925))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 112161729380396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 981902374027870294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 972858889278324756) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7527046286980775231620) (lf 3539321) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 1103490772168654896) (lf 6375989323) (lf 6375989323)) (node (lf 62129856897071) (lf 891802890870751264) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295408773) (lf 100064618741814) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 1035926877858742324) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 7231862342004387381256) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531563521802424) (lf 8191183127821809025072) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120956816408716) (lf 119854284357643) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953575599) (lf 7896161332227578953792) (lf 12953575599) (lf 12953575599)) (node (lf 1576312102153994270) (lf 7453151215494289850380) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3178785))) (node (node (node (lf 10000375941) (lf 3277145) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 117659958689846) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57730333745221) (lf 1117021358502314090) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 8560289130689348747284) (lf 1908841) (lf 1908841))) (node (node (lf 1433739) (lf 11543085067) (lf 1433739) (lf 1433739)) (node (lf 11216124835161333678096) (lf 1116987273641525292) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1679505) (lf 5682227753418909384712) (lf 1679505) (lf 1679505)) (node (lf 7584161841) (lf 972885277557686304) (lf 7584161841) (lf 7584161841))) (node (node (lf 100615985488019) (lf 105562176880704) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 1116992771199664182) (lf 1515577) (lf 1515577)) (node (lf 66526426882121) (lf 7305676339897124077576) (lf 66526426882121) (lf 66526426882121)) (node (lf 991345) (lf 8560262128882793775160) (lf 991345) (lf 991345))) (node (node (lf 14966579355) (lf 94568469331996) (lf 14966579355) (lf 14966579355)) (node (lf 4362477601) (lf 9150639008433912496192) (lf 4362477601) (lf 4362477601)) (node (lf 1827033) (lf 7969687071156861091852) (lf 1827033) (lf 1827033)) (lf 3309867))) (node (node (node (lf 1188959098322862084) (lf 3424613) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 125357211287616) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509478091) (lf 1103463281961631756) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638249700) (lf 7231952421693516349462) (lf 15638249700) (lf 15638249700))) (node (node (lf 9731940489) (lf 917515) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 7896026217641687826484) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 7305577260705321746440) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 7969876235535350530084) (lf 1859795) (lf 1859795))) (node (node (lf 972878684649324680) (lf 9329049672) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638576115739) (lf 864793387868880954) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 7305766411889671651336) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 8560262135479863541828) (lf 3293449) (lf 3293449))) (node (node (lf 2886000675) (lf 7822239228152575868956) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 1026940568519524424) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 7453232280287582666764) (lf 1876069) (lf 1876069)) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 9150539909450900865052) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276964839618) (lf 9150639015030982262860) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029942616103) (lf 8560181039900245147660) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 136353669906516) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13758980237) (lf 1103483074781839396) (lf 13758980237) (lf 13758980237)) (node (lf 1071986469458493610) (lf 6789167515727921758234) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1220629) (lf 98965106786356) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 7896161325630509187124) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 765686706262507528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023639) (lf 7453277332776530870314) (lf 2023639) (lf 2023639))) (node (node (lf 8043618172539877081226) (lf 1117009265149542484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732417495893935570990) (lf 1116994970223247418) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 14832853197) (lf 8781695088973470040072) (lf 14832853197) (lf 14832853197)) (lf 3277079))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 128654404042796) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044291) (lf 9150621006130030886998) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 7305658332095684329492) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253963) (lf 3383707) (lf 253963) (lf 253963)) (node (lf 12819243183) (lf 8043600165833586163756) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 1103509464806129726) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143398363182) (lf 972868784883023904) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7822230220957683957892) (lf 954865381221548043) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841239) (lf 1116991671688364084) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068487) (lf 6272640657369000624136) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007261) (lf 8191237171017337569328) (lf 2007261) (lf 2007261))) (node (node (lf 2214846491) (lf 1117018061242564708) (lf 2214846491) (lf 2214846491)) (node (lf 12819325111) (lf 9150539929242110165056) (lf 12819325111) (lf 12819325111)) (node (lf 1827035) (lf 8781316788803793485836) (lf 1827035) (lf 1827035)) (lf 3293473))) (node (node (node (lf 13221666949) (lf 3440987) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498147) (lf 12214730806) (lf 129204227498147) (lf 129204227498147)) (node (lf 12101532535098123534404) (lf 134699301470216) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66528037642343) (lf 7010456384819777716246) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695879) (lf 12214255627) (lf 1695879) (lf 1695879)) (node (lf 105564995961004) (lf 8043744281021662281772) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107603027) (lf 6272523563778688778248) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 972886377069330464) (lf 974899) (lf 974899))) (node (node (lf 12416376981) (lf 1116998268757737483) (lf 12416376981) (lf 12416376981)) (node (lf 66524816023605) (lf 9150539923744552026166) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564384981) (lf 6789194527430081380360) (lf 14564384981) (lf 14564384981)) (node (lf 3187075) (lf 8191237178713918963774) (lf 3187075) (lf 3187075))) (node (node (lf 999903581552459926) (lf 116558702215196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624272048) (lf 1026932871938015304) (lf 106115624272048) (lf 106115624272048)) (node (lf 6913040483) (lf 828739301008474124) (lf 6913040483) (lf 6913040483)) (lf 3457325))) (node (node (node (lf 1188989885118226438) (lf 3408231) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1351106279510458404) (lf 13690830920) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120410416439491) (lf 1103509461450686476) (lf 120410416439491) (lf 120410416439491)) (node (lf 1925227) (lf 7305793441184017317910) (lf 1925227) (lf 1925227))) (node (node (lf 1187977) (lf 16643981323) (lf 1187977) (lf 1187977)) (node (lf 12550824099) (lf 837768494254080052) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 675614713043927048) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 6789194543922755797030) (lf 2040053) (lf 2040053))) (node (node (lf 50031738724379) (lf 954875280248963148) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 963872580610621498) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 7305793433487435923464) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 7969903275824812474438) (lf 3244301) (lf 3244301))) (node (node (lf 15235063971) (lf 837755300114546716) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1053967664244621384) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339076) (lf 7453250294686092181516) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3227961))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 9150449837458353291292) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 128650377510984) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425541) (lf 7969786150348663422988) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 352267) (lf 3391851) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 15704342600) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478226456714) (lf 1103500665894404116) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630361895557480490) (lf 8191246163922941165590) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1812127763) (lf 954857684640038923) (lf 1812127763) (lf 1812127763)) (node (lf 1387139475112869908) (lf 8633941016587685855284) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531270608053633044) (lf 8191029983444245594120) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147495) (lf 7969822193439333613606) (lf 8121147495) (lf 8121147495))) (node (node (lf 102815008792731) (lf 112157702848523) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 102262098165818) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 8781532959386884407304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 8781695123058330501190) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597575) (lf 3408201) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 9150620974244193681436) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026937276964839556) (lf 9150566961834990714964) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 108203214782563847118798918) (lf 7453178241490100633620) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95118293049477) (lf 3506547) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 136354072559706) (lf 3288719399) (lf 3288719399)) (node (lf 13758931085) (lf 1103483074916057126) (lf 13758931085) (lf 13758931085)) (node (lf 15906726061) (lf 8191237158922709663770) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537312403) (lf 98963563118603) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 963869283820683316) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 891787497707929608) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 7305793452179133595690) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 117657073221718) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405495) (lf 1026926274868215872) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 6124985642184786214924) (lf 14832804045) (lf 14832804045)) (lf 3244315))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 12080185396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 1053962167089184858) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 7969885233938512265236) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590002182) (lf 10469212171) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8043645201829859950636) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 1103509465343000646) (lf 13893198023) (lf 13893198023)) (node (lf 16040943791) (lf 891809487940616224) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256777044239291965446) (lf 954868683179196480) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968320663) (lf 8043645207327418089526) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 7305658325498614562824) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577716415) (lf 8191237175415384080440) (lf 16577716415) (lf 16577716415))) (node (node (lf 4228112411) (lf 128651921064042) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 981890279399964736) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1827023) (lf 6051225687487578062860) (lf 1827023) (lf 1827023)) (lf 3260711))) (node (node (node (lf 319495) (lf 3211615) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 12483166266) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979623499) (lf 1103486371437723656) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738633) (lf 891795194289324054) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 1138760) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 9150611975841031946284) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 7453115184498247565320) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 7453250307880231714852) (lf 2023669) (lf 2023669))) (node (node (lf 12416360585) (lf 116557561364552) (lf 12416360585) (lf 12416360585)) (node (lf 16711622839) (lf 9150566945342316298294) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 7969786148149640167432) (lf 16711885013) (lf 16711885013)) (node (lf 3285391) (lf 8191246189211708604484) (lf 3285391) (lf 3285391))) (node (node (lf 1297071879269629968) (lf 7084324429206577840156) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5033746499) (lf 981901273039798344) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 6125057699778824273932) (lf 15369789635) (lf 15369789635)) (lf 3244337)))) (node (node (node (node (lf 548875) (lf 3244351) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 1035913683047874588) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 9150539935839179931724) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074085041039229124) (lf 8560117989505461846028) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1400971) (lf 3539307) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 125358016593996) (lf 130303739125901) (lf 130303739125901)) (node (lf 182524098199620) (lf 1103509462121775126) (lf 182524098199620) (lf 182524098199620)) (node (lf 130307900137643) (lf 855768595756744730) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14161191059) (lf 1116987273641295879) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 963869282075738164) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 7231817306008113594376) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 8560145025396877279270) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073885339) (lf 981901273039798283) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155389082) (lf 954865383100809274) (lf 104466155389082) (lf 104466155389082)) (node (lf 999920078253867210) (lf 8560181037701221892104) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326223))) (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 100067101294636) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 1053958868554301524) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726957799) (lf 828743699054985236) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7526974222789667537028) (lf 3408249) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 15435956326) (lf 4228243499) (lf 4228243499)) (node (lf 8707854107422429315212) (lf 1103509463463952426) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 765702099425329184) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12147990677) (lf 100064618414134) (lf 12147990677) (lf 12147990677)) (node (lf 101717107957911) (lf 8486529193584326639668) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881991) (lf 1044909887320227848) (lf 122610110881991) (lf 122610110881991)) (node (lf 136904835801273) (lf 8560181056392919564330) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86322065875085) (lf 1035947767908483083) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 1116998268757803072) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913148743045081579550) (lf 7010429357724455305228) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3440925))) (node (node (node (lf 10000343173) (lf 3408215) (lf 10000343173) (lf 10000343173)) (node (lf 58827831861283) (lf 136351522422836) (lf 58827831861283) (lf 58827831861283)) (node (lf 57730333745223) (lf 9150639028225121796196) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076843046387410583718) (lf 8560199058696801173524) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433745) (lf 85769423388683) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 954857684640268332) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714439) (lf 1103512766159634536) (lf 16040714439) (lf 16040714439)) (node (lf 7584211049) (lf 891817184522125344) (lf 7584211049) (lf 7584211049))) (node (node (lf 12282224791) (lf 981890277923356683) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 918834384642572342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 6494019600652427411464) (lf 1777753) (lf 1777753)) (node (lf 16510599358) (lf 8191246182614638837816) (lf 16510599358) (lf 16510599358))) (node (node (lf 6375858207) (lf 1117021359777448042) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 1035933474928508992) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 7231817308207136849932) (lf 14967070879) (lf 14967070879)) (lf 3195179))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 8633913990596238000266) (lf 116561118134336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291233317385855918090) (lf 1103500665089097736) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136904835916005) (lf 8560036930209727168534) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731785) (lf 15436144742) (lf 2214731785) (lf 2214731785)) (node (lf 12282405043) (lf 1116987273641852972) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 666607513789169672) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 7969786163542802956324) (lf 2023651) (lf 2023651))) (node (node (lf 101165137297544) (lf 128651921014856) (lf 101165137297544) (lf 101165137297544)) (node (lf 16711688377) (lf 1053942375879884854) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 8191183105831576469512) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 8560199085085080240196) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 9150395794262824747036) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 981902372551442504) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 8560027917512914272268) (lf 15504007331) (lf 15504007331)) (lf 3391797)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 918820093407363100) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 9150611993433217990732) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 8191237151226128269324) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42333143932933) (lf 3309935) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739076749) (lf 125358553464916) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980293) (lf 134703328296992) (lf 13758980293) (lf 13758980293)) (node (lf 129207851638955) (lf 1044919782924877850) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013756563) (lf 819754097288069172) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 8486421107193269551156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 8191047997842755108872) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130775) (lf 8560172046994641551398) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043492070650799079562) (lf 1053958868151468043) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 9150611983537613340730) (lf 35738356244535) (lf 35738356244535)) (node (lf 999919527894007962) (lf 8191327221019652587528) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162391))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 117659287601196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 9150566962934502342742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288167) (lf 999880487445200916) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 16643981424) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 1103509463866605616) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143666995246) (lf 828753594659684384) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14295670933) (lf 100064887177270) (lf 14295670933) (lf 14295670933)) (node (lf 135802102669479) (lf 9150620987438333214772) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631495) (lf 7305649318299359805448) (lf 122609976631495) (lf 122609976631495)) (node (lf 9187586568371679461560) (lf 7305793455477668479024) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 990878240020267148) (lf 1117012563684425818) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 8043735284817523802176) (lf 12953575583) (lf 12953575583)) (node (lf 12913148743045081579550) (lf 7969660049559096819724) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211553))) (node (node (node (lf 11074117765) (lf 3342681) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 125356540198966) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166948361) (lf 1103458883646619656) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243941) (lf 8781695095570539806740) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695883) (lf 11543863340) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 9150503889449974857772) (lf 106114751783085) (lf 106114751783085)) (node (lf 13826097296) (lf 630578716770140168) (lf 13826097296) (lf 13826097296)) (node (lf 1657386792662138928) (lf 999906875724562464) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 118209782145171) (lf 105560632983563) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 918834387058524214) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426865737) (lf 7453250292487068925960) (lf 66526426865737) (lf 66526426865737)) (node (lf 991297) (lf 8781695115361749106744) (lf 991297) (lf 991297))) (node (node (lf 12819095703) (lf 98966515908636) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 1116998268758130752) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810649) (lf 738667307118886924) (lf 1810649) (lf 1810649)) (lf 3326251))) (node (node (node (lf 9740205138888510980100) (lf 3457381) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 128655746220096) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 1103472078054785036) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093924) (lf 7305739397988488773654) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11879456909) (lf 1138800) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 8043600170231632674868) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 8191020976244990836744) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 8560172045895129923620) (lf 1859763) (lf 1859763))) (node (node (lf 118759605059720) (lf 136348502523976) (lf 118759605059720) (lf 118759605059720)) (node (lf 34638576050203) (lf 864793390553235514) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 7453340364479616499720) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326217) (lf 8781623064364780814404) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 7896026204447548293148) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1035947767908483144) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264581) (lf 8191102043237306908684) (lf 57731139264581) (lf 57731139264581)) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 963856089681149980) (lf 125906229436549) (lf 125906229436549)) (node (lf 954875284410613892) (lf 1117004865827897420) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273252903) (lf 7231799298206673846292) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 14362214486) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793849541) (lf 1103489671851704356) (lf 121509793849541) (lf 121509793849541)) (node (lf 1062978719843958954) (lf 6789194537325686030362) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 46732801187861) (lf 954862082686615563) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930791) (lf 8486457135990288580660) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834291348) (lf 792708304429383688) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023607) (lf 7969786166841337839658) (lf 2023607) (lf 2023607))) (node (node (lf 1286173) (lf 1026938369496236043) (lf 1286173) (lf 1286173)) (node (lf 11732417495893935570974) (lf 918839882200711232) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14832853149) (lf 5534689831825006821388) (lf 14832853149) (lf 14832853149)) (lf 3293463))) (node (node (node (lf 4630585349) (lf 3539277) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 11543642156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 963883583311200390) (lf 1053959968065929302) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 127008828350631) (lf 7305793440084505690132) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385031) (lf 85771235328007) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 819749697698054188) (lf 16040468655) (lf 16040468655)) (node (lf 1695947) (lf 1103490773510832196) (lf 1695947) (lf 1695947)) (node (lf 13503516619794991923246) (lf 891806189405683744) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 1035930175722176523) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 837769593765707830) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 6494001586253917896712) (lf 122609976533143) (lf 122609976533143)) (node (lf 1941725) (lf 8560172052492199690288) (lf 1941725) (lf 1941725))) (node (node (lf 2214846487) (lf 1053968763756265483) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 8043744292016778559552) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 5682272791614206427148) (lf 14967070879) (lf 14967070879)) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3473755) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 136351656640566) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101532535098123534344) (lf 1103472077786349576) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129454243913) (lf 7305604289999667413014) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1433759) (lf 12483387450) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 963864885774172204) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107619411) (lf 6493884492663606050824) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 1071975465952673824) (lf 811091) (lf 811091))) (node (node (lf 14563860629) (lf 112159246352456) (lf 14563860629) (lf 14563860629)) (node (lf 1405189058732695606) (lf 8486466144289054965814) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 14564384981) (lf 7010555456314998652936) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 8560172060188781084734) (lf 3195139) (lf 3195139))) (node (node (lf 35736342749213) (lf 125354795368476) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953518256) (lf 1035940071326974024) (lf 12953518256) (lf 12953518256)) (node (lf 7181475939) (lf 882782497342226444) (lf 7181475939) (lf 7181475939)) (lf 3506477))) (node (node (node (lf 79174032212100) (lf 3457383) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351106279510458380) (lf 14227767368) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129207314800843) (lf 1103472078591655956) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076604459) (lf 7969876227838769135638) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1450129) (lf 16644137080) (lf 1450129) (lf 1450129)) (node (lf 12550824083) (lf 864790089333997620) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 6789077433839769534472) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007269) (lf 7010591501604692099110) (lf 2007269) (lf 2007269))) (node (node (lf 50031738740763) (lf 954875276826345483) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414162721943142426) (lf 981886979388538938) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 7453367386077380771848) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260685) (lf 8560199086184591867974) (lf 3260685) (lf 3260685))) (node (node (lf 11476983971) (lf 9150422815860589019164) (lf 11476983971) (lf 11476983971)) (node (lf 42336097181763) (lf 125351842578504) (lf 42336097181763) (lf 42336097181763)) (node (lf 1603338648727339044) (lf 7969759128750899150860) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3277113))))))
set_option maxRecDepth 524288 in
private def p34124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e860478fa08f17013403f40c78f16031a87fc025003e01fa87ec0ff21f71304072505381fe1f0626180e48f371f0404f478980c6031c031878911561e6c82950f9879e078287bc0f9037143d6043908aa1e70c9c3b350f190361db2877c7a510393f6e0318fdaa1db01bc31c8444a1d7122c26b50e98c4e228443e50cd87ce4332873c06321cd01f6031807ca1cf1db403e505ba0b6031a872c2ad2051438e07f90dea1c32074416c8b91059437e04782b901c9121e0488486a0bb1ed40f3481f818e41740a14785818e1e143c488b711561db440f8077000e10ca244c0910911437603782bb01c9436e84681e6a1b30f241d150d7864e40e286ac3272115434e01c809e9fb70b547ed9028a1a303c425c861f219501e606387890ee201e23c7c78f018d433e0318142a19b19fc23850cb88a61d8e0318762a1931e1406348bba05608ca450c8bb11421b92863c063007a01d2862c3770735430e3b887e6a18303bc1539038a17f018c01f845900ed42f61e782d4a17706ec06680df07460f24171503980c641b443587c9046200440029038a0db018c3ba879f20d9416e82d82349023225440850b984e60b6a823c017018e411c3af47d590d61f5285bc227216b07e414e4825902a2092859c3d705c51eae43587aaa163405484c47c18f82031a857c057051642b60fc82208f0f1e1c063504986ee031c8248180a15742340f050a983ee1ea2853c05b03ee0882852c7710ef90506083814084a30ddc128501f80de407a851c08704a1200e45d8802a143018c07781bf03c2050483087b88f031f544358780a10b022c07b82912109427e15d823ea03f0aec80f485b9176216a84ed0610fa11e363c680c6908722ec421509b85d60c1a7ecc2eb06f91f363e68fd905a1426617583048f271e4c45c876ea12f1314072476981ea1da284ac17d2111424e1888220a1130bac84447cf818e411c3e75091916e1f32847c8ab0f8942363dc877191561dc2827c067209d422e03280c720ba0522844c305201a0df2400c8bd10011f963e787e505a51dee45c877aa04b409416950878bfe40be372902f10e1421602b80aca0ef021c03381f520ee094c3e1908391721f3a82dd05b0f8942060339076a0ff06f40d19059818e02743e0c785116e1de23b4c08b009a02b23aec7c10f921d743b4876d1046416283ec789018d1d8e06387850f121d743b1876d103e416682c8078a0f722ac40f50798f9221ac411507783ea08ca83ac3e70a5210ea839c0650ecd41c6559824b14cd41be03280f1018e1e143c4875d0ec61db43cd906d80ea000c0a0506b80a23eda834c09b05a21dec3f2c8b90fc9419e0328140a0cb024425f80e4a0c7417406347678ece031a830c8ab0f35417e07983d3204d41763cd905b91561e223b3c7670f151fae3b487eaa0b3001c21a4797916e1e5a82bc065007a03bc82ac0752047031c811876c8f530b1c0378331047d1e7644a87a88ecf1d9c3ce8140a0a708fc18e8140a06b40d43e05051838a0502827c03b00e9413645b87c08f4b22e43d2481b916e206a825c0c720931e94823c8b90f0d411603383d3046207843e088b70f69410e0f080c720461ed20ccc08d0331410606682daa07f031c3c2875d207b1ed40f1503b8f3a22543e35039828201d481bc797206b22dc3b650338f6e40c645c8792a05f22f444f422b811e08aa7e2c0911f8940b63b487c8910f22ec443502b8f92031c3b4878c84570b0c13642238446007c115419d811a0672814c1f504610676088819ca04f0b44812c0c70fc6408e45b8784a04301bc163901f83ee08fa80ec0210066088280dc0531f5d4066046819ca01b403440050178402080c37d41a982fa06a280ac8af0fdf22ec3f750118e064042809c70d086214aa808c2ef0629403e7e480348ff322f43fc455f8e0213a42af85a902621462806c8bd0fd9402e26e85049147228c37248459162211242cc859117a1eb2804c7130e991dae3b588590aed401e2bc837d200b21844378808a0072104800c8bd10b13ffe2d281b49ffb15e47fdc6e510ba22c4451484d917a21327fcc38d071e0bf41354ff78f5e1fc645887f09fe716ac7f94ff5840e0b141354ff3814606d27f8c6e91f453fbe16182689fdb0b041354feb8aa23fa626d85029fcf0074018841e9fcb385413d8f3a9fc70eb41c64fe18a7e14dc08d454d87e215327efc091098e0fc42444fdd85a63f6e3e08fd9916e1f8a7ebc8b710193f5603884410e4210fa7e9c8211fa322543ce4fcf888218ae31586350df53f3617883129f97035c06e80349f9307ec0fe86fa9f8f01c4263843e9f8b13242444fc389a203927e0c10f09f51cde38a873690cb22dc4324fbf8d5a1d0239cc6fd0e713ef637e87130e693eee33d86750e2a1cd27dcc06b01f601fa7dbc06b00fd3ed6389871b0ce1153604884c70905151e2a686f10a8d3ece2e987409f5702441f58faa9f63130403883e908813ebe03580fd00fd3eb603584c108813eae24b84bf09053ea6260843e843f087c10c80349f4f1ab47d2c6eb1f4716ac3a04fa1858a09b27cfc1ff04d13e76233868490e722ec4394f9b8dd63e663568f978b461d027cac4670af93e4e3228f8a9f2304640cb4f8f8dea1bc43278649059208fa277c4ed09de00d27c6c2ed072e0dea7c5c1ff0582091a7c4c4df0aed) (ReplayFast.packedGroup 6 0x163a8dec1590a6205e28ddc223044a0bcc18a51b987d246de29f9154a2bf1a8c8af51b5832a066408c858e8fcb09d40f787e4a3670b7c8d8c0e309ad44e615681f506ee0c9c89c51af8a4216d288dc5f32235190631d86410df546b62d48740a3571c7c3a551a987ea0fcc37d5049810e0abc82447cf810e0abc1bb87cea34f21a42da51a5a192107a8d1c4c1088144d614a9134a13b427412b5139a272095a13ec7c904f9468626e8576a33f067c1818120a33b0afc3a6519b83da431c81a8230a3330bbc18947dd8fba09f28cbc0ff05c546562668446a32701b40eb80e4a3231c742e1874ea31f01dc8c6d0a50139462e352869ea3131b143a5503d8f2e40f28c3c01b1f6d46162f2860ea307013c7db5181857e0b7a8bfc3e90c6211028bec2b120f945ee2b78184a2f3076c1e343ab875603928bbc2bd03b6414a8bac1db1f8545ce2f5869ea2e30f8c219516f8d4e0a7a8b6d0cf00e945ae0848158a23f075c036911ea2d31864220516783c602748b2c77b0f6d458e01c81a32155458619190509f870b2c7e15159899a45628afc5e50d3d45763ca877ca2b7068c0f151598a7e11128abc3e90a5e4556266843e8f0300e40748780a2a70bac1bd5151807201d28a7c53f087d45361868226a297050c81d8236a19f433c3b95149806610828a3c6fd0e81422684481209fbb0a9c30e86d11fba08ca8a2c5290291450e2808122a26f44dc1e3514186e60f1a89fc5210c32111a89ec5a70e8144ee3b287eca27341e43e8513785961d2a89ac4ab016144ce1659131899e03923f2c2a50fca094a897c6a515650d461918350a25b03e4056512b8c1a108a894c37307920f1a893c77100f9436e86d8074a24b03e425380b0a1fb0fa421150d38136433c3bf50d18d4e0a723c0c09b0f02094a867c7bb03c51f36043827503de1f32866c2d30eb20b42864c3ef07da1bea860c2970e8142f603a903720a1424e38e85c30e951fe63fc87eca0b703b4021827b20b541fe816877500e941e684790e4a0ef1cbc33c5075879e07040f34351a1ca1f1c7e8905086930d243798350a0d341e421a478980de1e22822c0f320891f3615287cca0b7020c834479b81061e6a45dc0671175415e033905a9fb703ac83f4fcf80e23f3a45ec2a721a122e61538fda8ebb01a43ae48b7837e415a128c08704a122c615490bc9157022486648a9896a41d23c5c06b0f1501fe038807e914f01c487e48a3837e433a44ec1bf2181226604190d2912f0ab483b489580b6424a03ac06300e901ee031807a80ef018c03b4181810a0602118c0670461027e041809e84a7021c1294183810a060a0c2c085030910de0348436886b01a421a409b8106026a236c08908d910ce0348432887701a421d443980d210e211bc067046d08ce0338232846b019c11a414980ca05220a1c065028505160328144828f01940a3446b811211aa237c08908dd0276041809c84af021c12b4471811211c212ac08704a9224645888a290eb22c443a476191561d82440c8ab1101214e45588528ffb22ac3fe479591561e52437c8b721911d6e45b875a905722dc4484817916e20aa405c81710151fde40b87f68fc3205c3f0486190de2182424c86f109120f6437883c8f6721bc3d9488b913a222a43fc89d10fd20ee44e883a905322744144877913a21da3b2c8bd0ec9221645e8884902b205444c486d902a21b242bc81510ad21ae4358896910721ac4414869912a21a242ac89510a91ffe44a87fe8f7722543dd475f91721d7a40cc8b910311efe45c87be8dcb22a437248a5914e1b9244fc8a50dc91d9644f86e4802f1d9400b47618ec2005a3afc75f002d1d6e3ad8016a15703bc03190aaa2470ddc0e382af0735439603390e4a0a3041c0329050a23b06f488e50ed898243b284fc06f213d3fd60478ff49fdb023c7f64fef811e3fba39bc6fd0e6d3ea60388fa88907024424140b5811602d2058c08b0161184637f8610862f1c0c18b43198e060c627c9c06f1f2508fe037823e890b0244242424780de091a121c06f048509060378240848b01bc1224271811e09c2134c08f04d109ae047826a84db023c1364f9f811e3e7a137c08f04dd1cc637e87308a331c0428c444180e211020acc06d02b102be04580ae815b022c05640b3811602ca307c6ff0c1d185e37f86168c271bfc30946158dfe185228fc7010a3d146e380851a8a2f1c0428b451d8e02147218ac70306290c6e381831a86271c0c18947338dfa1cca39ac6fd0e693e460468f90832f02340cb4195811a06520cdc08d0335110e0388442888b01c4222443f80e210fa7e6c7031f993f1e1f88fc69f7301447dc512181fa41aa7c5c06f1f15447e16590968f9b1f34129504f837a0f5482750aba15601d288ec085020a06840c0511b8be200d2827c0f1034242ac827480d916e20341d151198d4a1d023eec7f30f9322743ee47bd8f9221ac3de81e6a22f22dc40683a0a22b03c482751138d521d02888c2a901e60f3c168510f809a03d47db4141838e019c1938140a21b0f3c0f3510b8f3e204c1d2444780e2111a884d061101d441e836881390d6204a862c0f1207140a61598067038e43143e290288f571eac3e45105864640e23e2c7c51156203a41ac81510691e8e45b87a2a207020c076827b0086026a880c08d03aa414a3e7c7cf04ad)) (q (ReplayFast.packedGroup 6 0x23c355821b053d24ee2b5873491a32344981894091a34bc498092bf12764b2497892bb122a23444c585a325d2245495f88d101aa023c015808d02fa36fc4e7824b1d3a396c191823f1d3136fe2d186a525f626de380874093174aec06a80910116023c015808d131602646e5824b139e4b9c4db817d1b7e091c982c5eb0d821a826e5c08b011e02346e5817d25ce26da8b1c1bd22c524ee964893b26074bc4980c71325ff15b439a52fb8122023c8af808b005a006c35292faa5fb04742834dbf9b9a36fc1918dc8914b2294717c8490a0538867178e21034636b297dc423095d4be62ff92f790ee1fca97ac2e9060d4b9e2cc92e6a44316842ae9220a5e7177c2ff52f186de4bbe96488fea5db119c34052eb88ce15da974c9b725cf024404685bd0b253b9e12584671dcd4b962ef824b08ce1a1a971c50525c30c1c96ec7f7109508861b48220a5774b2495d92dd06de23fa96fd2c306354b7696480d30052056495e88fea5b716b43a752d98b5a15e296bc6290df54b56045801b011e00ac3a092d3a3d60a7a968c24b06fe1a0c967c88b100d4b3643b85fca3eb12cc8fa52cb81aa032416f52c98eaa23da963c35507bd4b163fc8158a5873ee41ef52c18e061d023fcc5c30bb10cae3fc832aa57f022c0468ffe9283250c3aa89409bc706946f152bd8e2e159439a52bb81a600a40ac80d5078e464295cc2c103fe090295bc5fb15054ad685f92b3a06e419a958c2bb25592a3602c80b0840f2a5c546840514fd081610282070df54abe04382a50f194ab60fb8240a55712cc1f3843b21c211c23adc06703da1d6a954c4b707ce189421d52a7820e207a952c4850912167492252a3811212d443752a18566073c83e529f81da03cc66b529d81ee0a1c058529b83a60e1c0ca5299899e111294bc4c109ad4a5615c8285252707e4134498389e226824b5c5df0c01257e4b5895f080e260a4b5c409080625aa948c75918a94a3e3ac8c48a51b1d545e351dda3ba10ca945c6a10d4a120a42bc8570eed4a26267874aa4ef1c5c93b52878ae611aa942c645048d49de2b09276a50719fc23652818f3a1dfc04e4181838a041c0c051438092450a35dc67f0d7549fe04782c301c949f67ef854d0d4a1a6a3c9c4570a021e4c03b527b8206041c6d047938f26048a93cc117203149de2e18548a4eb1d7c3b7481f80ca207a939c27703ea428a938c05f006949be2f687230df51f163e283a2a4db0b6435680a5053949ae15281ef04ea094a934c4bb0c3610d2933c0e301a243fc120526583a204440ac52638a5e49862668444a477131c91d5063837e418c0a3525f83a60e1c16183c6a4bb0e1c7f7525b85760b7a92cc29505cb03dc05842dd85ca033c16e5257874e0bdc1c552558b5602ac0dc52538bba17fa843c5dd210d49462b6924f8b4a1762926c12f0629492e09b8369062949262d08740a48f168428b524589e21642921c10b032949062758516a47f159c916523d86de1cd291dc3f1088148e61ef9237a2ee0f62213c5fd10ea222220ec41d0042109a91ac0f9016148ce1f5841ea4631fdc182522f8dee1852916c59b09d61462915c2f1072148a642188730bfa1b7c281522789d61472912c3690635488e392834ca44313a428c431785de0c5a90fc4150c29485e806909a9387097c1c849c18bca1a624dfc59d08f6163a4d7c59f1343063c2c849858bd200d209cc1390a3925462f485e700690e06275858e810302044e0875907022542040c08110be222c41d808901061ac44d089bf135e12444c249af9382168c35289c2934302240438684932b04c428c457f859e09fa040d2170112020c0438995135e16f44d089850afe164c2c786eb0de21d3c3a586b1010226fc90cc6851bfb2234462c83d092102060e982cb118a02040448083010e1b1407287410d1a03e46fe457f938216f490c857f0e961a2c4e1c755228e270a90ec11f0355486e3f08280a433270490d84cb243126862de89c11342486e2bf874a934316f44d0858f08f611cc4e092198d9a0b2c2bf874e934316f4378874f0e960b2c4d0847b08e61b324d0c5bd0de21d3c3a582cb118a02042c991d10de21d3c0e9874b05961b1426a80e4932b485c0428089241615ec2be89950b5a136426f89a10e3a15742a28fb10a2d485e04280890b3216844d7920b1329485612f869aa427097c1c5521185d60dfa907c1f904d524fe0448087241924ce3a3838c87030e042bfc7130eaa270a1c0c0850112021c3a5874d0b5a16f42e1839507660eb44d789a1126624fc26f82ed070240142bf520d8bbe1a1a905c4dd0af9482638e8752a40f019c411907b205a481683e800d0465480e04484b710dd480600e8220a3ff16742ca51fd87d210fa8fdc059015d47e61bb83a4a3ef0c4402d8226a3eb0f9c22991dea3e7019429488a91fa605228f8c7970ef147be0d3809aa3db0aa41e7839aa3d71c0c37f8226a3d300fc078845900ed479e2f58698a3cb0aa41e7878d10260e6a8f1c5a50371478601f844d23bf10d48eed0f100ed3cde8ed8f4108ae3cda8edc44d08a23cea8ecc2bd23af0f5c8cb51d5809a02ba8e9c2bf23a3131436651cf811a171c2de80e50046065a8e6c1d1022206528e5c6ad095d47262c48f90a38f045c1788194a38b03ec8e1c0531f6d47060e5832720cd46fe27885990b72) (ReplayFast.packedGroup 6 0x115c285897d1a7a174c06e80db019601c426b8d6f1da632fc6c68f371b273efc16f4d8d80e201b473e81bf01de01bc788889d064e3d64038806f1e220a9c65f80cb01ba135c24580db00c200943a48f6b0e82392435686a509563d8c1358e13096e3c9c4c8c039132135be06580dd09ae142c4be83111e7a34f60388f8108ae35bc7b34d058b46107a188c97d00da01ac0bb80dd01960c4426b4c6f9b1e11246c248d38892358a188c50b12fa36347a7831100e201ac6378c6b089231a2188c3110916174c06d80cb00e201b40358061004a234c6c58d051a5634ec6c081bf00961d0472486ad0d4a12ac6c982df04d633a42598d671a7a03ac726879a91a70c442e98f5d1f6601ac03880db0196009435686a509560b7c1358ce51ac639344694f5d81b6032c037806d00d611242278d451a02349469a8d8503da06fc3a08e490d521ab42558d7f0cea0b7c6718089096618646b080eb26690c4600c802506224d148f58fb29e9f142c4be8d8d1e7b12946cb8fb29ca71c4c3984e51837e079a69ec06f00d60a9c1528d3c9c9b09dc13d8d309c571b043a64d97804e006438086ff08453636038806b1b2e36342248d831adf176428ac0270032128c28a841e92fb142c0358e2b0baa25f24c8c2770f3525f60b58d6e92bf257c4be84051321391638f933a9c57142c7228e2a9c930374065849b09ad391622680710baa3912715c50b0baa38aa722c16b1e9d38ae2eb85691c5538e67ae91d91e7938ae715816b1e8d38de26b86a90cf538ae01380190846107c37f911299ef433c8634ced8dfe1aa47d1450b80d601c428593731c91142e67b845308a2142c72985d51ca9142e67b844d08a24ddc9b08e511c8a175c71b80ef26f2122c252849726ba393471584b307ce33b42b7858f08d6142c417912b0ee2431c71c5379804e00642b4841ea6bb03bc24584a71b72068c9ae537780d64dca9bac72d0eca22b267bc06b19ee4dce03693718baa05c29b7c71b0ca54db6410907b1fa241f40058142a6d7178c30853698dea1bbc2a553678e063e8a9b2c67b0cf2178c30a536381b6032c33d86ab05bd3f6e0428fda8ca30acc86b464d8ca21bbc3265361804e006438086ff0846320a9afcda3037e367a895c027003244aa9aec039013a1df49adc77100e945760d3915c9ba3374474981a51bc137460d381a11ba14d6619382b320c54d5e1f3846aa54f07149534ced81b2008c7d1819699af335c6778cd1034633b266bd35719ae06946855357834e068466a515d813a457409151df802a00148ef53558e261cca46dc32311b54d4e2ee85fca6a3136c809534f8b3a4b029a6c6ab0e814d2e1b78fbca6931c641b38734a3c30f8c8f05347a2760c124c5c98b24a535ee387902e9a0f01b40358d07064e35ea9a2c019004a1aa43568228a687167c0c781b2a683036c06582e2a67f0eb41ed533d8b3e1d0299dc06f00da0ef417b8352a45f1aac10d922f06254ce606e8027093216142415337803e08fa8f6c1c123d94cd615388ba8ebb1d74119533384e20bdc1c653318b3e06e2997c3e3089210ca996c1ed26570ad4119451b8042009c016803309de146a7e5cfcb08814ca62678440a64f18e4956532589424c8e1f58482a08707041e69042a6431c7c3a6531f855603b483e531d8b12406298dd017047d4c662b98184a4db073c15b83a49fff0714083814898230fe437d4bcf8b1615325e3c2ad046d2dde02e842096c3072c0a449a7836a478c4acc10b20312556265869107f2121249bc55d0ff11b767ce86db9116217a36cc7070e121c2c36e87050db61b643aa875724da223c446880b10c224dc5b08bc1134a269c61d9307076616b42de85c90b8e1d3461a86cb0d8215dc0728c3f08ce13546084937a322170c1ca893712aa4c1c1d68b65167e1664922817b06f925568c883950b862f1c5a58599248a0ef40bd837d16ed24de8c8909305960e5449b8955179e25645a586c90d820f141de80e517a62ddc1bd837d049605ec0be8acb1ffe281249bd19121260b2c1ca85c3260e0edc1d68b6b126e24d459f86c90d820dec1be80e516de092c0bd817d157e27e47ffc0a11ffd49b698c8b61178226944d38c3b260e0ecc2de85c90b8e1d3461a86b10d961b040728c3f0d021a0c2338249182249b456f824b24ae2e4a98cd1912126170c35882cb26324c6c98383b716d624dc49a86c90d8203945b7868108ce13545ab531ba632464484982cb0d6225545e7895916961b2436083c501ca2f4c340846709aa2ec298cd0930d62464498d83b3179e2f1c36091bf26322f4a98dd0930d622dac5b286c1237e2dbc98cc4610d0117de3f687f70eca22d42fb872ca62f01b40358170a62b01bc120802b01c94c4e176817d1ff94c4638d874aa61f13b4210530d8e3219d4398530b880e4c262ef85fca5c71b6c36e92e2a0230d8c80853078e3e0ecc3a74601880e48a227fc6df09fe1802981c47b095d4bc6247883d10f148ce308860f00be48ca213c5df084e1a02974c6b30bc21a02964c6ad01560a7205ac059016945ce048808f22e53a6697888d125de1bf406b80d50122023c74c915f0d561b343a087130e96174439a52319a823c042268f029d334bc49778e990e264bba74ec7131d3319d43994e5b9df63c1433f8f0c9b97177c6dfc5ff131748c443d49418116))) (q (q (ReplayFast.packedGroup 6 0x6fc1888103024201bc0f88df31e2a069c81e8cee83e333fc2ea81bf0a9e0c44081812100de01840138019083e122c24b8d211ad244ac4148df51bee379c25983e70a5233bc4d487990f423414416875f104a22bc23581f303e222a42b88707114135a60818df91e3631648f88cee9aa314844514d21810602246fa442d837e03bc0819115054e1db43b88797209a228c218842f240910ae04181ed085a431c21592748eb703a401d8027003200943068125084208943ca848b04e61df444c442d83da020c07490c70eda1e5c826875b028610b406082329a1b069c0d08dd499ff0c4408e9316845b01040418103037e3164075877d0ef241843b0886f045a419a678ce4d19e133e67268d9719e3037406584d709461d020bac06d02e933be0e68c998a52050a648c4971f561f46916841e824b0064012912b0c1a089c27e83030249117e13d809a8443116465f412188be0c440388c911d9a0484763822107fe0a543e880cb003202bc0388c9905b51f461ff829500e23264200c4a90e810ffe06d80cb05bd0886038806d1cce040c0378ebb0076018401380191bc2020c07484010fa21df404d809d04e6122c1108eb5218e07b43b7875f20620ffc0918ed309fa107a110c0db0196006401282208fa301c40368e67020601bc75d906123824764767440180e23784074806d1cce01bc75d803b033e37442008ecf03961942200c02301b206541b980db019601c41eb929b1d7e42e403780711d7607d415680e921464d6c3e84121862201c40368c911cce040c0378ebb08be03640119115054e1db4848879723823b3c090819f080237846e8929b032a3afc1b9927288030c4422f8c9100e204840cf806f1d7644543ba87eb054e03c40658019015a09cc866412180e201b4733810300de3aec88a876d0ede40c43bd80f100760184091812109fa0c0c6778ed30806100404e8c651bc23afc8578eb50eb60224460849d1db533be03880270032107c24584a7013a378216dc5a50e81088611082da998b0c4408e8f72992332440df806d00e2070c743831100d604749b84c91998a3242670c5d719f1331622f831101de00ec9ad87b89923117c07781e301b2067c01180710622117c6488dd1032e16640d38e0d198a3934709845708b2386c7918e1c998b01c463d8740992306840cf807101b2032c0118019015e168c2538c91032e331465f8cf8998b032c00c80af093a168c038845719c21bac66285d50b1d33860658019015e168c67c4c9180e2324467c4c59834e3162642c0cb00320a2c0564c65810e07d43af4c5981d602724bec7950f4d20a60d3916688bf0c4408e845f262e15b4038806b1b1e23ec33488f288bf0c44035806d023a117c0b84783808203ac8ae445f8caa01ac0388d6d0a9e1cbc22f88291166341447d45118dea1472188cc8512fa0c44288806b02d633ba288c311190a01ac690431199e23214288897d062201c403581c318b231946b68d6b0972175c67f878319f233823c1c78301ba032c03580610046020c07580450f1e0acc15684d71ad23544245809d033e068c94d8d0c99ff01ac0388d6d00da33fc29484b91ec93166642897d00e201ac62c816b19e933e63a080dd019612ac26b4c5992fa144464285d718b201ac7c08cf3089633e42b68e369a1301ac0308d090f1e4a7c0758cde9a130a9c6844e3d8972070c7b24c5992fa32143a0806b02d63162684c2ad1a9d32e6036806b18b634042258d090bae1cbc65c4cf1990a25f4037806b1a8205ac6784e1f80d601bc6308cb8990b25f4038806f1c3e3214781816b1c7932e671b8740990b387c4be80711c96175c6428cb90e8132162eb807102d632143a04e77864e2272725d1db08b2387c4be8e771f0201c47258f238e5e38da73bd1db007e387c18880dd01b6032c038806d00c2009473b8e49039a135c7a58ecd09161ab435284ab096a03bc1358e0d1e460ab43cd827705be3cca71bc0dd019638da99dc27b013d476e70f851112fa01c47a2816b1c7d444e30c86789c3f1134188851112fa387c29485630ada444a70fc06d1cea05ac70f511393521d544d2508187ae4d027c0c16b12f939f62eb8d971cf93dd642587f70615144672685111b2e1d027b9c06d00d605ba7b6c7a11ecb21b42da4d058db21cb2288c97d004e00642888d0492fb25f406e80cb1ec7168c26b4f5d81e20a9c437881f0eda000c03a4d6f8eda01d24c8c44f08aa35f24bec50b0621225644a8f6508b63da244ac45708b23e0a28ac44d08a611447ba450b8b5a1762188c50b12fa0c4444a844d08a214544c8844d08a214546b780dd01b6032c6c984d68a2b14542e98f72932325f4188899111293d3e0fa88ba9e9b083c1858f41a5ee180a73fc0dd0196135a4c8c44d08a226446b7cd9719812646228844d01ba036c065806f00da018401287411c9a39fc78991db1c9203c41538ed509ae3db40df848b0d5a1a9425584b304d638544c88f289a7b0ab48404895862225f40388d6f0a1634f476e80ef198a3d342e980251e82431c77c8895269a47da7a0c06d00e23a1476e81bf01de01bc78c80dd01b603640658061004e1db43b987bb03c6079c0cf83c9232e3d0415383cf1ec21d242de91cf1f0a3aac90181a31efa386c79ec49d090539f63a08e4d81ba032c25284d69b1b0d941714d6f8622) (ReplayFast.packedGroup 6 0x9fc04280890106021c369893f0d0a4ba434386b10102176c36f9311111e12442de8837135a40042be488f8e361d3498886ab122619bc39987310c9619241638331099a14bc8fe8613110b07dc11f46d38fb202240418dfc84ff022404180872432020c04388850da609fa442c08901061f7e46287de8fb31f6435488e88fb31f6447647db8b7a26b23ecc083010e1f643ed89870d4a2724486893f041e486c44747db8d5a261a3ecc8d50fb6020c043820f05021f64442893f12c21a944b849138eaa244a4c0c2f706951f6e3ed88d492ff1cfc6b248d591aa1ab447447db8cca02140448083010e083c14087db0fb21fc443a9001110a17fc301893f0dbe1b84203857d06121d5408e897f0d4a27344cb923f136125fe4c0897f247e26226b2c5170de21cd26afc3ad0e99355e1d993209a9b0aec1224d49805e007411347858f0a000400791dc9a8707dc1214d3fa352468a69cc3231a0d34be37b864e9a5b179435186109a534a2c34d4d2381e21d72690d07f0469347e37c834e9a3b0f8c21b4d19a2d605e2689c0f90165343613a91109a13132c16286950d991d768ef875c9a0f07b41184bc783ea2f1a67fc5cb248933e602d813c99e334346f18e9499d7168428c4cc58cca3312673ca8b0cba2a12670ca83198b19a45564cb98812101c53e4cab82324c72654c06b01ea3f0a64bc1ed056608c2646c0f523a932160fc822498cb17bc01a4c5b87d23ea24efc6312651275e34a92a4935307fc7f6495f85660c7c82b48c381de01d2460d1ab078d20a635285f108f21a623b3c9d513be083c4eb475b84be0a6a2ebc2bb048112a63df87c288bf008421f43ff8c4a4caa030c06119fd0c462d581b88243069c22f406180c2048418883ff089a12a401d85d70baa01b406e80cb0e8233847268e651d02371407781c321d620a2254c06d1b2e3232217c2a720a90ffe036806b00c233140908c5b0856393465c422d89ba140a0f8c1ed2669018667c80608303162c0cb4125808203ac4144061824a33fc188812103e2060425483ff0206175421783e3009239fc0df806b0916127403080bb097220a4675406180de01ac030875b1a7e08b466f475b837e040c037806b01e620a466d875b19d510be0df806f00d635146b08d83054e03cc29484b9103d0ffe0358c5d1c9210aa0c0c12119fe049425481f10622040c037806b00c2060421784b307ce0ffc6a28d251ac235cc15381bf01e643ca1ffc10300de01ac030804907fe346c68f8d23054e072c8e083270ece1e6494f90310ebe31940f68d1d118234621ffc049020601bc0358061037e0ffc6af8d3f23820c9c15987990ece40c43af8c6501d607b46a78cdf1a662306857919f19090ffe0df810300de01ac03080f31182350c1e782a907fd230607981bf020601841538767118614a42ea8d06885f01bc03580611a5235246b28d77037e03cc15383cf07ff10bc0f34181824233fc09284a903e20c4408180db00de01ac0308025118234a46a48d7f1aca06fc1f1804901e60a9c1ff87a50ef61d7c63281ed1aae34e44af925d04d2344c1b981a10301257e139828b23de339a461c1bf01e6207a460c12119fe049425481f106222304254806b0bae17542b4856d118606fc0e68d2c9187230c3a083e70966036c03580251cfe122c8e586a504d6257c22589a91c6e34ba4d4c06f00d626a470f8d4c93530f9c259806b00c208b46848ceb0a5238f24afc06f00d601846a28d25045a338a461c06b0e761bfc63484af12bd2306259810300de01ac2ea8ce118e231746308c630eb7073429480f3054e207a254c75b011201ac46084a9093a12ac6368740918301ac460856919c2230c2018c688eb70214044808300d6315c66a8ce7267239243a043ff8f320ffc3c34571863a497a217c7b90f6a418443783ff885e050a0f8c12519fe33140f8812083e73f4c21d41f180d607c40f980dd0196135c1ff842d8bae3efa0f9cc73089631a20f8c72f26c619ec2eb86ff0e81049667f81210622032c00c844d03e2049467c8c9703e63b1489a842a83e701bc67c8eb9020607ca092c1f102421134037812519f23ae2092c1f10242114c2268cff198a049473e8c971db21cbc9b1842b8bae1d02092c1f119fe0484188842d024a03a40788dda824b4de42458103085644543b6879719de04942ea8de4824b44543b7877b0076049404f442b88a600ec08180611bb63b2c215875b1d6104961398103222a1db43cb91c10ede40c43bd84530076018401180250856027413b819f034a15c40928e971da2497476045719d663abc94d8e8a885b07c4090844d062233fc0818ec503e744543b6879719de175476b41f199fe175c0908453089a0c4467f8cc500c207c421681bf01de00ec08180db004e00642ea85690ae207cc20f848b105226a467791c11c22476470449a981de036c06590611fa21ee43b981e7218e0f241718e0b225637aa0f9c1bf020607cc83087b903c6079c0d383c9232e38122b8c1bf01de036c065801919f207cc8308fd10f721dcc0f181e7218e067c1e480ad05c632cc8608eec83e733bc8e08e3883e306fc077812108a61134188803b19fe040c03785d50ad2158c2b681f103e633bc6558cf11e2907ce07780cb00de006483087b903c6067c05780ad0956129c78b8ca921824d920f8ccff0baa)) (q (ReplayFast.packedGroup 6 0x25ce0308972a49b0da492644f389e61bea9c4d03110394e1e8008578a70b178420188a492df01844b7521b877a486a7fcc3ad1ff14e0e2648484a703100c7f5537f8d621d2a9bec5e30c253c6e2bb8f1b0af94dee1b283a707b14de626e8f94a6ef007c019841e91eb172c47a5373882218529b8c35d16894d8e521835b14894d869ad935d94be0d5c53d535b86ba0d64528524581a64912579cb2316020d6c579491d80c224729a2c2fd07154c7698e92faa683023401591f2a677121c99cc4c90996418a78dc17b1e354cae2f086b30d052bd6385870915e94c7e334865f166d4c7606d826aa6330ae407b82dea62f29343348a469e3716b478d5303811a023c1c752fb85fa00d4970c18b23e50bf617e82ff006906de046808b036d4b4e0dc80f502e13fe61c7838d011e1bcc7fc4f1b9e364a12950c3ad07b13aee75d84aea53f0ae41354ff9875a3fe41c7928b858a1d32819c2f7077a1c7c8fc835290bf0e2c42f86fa8247048c81981e2a50b0eb43a7527586e205ba939c3eb0909496e37f82fd0bd21bea922c0df03b63fe290dc71905ee0e2c4d4921aa2570bdc1de838c989b0bdc1de838a9137211444d4bfd989a198c3348bfc989b31343338c069b1f363c895523f80aa02b290dc367130148665728bc9201a2d9a902c5e1189547e64d4838aa3e70e441c682c304d5295e1ac8a56a3e31bdc1c551ef823a4bd28efc2f707720e2a8eec0f303e10e4e17b83929c5f38bc98451db89b64756203930b1c5f38bc43c51cf89ba472626d8c36a3830d5432a9354a37b083c5184ffb8e1e3fea8d5c86b1045467e02f8422a2db1024914515d8dce1ba432448379b661f862948db88da71cfc369883709961f8289ac249241944ae1d68686a22b4b8428448839106208a7a5cf4b10f143ce00f909ea1a706441e08591218b1bc43a7498585d21c3c3b244198c2e184420c898492cb01844b250b985d20c1238bc5650e2e1cc2857c58d0df53fb60c78feca0ff1cac2ff50638e261d2a824c2e906ae0c12806c2e906ae400e1078304891f20ec2474c1187ee30427fac1bf103d3fb62c886eb0e813f4e107809905013f0e26580e49f3f0bdc1d3838c9f031bc42c84f7580ae02ba7b9d2f706111b8e37185069ecb03e40574f4b90921422791c4f90326164278dc6f31fc537d608f8df49e2b0ef438f874e9db710247f44ed185ee49ba767c3f1098e1212343c6870e9d3b361c8838b03a6065a42cc85924153b2e38e86fa9d8b1c543294ec181a2122275fc35914b93aee25f84889d73198c3328c088273169c20b813890eb222443a9308927325dc49c835700c135b64ad892d1ada251275ad00506fd3ace59d8757160d3ac615c82709d5f00841134e97a5ba140a745c02f20313a1e27980349d03158438b85449cff40348a94e7d8a0e399e42488789ccb0fe41f5860e9c9b074408881969c9722bc3f78843060e392637185049b1f0eb46c74e3d94f20d5c52e4e3989ea1bea71bc4dd2416400c2814e1f8fe2217242cc8592439387637387409c2334640bb4e0d804a036c1384e0985b20a825dccc2f0eb22ee2702cb010eb22c82313c4310c4d37f62038fea9bf310fc3294df786ae4bd26fac7f725e937ce20c8deb843a18526f2ca2b023e30ca6f1cb070eb22ce26f0cfb702e1376e03290629bab3dd42844dc58cca4c2a6cbc1ff058209c26c7c7510e9e1c6c6844d838e261d3a6bbc10b027935b61ac80609ad70b143a84d698cae262a6b2c0ef22d932ae2d289a6995303ac8694c5983b246f24ebc1c720911f3e0e387ce939b132c4eb412181e604824e4c73b25a52706041931e9377019c95049b181de078a4d6c1cd23e5268e15791f8934307548e7499f854e431245cc0f11171264e0458ca88eb71a9c3ad489580864cea28ac515112926260e49318930f1674981498381fe4a5a4bcc5630ff125c607f82de92db01048f74251855e0942458c0f3116122ae25988aa915301a445447db8b3e1f6a0c0c1d5030125860208c58927f168c97d493b86de24ea489c0f1253d242607d925a920f195c929490585924a1247ac59f130523c607c913480ff03ec03f489981d22262476c2f1071523a635189c091ab075465548c586de4af2447c1d52391217e3498ff4907f0b047cf4839897e121a41bc487090a00cc1fb89a104dd1f8639f874b0ea21bc41c385908fbf18943ae47db831e164a3ecc4bf09091b4e39f818f0b221be41c84685810a021c908427f84fe23d227fc4d1058a039213fc8d909fe1a1413f8085011216b4369857b0b7a26c2369c7d90112020c42f883b09211a1627f85ad010a0224342857b10be20ec36946858d461a9c27f88d90106021c369883f0fc216f43ed868512111b4e46c87d90106022424846878de60e2a27fc8d90e7e13fc2ec4685841e0a0227fc27f0fb21a1434384ff0da61a8c4b880890106100c2488839108a3fac2b189a28da70224041896d0806124441c88451fd6158c4cf44ff8a9e09fc3ec808901061024249883910ea211428485030dbe13fc2fe820f0cca241435388f08d0f1f640448083010e265c35386a3120e264c10787df05011a1613f87d90112020c2b386850d461a1c3538837111e1014248883910ea1b4a447c75512f120de332866312f11b4e301820f12251a1e3aa89ba8d0b1d544e6427f8fb2) (q (ReplayFast.packedGroup 6 0x4a142e483db0e9a0f642d682bf06aa21144e58fec908b05ec2ef8abd27a215e442e884512ee08b255ecae5186e2d9c10784db0e224d1a4d2c2f705ce1be46118adb18622d7410785df0e2223d41d68c2707b24f449e3494596462cec59e8b2915f6177c26d87110eca21c46e28b1491db0bdc17886f911ea2cb449a89a50bbe23b49e88945159523b661b84db11d926966118adb18622d745de8c2709be26924ccc56d0e61251e4a3895b8b8649424a3c94705ee0bc437986f911ea271c5dc8de3168e256c57587591591256e107895b180e2dbc5e98407201a4b74116495b8eb22eac20386652739251e37989c7128e177c17b82f105ce1be447a895b09ba2664563875915be2b4c55e8abe9333177c4cc820f0ada36fa4ccc4dd0bbe26645938b1315f22af638893b693331d645768afe92b7177c4ad8add157a2b8c4cc8ad09367177c5928b2b15ee2c444ccc4db0e2240bc6e2495b92b6083c4d9495b960a1d64595494785ee0bc44a3895a8c4f1acc313495b958a2edc2ef8e0513322ed45d08bbb168a137c3328e2e928f1be447ac5bd135d006600c895b128e23d44a98b2da5222f5247acb2d12b600644a388f512a70eb48c848f591ea170c78a89530b4a2f144e84b2d92b6251c54e495b92b60062565cbc917ae2cb45d74ac7958e2b2c5618b2d89ba2bb249ccfe51de924a649c892892ef101c4bb8fec93a32b945968b6717f6083c9e582e9080e3dca4adc5c3232249444c093411ad60eb47f6895b0eb22742717c71116012f460c392449603177c10782e927792bb620386651c5d271e2b6923c929b1bf4389894c803326049a085a500320eb41ed838b057209ac0128fed12034f643738bc28033240400c49539c6e2a4a4a2c3030eb2254a483d02f120d240638986d312024f44492871b12961d644a28bd493030f040c3838c92971c4c55b494597ae2f4432b89451c5d006600c8947138e4f445808925129640cc62683bd26420b141358981003e057491a91e29297252c5768bd5183a2dc42048e972019252e2ef8e3717662b5c609894b16b12c0600c8947138e169454e8b01178b1c0c5e1c6af0e812efe2038be296032c6c71b8eb2938f1b4c55349478b4a1abc8a3492da0024b62485c6550ada394a452c40927ad006600c890b27a224b43818935114a1d649ea818712a639144a349a58bbe252a4a9cc5515de310c9d78b730bbe4eea4a5c71127724032452c90b27a224b43818935177a256c5ea8bc30bbe4f540c38947114a2d324a3d341189a0ef499082c51fd9229638882e9114a25162038bae926b2c2c3ac8b3c925b4d0489d86d3273e009c9d283bf030e24b43ac89d11fd924b69d283bf030e4d044ad8fec924b2ef43ac8c3292171b4c480d28f179123b65b393bb24310066369913b26821bf490d939f004e4e941df88ed0032251c4808759121626944e392e1126924064808953125a4b844a54019928a1d645808025003224949d6835512e525165808025003224649d6894506aa0182580c6fd129b4e941df8947830e4d047f648ed929a1b4c37e939f243623b44a38ac595b21d645624947a68244ec369939f004e1bec2ed894713331d645ad90491841251e9a0913b0da64e7c01393a5077e251c9e948ed96021d64590899911d92c064a388ed1601253636986fd273e486c5db894d168e26cc1078ac70eb22b8a5a3cbc50eb2311a4d9c9b30eb230d48e08b6493672d1c8e08bbe929b1b4c4a68759136623b4595494d8da625344768b04976f2edc3ac8c24a7b7171c3a853d9875a0e2c1ed82b920a64a129ebc40717b535ae1df8d6b071524e649c895aa7ab4d041c691f3077e0f040128feca7a7061c7f653d189ba137c61153ad844a0c4a9d2c85f0e9923b60c3934111da3fb2013c1870de213ec0138fed25170efc945838a9fdb135426980e48da74d042d2818f0b7a0e348f990d30fb63fb41df80250da63fcc9d280e4a5ef1be49d646db8db63e527b9d2f7060925ae1078f7312d54f3e34086db0af54f2626f93c898cb17b463245f78e1617da9e6c03304494dfe2d6937ea7972f241ab8b668fbb09241c383d907b60d5416687dd06094ebe59e900d16e522b633d864e8ef3205c3bc487590ea4eba2fbc2e906b21d9445285f7115a0c142fd872ca7930ba41ac9346a78f0d549a353c5875a1c7c1b28980a7874b742835387a70e1fb29e0c409080e2f829dfc54f109208b297bd2f712d54b8610791c09b7f1c4c72987350caa0d546df51c185d2177c26d87110dca227c3fb8877060a4704979476b8ed621c28fcc0c710d216ba4c0c2f723f2260289dc02f25c1412610782e909be1c4489d9048a77b1d9443892f2a7771c449dcc2e9227502a60548310a76f101c45253b589be4ece174871111214ec60bd81b28ec31d8425b882f08d515ae098856b0a314ebe2ef8682a75b04e420782fca757083c6e553a9a01213446c153a782ba06ca9d2c5cd08e6164a9d1c6db0d0144c60389130a26b00cc27d48ed877e402416288ec9ccf141c73393089c6f119c204822d1c6e211c0bd888b226a0e429cfd1f3072200bc9cf53a1a352111a9cfc03309f608129cec22d2737399c3015399881238ba9cbc2f124994e56164931aa7271c3426d88a49f0710c47c153918d6216b4831538f8e361d329c6c36b26a94e2e35883952011) (ReplayFast.packedGroup 6 0x1dcc03a80050465400e04292a69ffb0b6416b80e49ee717b421f4b718e261d2c1658d8296df1c6c365874c96932dc45a4875916dd2dc67b9836f16e13fde8c89093076e0ed426280e501fe0f7a7f2d1d30ea13dce9808b709d0f171c7434f5d823e426a7a0c05d083d06a60d48ff721353c7e3a682c525160e3c08b819699d715a46754b7196e21d545b74eef87b23ba61db83b501c93ace1da874d1d2f0afc1ed4e8b8ad21762743c4c50e95399e150829f05ae09c2704c0a11c11391634d883f0ca536660458091095d360604680910b292bfe28a8d8115fe366271cc6f10de6046a07ac0f5016138de2f384130c1d15ae2b58af29c5f1bdc377834c9c3f158c9b44e078f4a1dba702c6430df537fe26e85069bdb17a410b86108e4b0bec80c44f38e4a13ca130c2610aa6155c5d14de38fee22d43964dc58b7217626b6c41309da14726b5c7211c7133de046808f072131367458268977f02445df4c3583b60e32488c9111e3e381c13c8eee9223244413a827b1bfd24466f682771dd106360c68910984b092c1bd49cb8bca18444e58c2180be183a5e9c0df20812f461788314978b074c80c4bc3805e48025dfc3eb00692eee0818142977303bc0f04bb7858609c25dac67f04a52d961fb8482968f01b40eb81151d0e05625a2c131166b15a428f4b2d84ea2b0a592c0ef037a33da591c2c704812c46266844095d3092c5744b058a524a9a57fc44b1b152bde27a811a95e34f448e48c2695cb06242c84ae38e460be437d4add82063fd2565c3e911c92b1608a86fa957b1c9471c49d18c221bdc18949cb8bca1a7c856861091cb0bcc17a803485f30be447249b380b244924bfc1d902ed25ce278892491cb0bec01a406180c223924b7c2c9048125ae0338f5c92d304bc18d478580d21e124b2c59f031216524a6c5a5228d24d6086810f0df524be3538740925316ac8e549258b3e163a3e7c1f50f9d247605081b4922f03940508caa922313e42c84901857e0b8a1d5c3ab1201240e37f85f692034d7452746d3a1221ed21d5d35b26c50ea61d483aa8bef1a9c16d43fb89ee121200cc01909aa0eb448083db0de646043a64027964e1554589401980320bdc9a08c4d077a4c844c082c51395006600c83fb004d15ae9b8872706b22bca1fdc54f0b4a0fec38087410b4a04c42fb43fb8a9e16943fc87550eae2eb45e08551177509865d08555176904e624d8740804f245c00c854f0b4a009c1308911122a0fec09c92f70df2145a1fdc8ed15b62b842a88ad484c3009c00c854f0e261cd41aa89030ad6394a013c9170032009c59688ed0a9e1b4c49285a504c21be417386ed11ea24d43a089d1041e12ac9e885d9036a06e42d6817b023a15e470f830884c324a42d2934113023fb41df8d6b07160b14130874d0de21b9c377871b0e824984252849b09560fec0dc812d25f51b4e2d281390df20b9c28c8517125204741fe92f7139e25ac49540278032153c3898e530e6a0d54013896f0ad7494495f8bd11fda19d41df86cb2011009e00c854f0e261cd41aa8e530caa256c48b85a5228e177c2b586d3123a009c37c82e711ea4eac4d984dd0bb216b425581b5037205ec08e85791cce2174203889115e21c44587491d923a018449792e112d115ae2a785a50ad604e64bf81388da700642a787130e6a0d54729865512b6259401382e727563812013c7130dfa1b4c013894d273d2466390864a922f16943818741095604bc0dc40278da644ec9a086f1004e4e7a09dcf410609006609d85a500321c043a086af0ad216943808741094a145c37c83ad027104ee00c85a502761be455e89948277006455e891702762af4562872700321c042d287410d5e25cc6b6835d123104ee55e8019122e04ea564c6590cc62cd248bc7010b4a39144b98bc28277006438085a517862af4562813b0032245c4b9d341130204e41df8fec9207018448149198eaa25ca48bc917123a0d6c48c456b8df215aa563c20f14812b1655e85a500321c043a086af158a04e437c84a50a2d04e62d2934113020e2c4e58261058a1d3437885170272103c98e49cb93963fb2562c5a500321c043a086af157a04ec4bf86f9132925fe1e083bf077a1694380874126823fb449b85d90e8e1294494851712fe1cc426c83550caa2474030896f125e25a47178902957b15a400c49a58bbe1a024a2c6670cc62a2209dc01902761c042d287410d5e15a42fbc4a50a3d006600c85f7157a25144d28ff9075a05ec0c783d906aa240417386f3250a16b456284dd0af221743f887551672400c5754ac58eaa311a480c3ad07b63fe40c392bf0b4a0e2c15c826b004a240495f8fec957b4e5c4d247dd915e1cb22fbc0190eaa177c4d289531ff21b649e2817b031e17dc17386f305e24a142d687dd157a3ff456347dd95b22d6c5908c251842083c9e445f7934a0eb41ed8ff9031e061c4a993c500321d5495f838b057209ac0128ac50fba2af45638e37159217dc7f68b5695930eb41c5802507b60ae495f8fed16312b1e59585f716c91f7656c8b5b16420ba410787dc958b49344d24abd89ba136c61a49cb804a09aa2fbc5df0bed269600c89778eaa251e3ab8a78928b1d54617484588122efa00cc019128e1bb42d28bc3108a23b62d28978908b0bdc17886f305ce1be44768945134a4afc47a8ff9075a))))) (q (q (q (ReplayFast.packedGroup 6 0x246637f86fd094e19ec66141518dfa1c0c1b883db02a2053495d806d0e7a1bfc37486ed0bb203fc2e085b920a63ff486f90dd057e24641c58a9520324e9c3b354718dc20c12645c73d12f12a5637f86fd0e063ff411186731949215e54a854f023a09840b8873d0bb21bfc37e853f0cf6098454b8c9b18e6331c01d80ef08a201dc42b8558875f03bc03b4261823a322ca38854f06aa05cc39e83af04c151c654b947099172a5c64594718a0251bc80d8cc2a8df1bfc37e867a952b1c0454a546d8e061bfc028822703f2088c39d910f1f720a7264ec81b10a1322ea368c8b22423252645c0fd20d6443c7db8c9d18ee00dc0b080eb034e048c645546d952e1bfc37e804728da443c33d8cbb18fa058407581a70246323aa36c6ff0dfa19ec64d546b9ffa0f6aa34d0f125b1519e24e80f9097e135aa32c5dd205f40bc2fe546383da51861538232a8bf1dec4b0456b97d61d545f642618dfa1c04381856b02a60984611545d89421092a2dc4a723f52bce37e870328b515ae2b58af316ba0d5c5de42618e020984381945d06ba155c58e545d8e021c0c130835d161d516e59486fd0e02308c08f8a20a8b31bfc38090fc979b1d645e652bb8dda33dc95d4a97952e51642ab86ff128a2a0aa2cc6fd0dfe515e5458cc5156d51568878170952f1bfc37e8701152e2a743338a7ea8a71c8c1a953cf88ce4f3aa28c2eb04960dfa48cc67b12313d0e35385eb0d3539e67858e79064e3d0aa27c5eb0d821a6aa26c10b030146b638091aca043194ca24833b0df508061639021047e0804189544b8a5e3f1aa24c2c726350fde1fb85870911511e49a8034a887405ca2154458d8219228a4c01f2291510e163833b047d51063608d56a87f1aac10d936aa87b1aac308543b8b4e105428b54398d82418aa1bc4d10992479a61ac1d5186950d638d86c10c9550ce2788b648c4f197c3135431838a06f467e542f80c603c415280c6a0b70f3c154905aa85b1cfc0da50c3a186431aa15d06322ee4022091c103037e048aa14c1bd1951509e2cc85a5032d509639f829c81eb013407a542380ae48d2a0cc28905b91dae26e85df081217f4233876aa15f137c9754e8da15e0e426e6c6a704be0e3c1c586f7022e060434f41a5a83237340d28e8ca19b09ec076908f0fce4332a10c6a90c2d507e085810f0b2150762de9284a8371cf40d95419834e37326e4c1a703423722a0bc7030df55056163823e8fbf12ec3ef52c58d9a13443a75237858a09c2748c4c10889395e774874e9bbf187c3128e569b9f373c0d281a11bbd373e6e781a71d2138967128db2875f01b42ec84c302c24b1407e83af246e461e07e9186875f076403683dd075e461c072541381fa38d67d480211f6d38a66db8e29034638d2a08ce23034638c2712ce33034638926eec4bb1bb941066d88da71b6612ec0f68ddd87c611248204dcd9bba06846e6540d8cc65032962c0fd258a503e00e8fb6a81b2ab455b86571561502e5568ac7149d50262ee9312a80f1d5455546638cc62aac32e8aa8a58b17640ec92c4a80b1d5452e46638cb2198c557516581d6069c4b0916503d1500e01e80768fd31eec3f45401848a090419b9016a7ff00b421053fd8072026a9fdc9eb0eaa27a29fcd3e50a26143c4ca53f7820e050a9fac75514214fce1028268a7e3074c1c391b4a647132499153ef83fe18cc12050c3a1860b42730c7270cf539760e08e5c9cbf33ec73084511cbd4fb62ec84c301fe135a9f5c5270ab14fa61f384b3086926de2d089b6a7cf00e403b53e5a0364f829f1c0cd01c2135a9f0d2210b4215a40bc85d902e214641b281d927bf04540ac53dd897e49ca9ebc01d27ad0df6176837ca7b307540ca47cd9b5636943e68da8a7af00c421051399b5e367c6d08da7227236a29eac03300620c0486453d3810e0a9413a9026a7970a9416a53c983fe0b0411f53c781f60aec17153c5898e0fc422353bda40e10d49ddc00f002a22ea9c1c3eb270549063519240a77312f435f53af8b3216f42c853ad859209129d2c11f25e94e7e0a98176a73b239401a812906290d8e1b1937187660f629b6c4c909054da637c86f30a914d8e2d781830f4a219a1d8c3b107b94d76240858ea6b7017c5df5359a00a15e29a3c5731d354d06312861d1ea1348e1538d22802f0f940258016a64314f429b820480f3018c03c48d7811e022c14c88d6a63b00ec08281a101de060c7038076a5ff07342928bbaa5f712e499752f781fa01ac0ed87c0a5c30fc47ef927d0bd6111a96dc08f0582039296cc4b307ce10ca953c105037a060a8c7c457091a463a4d8c1c313614a4608881808f2700ec3c9528f838a050a8a2c1cd2289491607c84bf093a02bc0108482a483179434d48279086209a90fc39525b5486e0788076935f17ac90049338de61bc40c78933135d486625d81ed208126562d489948a57136c2955215a402097c8f852018d4e48528f2c64512dd404680882268243010409049a3838e268a4cfc323133d24a605589289be71ab46f951d38d52487a4c9c1db132522560768894930f1a944c3496d81d625b20c6c59f031937b63558deca393166c92049378b4224da8e0c71906ce4bfa85dc2b7217544ee0339358a24b07048f25045854e4112834c06526d9412618f8c96a083189483483fea06706fc5dd500d8f8e) (ReplayFast.packedGroup 6 0x20fc3539491120a3e2c8f38741179e16ac2c1549198ea4ae4391833b0c7e1bea411c67d04e1084e29082b501fa208c6d984c104265244a76421380d61f0c3e390830f7e3f440a3814306460c9c001810724f636bc046906b03a649fc6d280e51b520af41098daaa9db4cb4a75d06b1b49208e29082b50c4a12ec41192a9291a10ec6da8db107c2125c0299221083d208e41088231fa240b40a194e9802208caa73c63924ce1102a72c0c91f6d538e03580fb01c9538618e834120a2367a1cfc31d06e60ef46d783cd073d537e1b994dd833e0652a6dc1c1055221baa4ccdab00e60d540bc80e7019e230c8638037000a3694a5e860d266a369c0fb9011047d448e229843521e343c403e5043879a070404382af018e410c408819f22460e6c6d083730329438e04382af20f90cce1978333065e334405d80c50962054c6908db3097252ea690c31d18ea47f4748843f1b62186439191a9007e0cfc6908da6865f058c1975035854e0ab46d590e31b5140a625c84bb293236e2197c15318ea0cbc6d7833d068a41146d984bb295e0b2c6de43399f8e36d2199c179066636bc197cda302a636dc19780ff01fa36ac0bc83cf06ca0d9c53d8a710aaa29aa197c153029e01b418e8db718ea40a46688179066a0ce41978da7206a36cc822d1a91f5140d605d80c50962114425984bb1b6a36f404880e5058a36a40fa8231206a01f2814cda302a6052c0a7806d063a030c25881611b5a0f3471a8db3096612e425d8db51b7236f404880e505920b1415f8da71b5236ac0fa90452052067c0c08da0a4e3432493854d980de31d486380751b4a00dc0fb803f006a43246d854d78682369a9f7c2a3054a0a9c1558da91b4e4fbc6de54d587a6079aa69c1631b6d534613a8da8a99f05646cf54cd81fa43faa65cda91b4a36ac14c827514711f868ba87e0a95f12e4a578db8a99336bc1e583a2a66f4cbca504883a66e3eda335c61b1b6217ec2259269110619aa879d0f31f6d531e4428da4a98b4e846d954c3819a0b8aa60cd97070e52fe8288da09e9f021c7a754bd838652ee2ea8db8a20b40343dd910503c2367c0cf94b9063e36bca5d8087010a36a46d08111253552ee43788bb0eda001446154b9846a415c82680011add52de31284bb20f6423c21a801507fd4f7624b93dc84db03cc0e1826ca95f12cc6da809125ed47ce24b8db0a04b03cc6d14fdd8c3a34f43e588151fba19f433f8db5295e3f7a7eec6d10c3a0a9c35b426d8da218741539025010e02140068da91b423f741198387058609cc3e5826d102a19f435c5025854e019c45d878d204a07ac0fa886b04e636a435c925d1fde19f41c191f2a96b073c0e38db90b163682a57d4af29673684a58c1bd1b4552be2c594ad9b7252ae0e18da2a95301f466850d7a1ae367aa53d3c91b5152963f1882b0d79528ea4f8cd102c636dc22494a1a03636c2a4fc451293b17546db549b82c2059466884511b6d52663a48dbca92f03bc6d1549383ea524ca4ac3ff1b65524e0fa82b50466524630c8fad9f5a523e0108faea91b18941f184bb0875084e0f782750426428c90bd2171fb14b5e14889b28c5f18bc96b548ba03619ec35593649c4302840dc4bbd834a3882299c5330a5a1bea29ec5370a7a405a503cbbd140e047c58554898a861bea572c59f15c9521e26f91fea90b0ddc12b5481899e5202a41c6ff0e0607dc1135481a3ca19140198446a8ff00842205173810e45caa3ec05f084951ee02a813ca8bb016437f870128b951e602e813ca8bb0faca2e4b2583422c92a3bd2b925620a7aa3ac4bd116d51ce2b18fa88d770ac435d5445903e41a4a0dc01308654f665b28483214a1bea2c1c1d50b0606629d3c117032946f652291bd14e916060be9006893f127c2c09322a5db178497648ff91ce23fc33488f6a74702646fd52bb89b6154c2824e298d524aea678ccf11c514aee2d384151b3148ae00d802b044d47fe23393a30aed45ce1579072a1df1a9c8b94e258d5a3e8a6e8c6f30dee192224ac099092934ce045808f053a022c00d808f00561aac113829899bf0d949b84cdd9ba2389266cc08b011e33746998cd904ea337a699c27704f234ca6a7c0d501a623441e34d2f8de634ba2fdcda50bf636c2485c08f011a48aa47fc90b11fd34c645490ef1311337666e8d3104f6353a8b2c71b0bd6511220cc6a908314296019803106013836354860e9bd7137c23393b311121a02288c5a7082a14448e94b31853e0a8470690de965f00c427b91ff27b2163a581c4730b76163a1c8c5e50062097c17f920122be0e44265819309052bce047809122bd2b26355841b1bd51d6e12f875b152f0a7c54ac0f7015d17a62f4821723a50e261c486fa9417158c0b94769850e1da248cd0a51131215e3ac8b0a8cbb11d434c45c195922cbc32e8b308207040c0e68142875307dc8f242618dda00ac047801b011633dc4e488d082a32a5c2a7811d0dfe1bf4380870304c205e40b888570a0205441d48371079251bc64d8cc3083a122c48c916518f90ea637e870302a60d9459487571605054642b854f023a09840b88179152e1cf408f8a95141606e4a0d926502224aec37e870306e201b439e85d902a203e42e085b907522f12505cc8b10ae047c579855714152a5608e854f04c205e40b8836502a61bf4550875714e1)) (q (ReplayFast.packedGroup 6 0x36a401e80750eda1dd43cb87eb004a36bc0ee8d0d202100960dd81d3004a49ec0a1420399a203bc0dd90cb202e220c0008003007a41cc6d282ab0562080c6d5950b1b51220e80b80ef0376220c03a800b2565220e03181bb01de405c85e90551b420adc0e98dae88bf334429080df1b6e14942938db91b66075487f94811b42368c6dd8dbd01de4c9c80b90bd007a36921e6cdad0a42033422f8db30a5236e40ed8daf079a53aa22fc0e1019a117c7db4643819a037c441431783aa1d3a0f9cdb309760c746d180df224236940f98daf0c860c5c0798dad1b560d948cb43b181be090431991e51b660ec48b750ff83b2076c6cf81dd1b450ec66dd80df047e0c740a78d9f076214a46dc81db03aa36bc6d08da320a207743cf85330fd643fc6d543b181be08fc0a78d9f1b760c7412086190376051c3d08fd1104a1dcc1d88cd108a601ec00384368763037c11f814f1b760334299816d1b4636ac1d88dad07a6470c535844b1b6145be06f82410c6636ec8f28db3047e0c7430c81bb1b6e113c0a78d9f0a4e051c3d08fd1104a1dcc21b8d1d000e36c403d901b19a140466dd90111b5543fe36a88b0a19712ec25e84b71b6636e4a258db4a02f0c7406680df047e4f240fb8da91b4a021c158901728ea43fc6685017863a4f246d482b1010e037c11f81f71b4a007c12280cd1f6e33440ee88b71b7612ec31c8db2a023038406680df0c66460436692b922dd190e0dd82b709760fdc2948db903aa368493d808520e50fde8348ddb010e0ea60078da90876186495c420383ba36ec66880ef01be07dc4429327255a36cc30c86331b7a12ec8f08db100be183480841dda19607746de8cd101de36bc0dd80e101be018c63a8203063a407c6d2803d275a08fc9e480750c32190c32281eb1b521db43b890171b660abc871909123ea12e46da8db907ee075433e94851b41080e0ee8dbd19a203bc0dd82031b4a00f485e80751b421db40ea87971b72051c2908529290236ca101c1dd1b7a33440778daf075236cc229820300fa36e43b681d5220f1e5ca5f50cb83ba36f46688daf0376037c6d582a904d60c741d1426b99a236bc1e782a901de22146d2803d218609cc13a8da903fe3e4c7c5826b1b66186434a91f51b6914f68638da483bb334407781dd1b42075429e4789a792021c6d4453d8d621d421d1c0ef079e441c1d1420381de06ec06680df08a614a425c878505520abc6d58da9050a0b7a0eed5110376334404281dd1b66186c25d90ca83bb04fc0bd81dd010a544407086b119a231d43c48033040607dc0ff853d1b4a111c32388b7202e12dca838db48f13041ca8880df19a21e2425b8db52a1e0fc40dd80e101be036447f8cd118ea221418e92b51b62017c7d88bbf05f218fca89cabd087d1e2608380850376037c3c4551181be334405c82b1056e0aac6d48daf1b5607fc0eb81d31b3e3684a85950f9b4a00f485e950d863a08faa85d01f07764a52a84c063056a1874899c8bb1adf21bc0028d6e9fbb01c447f80e524fe0b1c15e8da91b4e36ac04381f5226603c47ee9334a8eb076c6d194751b71541e2c38d2907ed1f867db8cd0804b07fc6d481f71b4a00ac01295070c8a1efc3f08db2aa0f1484019950529e636caa82c4cf088d52ee15294a181fe36aa95bc1d702b142ee15482b7217546f615282b1217736ac6de80ff098a43726c6c1bf1b4514ce07d82bb04823edc07d82bb1b760144029937d1b1a014c6d880510bf600846cf8da329ee0aec47f831d18ea05cc541844b1b6619144538fa90c7e36f42908533028e0cec3cf8daf102642ea82fc3350682541a335cdb107c619aa717c3cd1b5e368c0df81f31b4e38bc3e38fd1028e14a4a5d4e2f83da03f403583ff1a0e43946de82a3054e36a42628dab24fe0edc8cb41f3858e03f46d181bf230e406c7db92f71b62007c6dc83e3048214a430c81f3028d1f1619081ed056608c43e3908f1fa241f40059066879b0c846d183cd037e0c5c6d381ed05661f141184317a94203f41908da3079a0e5410581bf027e0d541fe9505062e38bc95b95071b560f74154905f0c2a1aac3518a311352534282fcdab148a23841058069237a29d4107829920be4ae425d86331b79541e15d83d9232d4ade1fe820b1b76184c22592b6aa0b0d5487983dd14a1540e22c844107d236c2899c8ff0c3e18746d991331b791af630c82c11b520aec6d582c91b7a019415180e3019e4abc871886b20f61af435f86d10cfe36ec6da86391b6610ec1f191f3a3e6135a8a5c377030908de0e58065064e003483e908b211e004411b400d801600348a55501810e07d499a54ff85460aec15e8da71b5e07d419394fd846e40ec7ff54fb9b7a038c25d84bd096e36cc6dc8db5087a53ec2f585b91a5153ee2e58fdea9f30a6413a8a32a9ef06fc0e094f59b3e0d046d747bf8f7e03f466847bf83de082c3228db30c6636ec30c80e701a200f4229807723ea1db43b78db5212203fc3df8dab04ea49ac10a867d0bf60fac24b8484a9e714a4a78c7491b712b161a0815902262b12894c8650b69428e1528275218644a485154cf8a4214a4a6754ef858e31d4017811729de1bec55e8721048d53be01782c70c7a0902a76c81b0f2e524418e8341028e367aa48cf931f1636cc30c86330872114c6dd4583870e235463a81ff1b2e) (q (ReplayFast.packedGroup 6 0x3946d990dd057e369c6ef864d150918ee07e84c305aa36cc03580252242369431d8dab238a461c6d880e521ba0f8c22482bf1b4e48646de463ba0360b348908da501fa130c16a8db31b4601ac0128db107c6112431d8db5012203943908dad07a61f146de9041058e0f7453547c59b4636b41e982cd1b4a1d2416283dd1b520a645964721a7de368c07982cd1b4a05846cf81bf0a4e1f1425d8dbd058a1c823e2d069086518ee16a8db31b6211249f78da301e60224259863b1b5a05846cf81bf0a4e511231dcdb31b6211249f78da301e60b348908da501fa130c03580250c764b6c390d4f91b5118ee6d984b3011201a46d18da7208236f43a48daf038240ac82442d5a91e133458882d51b4e18e431d4533804a0a8c15585328c7736ec47f806b004a03f480d906b25b643749be85fb299514cea718daa86731d246d742d59b46133421f853f1b3e06fc2908b110c3201ac01280fd042636f44ef87491b7636bc47f832701ca051c162879f1b520a168168bc68427368c6cf81bf04250646290843e828301dc003843481a705b46d64025832233440668fb70042007483580251b76406c2fd8db101b2034c9f1841915062aac22a8cc50ada36da012cda3004a369c63a82851b560a9c0798140850b033406f82df1f324f8a0a0c0251b4e05046dc839b050a02140058da103a2074c6cf8daf05aa0c9c19c4141828207646cf414183aa36840ed8daf004a369c1938141067340ec19c439b89720e6c6d943399b5e00946d3819119a2448464b8da4850b064466891211b4a00946d380670376031c3c68fd1205a0ce46cf82851b72076c0ea8daf0282368219cc0251b4e075c6d781611b5a0c7c6834285832233448908da51b4600946d3806703760b5493d81d31b5e1f14142913a85ab064466880251b4e06ec833814306460a162928dad02da36da0c8c0251b4e019c0dd81911b760b546d781d703a6076c6d18d9f1b4249ec6dc80ef010a0ce46d9839b050a3f448b088a31b5a14848ec8c5b1b5636c4153852d807e4152142c1911b760b546d781db1b72074c6d180ef067236cc1cd8da1010a00946d3806703761dcc8638da5050a031a1cdc4bd096a36f42968db4850b00946d380df055a0a9c142433985aa36bc0e98da1010a368c07781db1b72075c6cf927b004a369c0dd80df097214a4677896b160a3f446d582ad0ee636a486382031b490b560c88dbb004a369c0dd80df05660ce46cf81d103b236846dc8da3010a03bc16a8dab073641740128da700ce06ec951886f1b6a12f425c8dbd1b6614b61f889de87370f248cb42d59b4603bc0dd83cf03ce0ce46cf8da301de07446d0808503b236e40128da70566019c0dd87b70f6a1eec841886f201a0e6c25c86191b7a0b546d94339804a369c19382b30376037c63a83390282051c6d08da303aa03bc73b8db9233636ac2928da512e236dc1e6c29308550ce63cf902d004a369c19381bb01be194464b90e501e23694142cda91b56080e14289708323525c19c80251b4e06ec0c88db30c3e114c9de82b31b5e080c81b807c832306446da8089004a369c1e68db9067206ec07080d901a631d4a848dbd0a6636dc44190bf218e01d46d88da5006e00148fe83e91f621c8429686190c761bec45d933505fa0ab46d592951b51220e04480251b4e06ec3b6877110ca26ec6d781d31b4215cc2d94533804a369c1e68db908b601f43b687710f2e26ec6d781d703a6367c6d0852524f64a3a0c8c3f1004a369c1e6865501c2037c63a923b1f8e3f5430c85331b6200fc22c80770eda413469e8da90c863f7c95284f10322203610282708c8717ac34a864a8a670384066845e8673038406680bb079a36e425a8db5067211648f9445f892e135a19cc39b1b7a02ec1e68db9097236cc19c90e6879b00946d381bb03b2076c6cf86511b5d0e6e05d80c5004a369c0dd84bd1b7207640ed90d71b5d0ce682687a30f2e03140128da70736186469e8233046a36a40f58011079a367c1938daf03b6368c6dc88a3096a148419c43cd8376038406f81d103b236846dc84b51b6a0fc434a83b184e212241b9917a87371e5c84880bb004a369c0dd839b1b5e0b546dc81d90ca2367a1cdc1d703a6076c6d18d9f24f636e445184b50a424f146da42d5817603140128da7037603842d684b51b6a0fc49e290d703a2368495289cd0cfa36a40fa948484a311642298db11b6619147d842038376075c0e981db1b3e49ec64c8db883e703c486341dd9b623ec46d9415581e20f2c15490c3073609cc13a8da906e620fa012c02502aa33440a7864282ab05540128da301de07446d081d71b5e033406f80750eda1dd484887eb03ba08fc9e481eb03ee36a46d28d0d04a236ac13982de83bb053c0124155804a037c06c80d318ea00f401f8da51b6207dc120823f0e460cfc0aa9270804b367c0ee8dbd03e6009480b8da283e707cc6dd8643063a368c0ee8dbd1b3e06eca6685331b5603cc15586d1040636b41e683d3028e0b543f5879e840736f41558da3063a06ec1988daf079e22c440687e283e7190c0ee8dbd1b3e07cc06f94cd0c720902012cd9f0376037c6688da301de00946db845f028e3f443b9807d00ea116c228803d1b7636cc9938da483bb0ec4066801f1f6e368c6cf8171004b334407782031b7a0ec40fb81ff1b4a) (ReplayFast.packedGroup 6 0x23a41928573098636e2192c4b100620074238846f07ca122c2108db0835b12c4080802f099e13442658db31b7236d42b9898907ce377a0a0c14b1b4e019c0888da1010a044c17e8101005e0e540e381410b6620c43ce81ad0962133c26884cb0f1e36cc6dc8db5106a15cc4c483e706ee1f4c23841ad90621e740a085b3022236841ca814b1b4e0454089802f18ea06b430c86411b660ca41928da88653071c17e8101006207d41bb8f4f1a7a061425987c30ade36d484184890cfa095a192c6c11c0906b6418879d028216cc0888da1038e0e540a58da7022a044c0808031005e425c85e81ad1b6a42ac7028fc51b5215bc8a541ad8062050485e85b30222368417e81c70296369c0338113022a425c41888110f3a0e54080802f18ea1a4c7028da90e860ddc4eb89a30df606141d08329064a176c2ba88910f5e0f440d6469380ce31d433e87430df61a4c3e750bd828216cc0888da1010a0bf40e3814b1b4e019c0188113022a425c3c7883510621e741ca8101005e31d46dc90bd1b6a15cc4c483771b523814349867d0df611c41f38db30a86541285ecda1215642ee24484850b3a1642855c0670cfa1a543e7c7cf1b51425e63a90971b7212e425a8db31b6a3316a828cc52911425e63a88931b66425c2598db4912714fca8248318062044c08a8141022236840e3808505fa052c6d380670b66031c25888931b721f1c1ca802f18ea20c46d984b31b6a425c30c8d3d1b521a5470250978d9a417634887430df520c663a8830912731d425c8db31063190499445b3804600a401280e7212d05060888da1038e0e540a58da702260bf40118029005e00946de814101ce039426084c3097e36cc6dc8db50c4a15cc2d9889310624ee445587d38cfa38146d445b3898636e425f8db50ae602ec43485b2828336f43e9814d0222368404282fd038e052c6d3806721561e344358031028236e482e8625088636ca82ec2fd277219f482e41418296369c0888da1010a071c8558031232a36cc312814112be36b20a0c14b1b4e189403381111b42021417e81c720fa1dc483d81612936050466850ab8226044425e84bb096e36e46d98db51fc24f123e9c71b0fa541760888da1038e0e540a58da702260bf40178e051b5241247a747d39b7a04446d081c7072a052c6d38067010a045408982fd020200c40178c750df617ac7028da903ea0ddc3e982570cfe36d482480c70f3a06142b78fc50ea541260898111006212f425d8db91b663f847d447d3810a0bf408087d321061e743c38185097612dc2b78db31fbe36d2702c38d04e1052e0a58e04a05718fc32386fa9bbf11c4411c37310452af607e8cd108a601f217ecabd1b7a0bf43608ddf054600bc1204abd85fa377c151802f0d620adc15882ab1b5e36a46d58abd047e0904717d1e70d4e50641d38268957b377c151802f047e0bf41588da90d2e0aac6d582b71b5e1ac455e8db31bbe031405c82a3005e31d417d83430df613e412086190c9238bc4418cd09c5f4784683cfab1b612af617e8ddf18ea341c6da8abd1c5e36f255ec031005e2414322869105f62af2717c2a31bbe00bc11f8d071b6a131c17e82b11b521a5c0188c7505f6544a683c2fd1bbe0a8c01784611c5e0bec8158daf0682341c8248dbd056236a47f786a723ce0902824c0310c8a541427a94ef023540ae17d82fd1bbe00c463a82b7055e36f46d486450d262af655e9504a02f008c01480fd21f5341e7178ddf06820bec0188029004a341c2608da9070e046c27a843ea02347946de4e2f9bbe0a8c702c02f047d0bf66ef82a3005e08fc6ef82fd1b7a0ac46d48d97056e0ef46d742fd898a0bf231ec9ad1b3d0bf66ef80c501720a8c018801d004600a4017802518ea039417e82711b520a941578dab1b5e538c66882410c3218cc31e86450f7e36ec6d98da5203e0c745718341224604646cf8007217a368217ec0290546008c6ef8031003a00bc63a82fd1c5e090431e8e049c5f00c40148023003a0bf41b98ddf05460404017811509f204646cf84891b4236d471786190c8a36cc1c68d3129e138be12383bd26660e4a6efc0231b4e377615a8dbd004a131481a4d07a37a0ab46d34cc589961a449524c99a12600cc2214c97856a14a431294fc976b019403394d71b3d0e8e25d84b71b6636d404888a684a3368c0df831d01ce03246d5802504a236b41988daf21760e8a29ed2ad0a7909460df831d059200941e9906d10260e7c59690671fa21dcc03e90c704a236946dd863325592cb60df8101000649eca6e90aa960b36bc0e08da29213189421a42038572080a45dc4cf004a0afca71801b00fd220e6d180ff089e36e40e1802500d6461c3e28dbd097a3edc01091c51b6244846d286191106369c0f682b5117636cc260843f0a4208cc8d387c69177113c6dc8ddd07fe36dc3e58163104a367c294948c9107009403580ff230e1f146de844f1b7212f47db8021224236949e389090c6e43cca73948b063a417c1b28db3247a367c7178dac8f8b0afc84b47bda2423692390c67f0d7d19ae6d481eb0c770ac45da444fa93a03f426182d51b66368c03580250c7636ec47f844f01ca1c846d580f30cd61d2416482c51b5e369c6d481c1079e187c3de8d3c8cd736ac6dd80fd1b6636f4368901b20d619aa390c06b098603f40128dbb11fe)))) (q (q (ReplayFast.packedGroup 6 0x368425e9002828b08c46d590250062110430c843f05fa36dc0a28fd10ee640346d386391b76116c03e4145822a367c0808521028908c608a8d9f020200c411882bb057a0ae46d38daf1b5210fc22085210c322d84194d03b178d08c6014814d804a229a0a5c087022a367c17e8101005e00940e5814b1b5605346d382bb03e241cc1d18dbd0c8a09020f8c2bb02af00bca86414d822a367c0e5808700ca0bf419381570962133426780c71b7236f4408926c829704546cf81cb00ca0bf408080310296369c193814d0962133426792af1b7208c46de414b8296368408c8117022a367c0e58065005e31d481581f101c612c426684cf048e4abc6dc8dbd063a08c6409926c83e331d40a58da1022e046481582311b6a021c018802f088e07c429084b7065236f418e89048463052c6d08119022e00c40178c75098e08c46d3902b088e14840d68329822a367c0e582fd0202442c5b04231898e055e08a8d9f03960bf40808031064e05360a6880f07490536830908f029244fc5e3414b822a367c0e58395049204040bd814d030a15bc0ab814b046236d47ef867d227108c608081151b3e072c0a6818505fa021c2b781570296369c19381f5006208c4223852121163ffc234909c846318645e387c7102247b46d14157899a131c6dc85731b69052e04382fd022a367c0e58065049205ec0ab80c71fa24abc4358031005e052c6de81f10c3218fc31c927d1b7636d4368867f0d7107c608a8d9f03960bf40808031005e111c290908b035b0c74121414b859219140a54157822a00c401784b102ae241432282fb15ee111a0abc4b11b7a12f425b8db91b6a4b8493e86f71fc1053608a8d9f03960924043806505fa00c43d3879d20c2031c25881411b4e053422082c9096200c4a7d843e829b12c408a8d9f020200c401290171b4610fc6a88cd08297091c223831d0a423ffa0a0c7a7211e07d41938230822b0bf4080803118ea044408981151b4202140a081ad029636f415f82cb058a0b246d58daf1b52369c812837700ce055c0a68db3112636e46628db5131212d4825414d8282052c6de82bf1b560b246d381111b420b2c6d782c51b520ddc81281ad05fa0534872831f1b5a0584668949b00fa368c3b683cf222d05360a0814b1b7a0b246d38067022236841658daf058a36a41bb81f5057e36ac81281ad01c6021417e810100621f0c84790830f4a41f412b8185096619f40a641578282052c6de82c91b4e0b146d481f5057e36ac81282cb1b5e038c0888da1022a044c17e8c750c3219046d983290f5608ca0a5c141029636ac15c82bb1b52369c0ab87c303e2186469e41f182ae1f0c0a0814b1b560aec6d382b91b5207d4a4a8141029636ac08882bd02261ac40718031088e3f849044157822236840a0814b1b560af46d782b91b520ddc15d8da703ea06b407182fd020200c484187a504ae061433e867f029b15bc2448db4829705040718115022600c40178c750296369c0a68db32056111c0ab8242829b04446d081410296369c1638daf058236a41bb81ad204a021417e814d19a2018c25d80c7102207c46d683cb074107c60888da1035a021417e802f066a090c30c949b0ec505360a080cf281d052e81281ad0282038c0888da1010a00c40a58db9097a053466883b11b6645a481280cf03e253aa1d8d0250c4a07c43de414d835a019c0888da1010a0bf43c6902d029a36cc6b783fe829b0504071814c864b116c6db414d8062053421f414b8062052c25d91b71b65052e0339025035a05040888da1010a045408982fd00621e34816814b1b5e06b403381111b42021417e907d0282038c018914f1b661894a5b895f293636b20a5c0e3019e0b0c6d481f529260ffc668814b1b6506b608894b28297009463a8fdd0a7e36ec31584468283368c0a08dbd209204446d081bd064a11c46da81411b7a00a40118025035a0394073814b1b4e019c04282fd020200c401780c70f1a1e744358f4f0d7e36a433e83b0864b0c946d981ad006245a2192c4711b6a05046de8029004600940d680e501ce052c6d3806702223684042811505fa00c431284bb1b4606f43c6832510d642ec33e86be88e305046de8029004600940d680e501ce052c6d380670222368404282fd020200bc25b84711b6618946d181bd018e1e341928f4f0f3a21ac6dc8da91312208c35f4471835a00c421f81411b7a12dc0148023004a06b407280e70296369c03381111b42021408982fd0a423f846dc81c90ae647e2192d4a3277905060148023004a06b407280e7028236bc0a58da700ce04446d08085022a044c17e8101006200bc63a87450e921bec6dc81c9064a36d425a8573018e1e3c3ce8869106a26242db83730a4211c41388da91e9e186436644718cfa17ac238950507ce36ca192c691217506b619281ad1b5212c406881411b5e052c6d381111b420bf401484c1223e130c6d98dbd1b7218940e48f4e864b052c08881150b66130c25f8597064a0f46a4b8cd0864b368425f8db5098636e42b984c11b7a368c0798dab064a220c32643259b4e13046d98625154506b60888da1296212fc0888da1010a0bf4258814b1b4e019c063879d0f1e20d40d68dbd20fa41ec080802f1b6a0c941388373131236e42668db30c4a0f9ca518434864b36d4258808505fa019c3c788350cfa) (ReplayFast.packedGroup 6 0x36840698db30ade162c4558db4804700346dc814501a636cc08a8d9f004600a401284c31b4603940df80fd19a2055c0c8c5272939055e0068db9023636840698db3022a367c17e8101103e1e14044844d1b6a36c42c58faa828b008c014802501ce1f02006c02f001a369c0ab82c72a1a00346d38157058e04546cf81cd01a636cc294811b1b42046408b82fd020200bc63a91450f4220940a2908b010e02240078da91b6a10ec1c386191b2e091c34b83430df50516017814482af00346d3802f1b5e055c0c890251b560aec0a2c1450c3209020c8cdaf0322034c6d98101022a367c0ab91450f422094830800d1b4e0734294811b1b42045c03282fd005e422c871800f1b5210ec1608619048e1c7c1a6419181a636cc08081151b3e055c8a287a1104a41840068da7039a14a403282fd0322422c87183a88323046c6d0811918ea40946d582bb280218640a24157801a369c0f88dab204a0c7408a8d9f039a034c6d98529005e090c35e823e801b04546cf800d064e0ca46d7400d82ae36ac0698db3032236f43128193022a367c0e6852905fa04040a2800d21150ca66d181571b56034c6d9811b1b4204546cf82fd0202007418e83231b5a0f5c92f8da9010e0ca407380ef0fc10ca60e68529103d064e0698db3022a367c08082b9057a36a46d78327065245120c8c1571b5604546cf81cd01a636cc29482fd02020afc2d9881f0297046c6d08031005e021c0448da9029636d20abc1151b3e07340698db30a520bf408090251b4606446de881f005e021c0448da91b6a055c34a92368323409408a8d9f039a034c6d9852905fa0616312814082af046c6d080d31b6604546cf810106e60e1c6d78327228a44248f6414b89961a5413881930911050690393bb0875046e08d81571b7a008c0148025057e050407f80e48283055c2628dbc823736ac81281151b3e071417e808500ca052c3c7886d0236369c0a083271b5e055c6de87491b72034c6d981151b3e14a40e285b4829704546cf811b1b4e05041938daf02ae36f40698db3097253c20a0cdab0282046c6d380d31b6604546cf814b1b5e0614a578cd1113a368a0c2cdab029636bc81281571b7a04546cf81c5010a034c6d982fd020253cc845414b8282409408d8da7029604546cf80230052009425880e501fa334473b8da2828340940ab8dbd0236369c08a8d9f038a034c6d982fd020200c407182cb058a36bc6d4832706ee05040a58185096615bc6da86c70911055e08d8da7022a367c0e280d31b660bf431284bb03220e846d5902502ae0c9c1d28dae874306440698db30236369c31281151b3e0ae415e8da91b5e07d4a7f8327192e149c192d49d1b7106460698db30236369c31281151b3e04040118029004a064419280e7204a05140728dab064e0c8c26184bf1b5e36b46dc8db507ae4504698432581a636cc25d811b1b4e04546cf81c5010a019417e878d205a0c946d583b107fe35bc6684325822a367c08d8da702ae0c8c6d6832723ae36ba0abc0d302ae36ca0c8c0d31b6612ec08d8da70c4a04546cf81c5010a0bf4080831d20e605160698db3022a367c08080230052009407380e5098612fc6dc89ad1b69046e017811b028a40942eb8daa828b046c0a2802f035a052a0a2c0d31b6604546cf8023005200bc01284b1097612e46de8db90592414c12380e501fa0944668411b81a636cc017811b058e051411f831d2052052a0a2c61901a636cc08a8d9f0202008c014802f004a039c81280e51b56130c25f909f1b7236d418e89ac8237046c6dd8145204a36ac44183d0828b18646d7811b1b7618b4319814501a636cc6de81578976052e08a8d9f010a071408082fd20e505160698db31b7a12ec08a8d9f038a021403282fd020200c4017831d03e236ac812823f27921e1c3c680e31b521e944358377030a15bc69484890e4236d208dc17b01a636cc08a8d9f004600a4012865502360b242d981450962039455e80ff01fa368c3b68dab0f2e414418e826a828b0454069817b0caa046c16485b31b3e07140428db300ca0bf408080230052009443780c70eda3f440ab91451b72134455e80e4823738e46e886490dea046a069c1151b3e363408a8d9f028a052c6d383271b5e0c941d0861905fa00a401283a501a6229c6d540d3822a367c0698cd10742186417e81010062409423484cf201a3f440c844698062424c7d443a5857a0b0c6d58da9204a3d3a0a5c3250742051418e81151b3e019401786450c72427c9e4823f1b7a36ec6d58da9058e1b448128daf0396052c95783970fd64f2a069c145063a04546cf8031003a00bc16a8fb7019e034411f843f1faa369c27a85490646034a192c3a5064a36ba1d2c3a1028a0c7408a8d9f006200bc1938da70c8a4f241d2823e864b0c9466884b1074200c40118029004a03f4072927f05960e96a7d8fa8864b0e9405d80c309620e8430c81151b3e0bf4080803100fa10fc29081431fa240346d386450c7236f46dd90cb06490e9601884b10202030c08a8d9f0eda1e5c0c8c191028508c608a8d9f004600a40128230874300c48d14231a2ee03fc6d790dd064e369a0a2c4c1003a05147d78cd0828b08c46d58031087e13d42908441022a367c08081450a5e36e40e681491fa2409430c81151b3e0bf463a900d1b4e40ac32281171b7a)) (q (ReplayFast.packedGroup 6 0x4094006837305ee47b440788130ee241b4a6c83471b3d0ca66d58dad063a40940318073001a0094821833302dd0bf606792ad1b4a1dd43f5876d21220bf46d7832b1b3e0cd4194432b8eda424417e8daf019e4ab46d287750fd61e5c0688c7503960ca418e8337065a051c290852729890ca67c58da91a1a368a17ec0cf255a369407380250662091c7c581eb214636a2142d2ad1b4909ae812912684a348ec6da42439b3e072c86b41dd88a2115c0ee42139f6236c20f8c0ff0bd6038c25f82df23ce0a2435041938426369a0bac5e50c2905560c980fd19a207c46d58dbb02aa090c6d382a7204a094430c86311b6605d46db872f0cf609ac3ae844d1b6218346d281ed046641343b690c684d70e6c6dc802304d505d66dd86311b6618640c980fd19a207c46d584c502aa090c6d382a71b4640940ba900d1a461eec061839b03ce36e41e7833884a3064c07e8cd103e236ac6dd84c502aa368c128907706aa2a1433c836f06da05c41b38a6b148e04fc52983cf05d20c1c387832a84a305d433c872f1b6d090e0678633048a0cd41288d9e832713146dd8025032607c46d582a71b7605546d19025048636dc39786790baa18643188db91b660e6c0e181410a5209ae0b28d9e848736ec0aa81f11b56090c6688da306aa4094262817500fa1dcc3dd9025098a0094473806101ca0b2c83a8dae84873ebc0b691c3004236dc0b08db113be367c2278db30a8e11242938a808327090c6d3417588ae11446d8917f1b6505566d681f11b5636ec26281750192032c06780fd1b4633440aa8da703260a146d4826b05fa070c0e083391b710bf61e9902505fa36c401f90da85fb0a9c812831d233636940fc806307a6003402f8bbf006a36d41f480891b6612cc813878d04e6204c1cf826884d736ac6d68da319a2369c1358d9f054e018c1e99025001a009462c81591b7215941cd81c322264412142c1f11b5636b46dd81751b4603f466884c502aa369c1358d9f03260a9c03183d3204a00340128087050a0c7462c81591b7215941cd81c327a641548828da5007e18646d8860d0ce10a160f88dab07a6439445c87c70ffe1d541af426b864622720c9c17501fa05e20aacdab1b460f4c06790250c664ab43668da50cfa431c3e6876d1f163f5c18e94f704a20554a7a41759b5a36ac2628025032636dc142817501ca023c6d4826b1b4e18cc3668fbd05f909ae6d68db7050a1314194826b07a6368a194cdad1a7a439430c831f06461b346d78d9f1f7a464c17ecaf30ce109ae153902504d50a1681282a305960b141648daf1b52369c18f83cb21ca09ae847904d0fce1db416882751b4a4484668807d08ae11446d88db304630fa44ef4193898a135c6d59025004a17546dc8da30736070c1358da700ce08c430c828503260b2c1628daf1b520c7c83c90e283271b340c980e4850b01ac0368cd1133e367a135c02504870b24319931484630f4c812802500ce0a9ca8091051b52334404782c500d603920f8c4c518ea03fc15f84d71ec603fc6c9419395e624fc2b3867082eb01ac0ba4191863a055c11a8da682af0c741a0919721b236ba0a5c6b1058e055c6d4814b1b6618e464c824082af0b1c3cb84b70d6211840ff81571b564f2495c831d068238bca608d9e82af07fc1638089059a40940ab92ad1f160d045da8d9f10de07146d0838724ba09c435382a082af206c044802518ea186431c862d0c6e36cc03483e7087621bc2908ac526bd052e163882b212212dc33f814b24d636940ab92ac829712dc40b867f115615bc4158dab0296055e30c86be829719fc1638797212200340128d4d048207ac12b8373203253846d04149a03236820a2c45324d1046e012806f25b636a43b6882b11fe039486e82c91b5636f436884b70d7504660e192a281a703fc3e240239b46334401180d31b560ce405d80c500de369c06d80cb18ea0c9c8cd8da505be0a4c7d94023822a009401182bf20a50456006802b003600b404888ff1b6a36ec2598db30c623f2a069c06f01a6369a011cda319a236ac01184b1004a03940698da70e9209446d783cf19a2008c05d80c504d622146dd8da50c66430c7c594d081a739dc19c402385920b2c6d38e771b5d003663a803101a636cc08d8da1022e046400684b1097612e42598dbd1b7236d42c5905d091100366d18149004636f40a5800d1b7205140c881151b3e0bf40808ff48047034c6d980231b4e18940068db9029205140c881151b3e0bf46c68140829306440118da701a636cc08a8d9f05fa055c0a481931b7a189411b8daf058636a469e87cb104a4aa4a468d071b69052607181910046369c0068db901a636cc08a8d9f020202dc8128dab04620afc15c81491b7a36a43cf86250509064e0c880231b4e04546cf82fd02020b2c1628daf1b52072c19390f482af06440118da7001a36e408d8da1022a367c17e81010b1636d40448157032636f41658daf039643520c9c157023636840068db90b1636d42b781910046369c0698db3022a367c17e8625046e4aac6d7867f058636a20abc0e3032200346dc81151b3e040405b90251b5608c415f82b9029236f46d48799105a055a0c8c00d1b72034c6d981150322367a011cda300460b046d4808705fa0aec6d59025022a367c03282c71b5e072c43787b5079e072c0f341578236) (q (ReplayFast.packedGroup 6 0x1ec03f8cd101ba114c0aa8dbd29560aac1f384b30112409403f8cd100c60034012907d0f1a41ec4098145115210ec6cf94cf066a0d0418e94c91b590516155902500fe334403192030eda186429e40dd89660224037807b204a01fc66880dd1b7605546de82ab028a1d8c03c8619007a0a120a2c07f19a2073c6d7814b21cd03761f3807b204a01fc668802511fe03942628dbd21e2051206dc2a5065d01ee6d5807b01ba13040aa8dbd004a01c486f8da905623d8c4c1848b01b6055c24d84a51b6a36c425b867f07ca11b4419886b0d7d037606d807b18ea36cc06e81551b7a135c7b1814d03220b7c24584bb00fe334415c8da902ae126c2528db51b6219fc226846d21c210d20c8c3e707c647cc6da414d89ae3d8c7df40dd9b66038c0a6919701b601ec0f88da700fe33446d180ef0962038c06e80d700c60034012815520a612fc6ee8dbd1b7236d40e1808920fa1e3483d908f10264aa445494cf0322367a0f8c2030e7e01ec06d84b11b7651dc31981f104da08546d1426da792407c14f421580fe3344077873f001a009411d91e11b62128ca1385a11f3e10743068e668407038c16f415798ea1d020a6cdb300f6036c07180dd01ae36ec03f8cd1004a055482984bf1b7a0b7c6dc8db5029a00fc01e8db11b4a183414991470cf5053613981571b4e05346d282031b5219fc44b415783261db48488fd71036085445481571b3d053699684a90299085684f93c90cd5055e19b815706820adc6d7419380fe33444618da2829b09cc99681ed0f86085484185f50cf618ec8a382891b51036e06d8da70c3205344808dbd0c4a36cc91d89831f62130416e8f632395053630c807b1b7605348c082df057a402433c414d80f6036c6d382d70c3200940aa8dbd0c4a36cc26088a7005a110206dc61900f636ec15d92b125720b7c14f86ab0ce901ee01288ff00f6036c6d3806f066213046d9861b01a636f206dc07b11fe009430e861f1b7a36cc15f913080f701ec477807b00e201bc03686551a5e053406d872321020d3a06dc07b00de369c0368d9f01b6236c6d640db80f6053406d90b2829b01fc668806f1b4e01b4a4b8daf0566090a03dc26d1b7a23fc32a807f19a20094195807b1b4e19341c990df01ca36a41e882bd010e34f46d7908f209a1db403e807f19a2116422d8db11b6e455c86589bb1b7101ee195826d1b7a23fc03f8cd1004a43740a68db308a612fc2618db51b720f9c0a288250eee064c80f8da5007a01ea0c9c07f19a20f9c0a288250eee114c47f8723032601ea0a6c2bb11fe0532195c8ff004a0e6c6d3833105764ac46d2832b06be01fc668803d23ea12fc6da439b84da36f403f8cd1004a0ad41c990df1b520f4469e904d0eda0e6c6d984bb06710e6e03f8cd12a0601fca544393856a23fc03f8cd1004a038c258832b06720d7e4538db28673114c3ae432b80fe0f42136c8ff0671064e03f8cd1001a31d4001803f007a36c46d2901f03ee49c418e833f0c7901fe0c98619065636cc03f826d1b750d365628dae83270cac6d9807f1b76064c6d3861f04d90ce601280d28327064c6de94cd12dd0cae07e81931b7a22ec6d584cf00fe36ec47f8da300d6009407282a305920b141658da71b5236bc0fa8fad0c3208cc84787e71a1a53aa0c9c0fd00fe36ec0c986190c3636cc30e832b1b4d0cbe13a82d286573edc933947e85ab0aac83e419380fe36ec0c98db304db406c6d8844b203603f403f8dbb20d617ec541937d1509064e260807f1b7623fc012826d1b4e064c6d580fb21b9064e1368da7032601fc6dd86d111fe14cc6d1806b004a0b546d782c701fa039216ac4bd294a22c2136c07f1b7623fc2998da305aa36e40e1826d1b5e0cbc6d590250da20cac458432f85aa36e46d181c3097a01fc6dd88ff0a6601ac01280fb21be36a469e87c70f9621a440a93b90cfe36d48d78fc684db12f403f8dbb11fe368c012826d1b560af4a71432b80ce01fc6dd88ff00d600343f387e3211e480c119932d1b6a07ac6d283f100a200d20d6c32b0329064e16a8db880ff1954035815500fe36ac4419187285619e203fc1ad0caa05546de807f01fa3edc0108fa929ce064a0d6d3ef204a19540aa8dbd00fe367c6d1844f1b7212f40df8db31f5e14a400f805320d236c4a4683e31b4e10ec30c81ad07ed01fea69865502aa36f419781611b5a113c6dc84bd067214846d1835f00fe36ac1a691290f6901fe260888328fe01fa1afcda3065e05846d6844f1b7219540aa8dbd097a0ce42908db31f5e014c6d8932f089220843dd8855069a156c6d58727110619e21a6d02529a90ce66d181c3089e36e2197c1611b5a504c6d9800d004a056419781631b6e368c2278db90386148c19c8dab204a0f4c0f387b920f64cda19cc65502aa36f48908da5238a417c8204337839a073ca7a4331804a03fc86e432d81de0c74031800d004a0cb46d583371b5a0cc48214337865a36ac15d82af010e53dc077831d00de009419a8d9f0662376c8b9927b011a44044538836866303fc15d802509620e8c86e81151b790cb612482cd06510cae1b991ec865336a4a7b831d1b5640940068025066236bc1e7833906560ca419a8337065a367ca6c8b2d25650ca619883291b5d0ce66d78da9011a36841c9837711bd0cc60398341066205ba195d4f7063a) (ReplayFast.packedGroup 6 0x219403d800f1b6614fc6dc8dab01b6369c153807f19a2148400380e700c6368c0e181191b6a16d42d884bd0ade36f491d86c11fbd003e6d580db1b4e0a9c03d8521022a1db440d904d001e03741198015086d003e08a876d1b56036c6d382a700f6148403f8cd108a236dc06e8531001e36e208ac07f19a236ac06d8da700f6148400380e7022a36e42988db708a201f208ac2a7097252ac00380e70235036e03d8007019e31d40a980db1b6614ec2a1931a81b701ec0a9800701ce033c03f8cd101b61db486394c681b701ec0a98dab0a42001c07380cf00fe334440d80db2936059444292d91b6e36946da90c705fa186421c8d1d097636c46de93dd0f7e1a546d440db903601ec0a98dab0a4201fc66880db1b7212e408a82ab054a36f4a488da8822b001c067800f0c320912007c4b91036001c073807f19a2018c21d800f295621ba06dc07f001a316203dc00701ce033c06580c900fe3344006802518ea0564199807b1b6602046d580db1b4e0d0419a8347067e36bc6d682a9079653643b687751fae1fac16881151b4a07dc9388db123c21864956411584e60f2c154831d000e033c13a8da903fe09a41b9839c81b701ec6d980dd010236ac153807f19a201ec6d9800d004a0564199831d000e039c8f0875d046a52e419c8db12936413405e8dbb1b5a1db4a4c8da2810303fc003407b801a00940ac800701ce0344065807f19a231d407f8d211b563ea47489035055217b4391834d1b4d001e04080071b6601c403d80db1b4e0a9c03f8cd1204a018c01284c1022a055447f80e5058a36a4043814120fa3d3c3b8861923d2084a0a0c115000e36cc03884c1004a055447f80e505962c1208ac0071b66045430c8e91028252b429f935e822b04546da8dbd000e36cc260802500e20504582927f1b5219fc06d8da703ea020403d82a7001a34f43e19083105a095c1b984d7091611bc2b7817f0291050608a8db50112050403d80db1b4e0a9c81281151b6a022403f8cd100c602040038db30c323ec42968db08283020403d80db1b4e0a9c03f8cd1204a018c8994115800e36cc91d861901b6001c6d9807b022a36bc1f884c10102369c15390251f8e3f5429082371b3e14fc3a94115800e36cc1f884c1010201c403f8cd100f6036c6d39025004a49fc6d48fa92476186422f8d3d2a0236c4826803f0eda486c22b8db70a6a512c6cf81cd1b7102060038db3022a02046de84b704a1020601280071b6601c408a8dbd096e36d483284b100f6036c6d382a7204a01fc6688081048636bc93f94fb1f8d04560a08db900f6036c6d382a7204a01fc6688081048636bc0038db300e204548ba414180f6036c6d382a7204a01fc6688081048636bc0038db300e2009425e84b51b7a36d416590648103030c0038db300fe334403d9025001a009419981590a6a14fc6db8db9097a36f40aa811508b6447c1358daf0f7244346d14007801a00940a080c30102001c290833302b1050606d8da701ba01fc668807b054e0504812875d08a236dca5e8da28283036c6d380dd00f60a9c03f8cd1204a00340128081000e14840ac831d2971037631280dc800f02040368141096612e46da80071b71050603d80db1b4e0a9c812811b8282061406ec61f02aa36f2003c07f19a20094832949f00f6036c6d382a700fe334481287df1b7a0554162861f1b5234f43e5904d104a1db421b80072435020603d80db1b4e0a9c03f8cd1204a367c040861901ba36f40aa83390972008a06ec07f19a201ec06d8da71b3e0a9c81287df0976061422885290649020603d80db1b4e0a9c03f8cd1204a018c06e8dbd0c4a12ec040913281bb367c03d80db1b4e01fc66881550c3e114c0408d23117a008e0118db881b703741608da9059236f403d902500fe33440a58dbb0da2046c6d287e501b619f433f87e71b6a1dc49ee91e91b61046e03d80dd059236f40a58dbb0da201fc66882c71b5e01bc00681f702364d6c6d891e90eea1fac4588da2823707dc03d807f19a203741608da9059236f407180d500de00346da867f023647a46d8805f006a0fa41f78db30d42114c543414b81ba0b046d48087058e36bc1648dbd054601ec03f8cd118ea052c6d9863921da468c91d83f51b6a1a8425b867f02ae350c18e84f3067e367c0e5906e82af36a41668156829703741608da9010e0b1c6d782c91b7a0a8c03d902500fe334403184bb0322052c6da93dd07d6125c7d5867d24821084a5a805f0f1a36943ea926a829703741608da9059236f433f819102960b1c6d780d500f64094166800d039e1f341e78da2839f01bc0fb805f0c1a350c01a8677044e0fbc1f6871905de505a0c8c07f19a236c4226814b01ba0b046d4807b059a06446a194f91b49064603f8cd101ba0b046d482c71b5e0cb46d1414b81ba0b246de84bb05820b1c6d782a301c60354037807b204a01fc66886190c6e18b411e8239029636d422f91e11b61052e6de84bb1b52021c166807f19a2118433f86a114b62a1c2268db10296055e6d2829904ea28f20a5d02500fe3344031800d18ea017c3069271028a089c11282f11b5a09cc53283cb0732409a0a2c05f0c1a453493840dd80de00948328db5028a03746d9414580de009426080e5005a23fc6dd863923450376037802501ba36e426180e500fe3344a4f88e681bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcda08dc2fb023511d60de931c846b00fc11a447188ee2cba237c087285d00662fa801888db12cc9ab41558b460552143c2872631003e07f800e88d31664581445f8bd650d2227c0e927cd10f629192fa886b068495343818b360e02217c6a3230906760e8819c87ff03e4a2d43f78b422cd21e9c3bf1e3d0f4638a8df88797173c86943b18446089c0fc94248753016c80743a781d6456a1d2c1c527ed0e8e13b93fc874312fc22f439f870e03340678bc5189a042c710439d83a649fa1cdc6f11a3d091616382448687177432c855306863fa21ccd1c102b10e4e2d0856723820d7e9ef916b0a310d762b4899486b71374805857906af04749d8434f8bc6474a1a6cb39069a2ce43898759138e2c1a1a6c75516750d1e2d08e8a86874b34423433f823e1422117d01b02e1051e0a38b09167a0d6c57c4147828e2d2c1ae8b72828f0d5c1ac8bd6802703a401c80750eda1e5c40d808300c6073425c8cef0a5241540098147045e10ea19cc33901ca173c72b43398b9a462219bc6c123ce1a84353883e866b169c28b4333978633e2198c2eb06110cbe77d83771dfd0cb618986f30e690cae23386db0d010ca638989c6864f1c4c49d43258d4a3e8a0bac6a302e90bf610788730fde51c42ff42ef8e2e0dc2170d3c117d6101460642d5881204ea169c1bf03c50b062ee870d0dc904ee175813a857718cc9d642898e36171c364874a850b19644c5407180e22b2a006c4b70019095e12b8207151d09e68d4843e84db0b1c8bc426b837e3592103c20704ae100c541426984f609dc77142579972081a128c11f1ba9090e1b4831281771564428885310361ee421980c30176078a120c4b90a4610cc64e8558847b1c6c3a74239a26e1d3a11bc4b50b5d08d622b89b1211a0eba112c1050f25085625a9286842706d402a81b28407018c21741ff84964caa0f8c25f0722240c76641dd8d064b3c1bd41cf8d4e451a0d6c10b032d064e02a8f648323015405741858d3e0a7c265932482ff05fc32b865f150505fe54286651551055e2df8ae482ab1b9c7df414b806609a413782c51051052602280eb03464a040c141418d4e097c14f411b9f3e495c1d3811125720d4a08cc8e50631045620485fc81bb092c79240db9352514a037c09100de0b247e140cb897e127424340238046382c6f782751c01031617b872481831bfc9a640bd8d5a135a040c5531db501fe353825f0d3d01f623d918a80f703cc16a4025834e416a011c0231e4209e4778402384f609dc775401583a606c2007c2bf05c100361f29282800f1bb43a0400588ea000e35291e68003000c18e80051b4e000400394bb294d000e0028da7001e367c03f8cd10002001c073800d004a02046d582ab054a0aa40018dbd1b5236bc6d9815503fe114c03e8015220e1db200ac3872536497480c859f1c41002e1b8872f02e10016003800101963772001c001055236bc1528da9055636f41538da7018a030400380e701a2032403f8cd1001a31d43228f9306760d0c9d0852129b253b43b64001800201fc0058db51b46008c6d9800f1b3e33440028da700061db43cb904d1f8e48ec290861929d2228a005c00f1b3e01fc25b84b50015000e6d180051b4e003c6cf807f19a2001c00080231b66039c03a80db000636c47d88c5b0c3214848068fd11145001600a8007019e531c03f8cd1010236ac00a800701ce033c01290c70eda1dd484887eb00f636a468680051b5d01ee3ba87eb0eda20ac0408dab002a00040118db3000e039c7c58f930c3218e46de8dbb0da20b4c13989a90cfa1ada00ac001063a00546d3800f1b3e001c03f8cd101fe368c44e8daa802b0c740118db30186003c6cf800701ce01fc668807b1b4a03fc6d190c7002a41b4194876d24f61fac0ff8797028e14848768dbb2022001c07f8dab1b46008c6d986d1097a22c46dc85831b5d01ee00380cf004636cc0fb800f00fe09043228dbd219605c2011c00f1b3e01fc25d84b90017008c6de4001801e367c6c68000800b07bc8514001801600046d38005001e367c00380e700fe33440319055000600f48398da5063a0372002c007001a00940438089010a36a46da8da103fe0e1c94d925d203216147104001801e367c00380e700f60f2400087730f7639446d14001800e039c03f8cd100ea02f4000800480f7002c0078d9f00f6363400240bd801e4d7a002c0811b56003c6cf800701ce034403f8cd100c621bc83e905512d61db484780050a4201f411984310c3211146d9407b801e367c00380e700fe33440438085017a36a46d085712071002e00380e700fe33440078d9f1b5e072c00586511b4d002e005807f19a201ec01e8da501bb07dc00380cf047d01ee0078d9f1b5e072c03f8cd100c6001c073807b20a9036e03f8cd1007e064a03dc00b001e367c6d7807b1b4e0c9c46e407b8f12002e0058dae802b419c81b90c68017001ca508015010a3684005831d001e367c0e5807f19a200340128da3079e419c850879f033e204c0d64015863a003c6cf81cb000e039c03f8cd100c621bc83e87b520c2003c6cf81cb000e039c03f8cd100c6003401280ff1b4636ac82883cf224a3684a6f8bb8801f001c07f807b001e36cc29a853b0a8636dc00a876d000e039c06580c900fe33440068c7500fa431c03a81dd1b4a00dc21e900e802b) (ReplayFast.packedGroup 6 0x2f845ec8bdd17be13742ee8759173e1d0434590631aae16b45a78ffb0aed0de637e87130df61b04762944320110dae99c848307f21c4c37e83790e821a2c232836b174111963ac8bea86f311841bc8bf517f22fdc45287a910f220f42498093039e2b4404c81b514190de6230846506f1188e601848f91ba153c116884710ee20449a9446588121f8c2a7822d091e211a1bcd33909060fe438986fd17fe1d645d387410d160dae1b58d5727b10b8644b83770a9a0b8433d916485c30ddc2a688930ad61194338940d083a13743118b871816300c5ff82e10e0e17747548f2b06f240ba311c4dd08ca19c4a06841d10d210247548f691e5622cc1bc862311b71d5460246239986177481786230e821a2c7bd48b388122e245c1885306861ea45be88790e3a4efc2a244658d1e15ac338940d083a22cc434437788ca0ddc38988db11cf2f843ac89c7173d236e0e7871311b6237e5fc8759138e2e9246dd30510da236c5bd8beb17d22b3c2ee875917421f8c2b08be509be1c341b58b0d05d6083c48348db8812236c54448dd98061774729930d0caa2d4c08a82ed1af5236e38989c711a705fc3ac8ba926a622f643c8849045a153c3f1486d8e262ffc3ac89c7174d1afe1b78e9c86d70dac74e437788ca225c982841d1126503433888690ad619f426e84091e5621ac7548f6f08c6214c1bb83791ebe1d243508f7b0bb617c4158902f16223da431186bf27d1214e2048b8917060d0c2e18b7c88cb214c23286fd20121a343a04465912e214c436889308ca22ee38d8e2a88cb1074a06867110d215ac41f867d08123d7c7b7886b1e2e118c23282b311621a343a68f7b0e3a49847b4862512121afe8d586be86eb2e1c6058c0306ea1c1ca3248b98eaa2e22459c4091163330c3a048ab97f21d645d248a997d61d645d048a397fe1d645d3486d90da225a44ecb870eb22dd2436c6a7083a24bc37486990d821b14a0686711992330c2468c7d01f2135a429c2c310a61cec35393f30e361c4c7da874710da225e5f1875517c121b6436889397f222163aa8bfa90db503420e886b106621b4441c75517d521b6204886890d73de47b785731d5121a6600875517fd21962b98bee90a7451c20e87410dd21a643a486c1281a19c46648c93199a330c2b98bf5114a2f9a422c25f23e201fa41bc59d08f601f49f8859290672fb44228c00906301843a1935d00691fa62cc87e88d2316642de86f50dde163c34888229057018488d459b8b3615a43f448278d8226ba411c5bd0e9520562ce911890270efc363874c902305fc544480fa50a1bc42cc8d8f0b1d20362ce847b0d4a26fc2c98fa509f206523f4c5bd0bb11f9e38d823d0e960e54358837b0dc21a0a3f2c6c126211f8e33a8e52866b103c19a47e1870e06623eac5eb0d4e1a8441f8ec48c4f1784313440b87c6102a3e9c21b0d5627423e7c36907b107a635481e88f9b1a940f4c5a3258107961b492a0816f1a9c34d406d93423f8a035c1e9016e0792030c06106aa01ac47d875511e501ae036806b0ada05da3e5c59b244d1f162b784828f8715bc0c146e38dc60c1a3e0c0ab0f7f1ab415047bd880e40ba190cd6111a6359a18fc321063e39ba191c3231e1d1eae2f586c126dd1ea62ee86570bf9001e353800713851e863888bf28c9f1bdc37986f90c9e4e546e84137826e492c37c8cea89470b0c251475d8b52147a323c701126a143c1d4464197fa313c75c8c548c7f1a6473343418b32168427d415382a608fe0278fae82a708fc0a983410eba51cc0b941539f52191c31f875d047e08ec0a992230dda282c02794e50c8108fe3228647299a08fc163874c8ebb3ebc00f87a90eb91e7ea2b894519c22aaa3aec6450eb91e76211841f0d524daa3cccb1509631d54589433f867e047c25847938f262eb43aa8bae8f271d5c3ac8c0a8f1f020c0448dd28b0f161c2648b648f1b0b3c4ea4789a5e621dc4598d048f0b168428f451d89de14723b1c75514f11d76323874c8e8713e427b80348e6b01940348e728e4b2adc52082cf14f51c8e0878cf88e4316646e247198a1e3f02372c5e10d6647fa36dccf928f21852256c4ad23f51b4606680cf0b7a23043a846bd886a381c31e425da862342c0df8cfa83971a9c2f9825d0d35071e0e381c5037e072c74741c78d7a06f40e38e628d7b397472c46bb84be434227fc08f09fd1ae60e98385274d1ade06791b08d2742c4396466b8e0244f232cc3ad071519467bd8f2b0cfe3dba324c1c3039a39a2191c3231cf51906035804f288d18e62de931088e318e40d84117836206e42cf8bc481b34e9c08b80d90b3a11c4472463d8076230a31cd331033918de23690e125b118b679b8d6688bb15447f5882708b917fe38f85bd0e9d17ee1e18b6e8b9b09e432945bf8a9e05ca2dbce931a16114474a45b59bc6426a2d9c6c123cd16c600d93fe8b5f153c3fc459781160a622c1c2491e8515d60188021027915c60be84dd0acd150e2a187b88acf4d641be456581e60b443f481e68a8741841d2453d9fce51e2299c0e922a113a627492468a6305f41ca92168a5b0e5c1be44f384e20a62157c2b3055e3bea267c9550b1d12c696e8308895313c42e58cff0e3a1d3c76581d3274d128e37986ed0df22032244c113256d045e08b819a874f04ac09a8034866f06f41d342fb8bd6)) (q (ReplayFast.packedGroup 6 0x1afe2d985eb0d273f1c329462384961f9a2bbd1b50b2505fe03080d307bd05360a6817f08c715b43f4414d94c605fc43485770c461e4c2de8061260e2d54176897b09aa118c2478c050bba134c7748e57029a1d443788ad50d624ebc4df817b25a23022311c17f0b7a1e4c3aa857710d2298c0bf8061260e2d4c176897509aa118c2478c030bba134c72b8ee9029a1bc43a88ad3275e26fc358817b25a2301a2bbc56b0aee2a222fcd16d0fb915de0bf87930fd216f4983886914c61d545f1883316aa0bb43cf854f0b3216f42bb93110fca1ac460484272732118426c858e8aef16f49838b550b3230142ee870f12f240bc26d8bf2891f018438d82891cad118e03086e70dd616f423484d51cad0fe6107811f2016211c42588770fee0c2418586e120fd0dfe138923705861d321bec5eb1c890d0e2b087f882ff0df419488a906fa05fc44e834307f21c4c2318bff15a62c4c175820f0b4615b47298dbf0ff219d42ed85df06fe301a231c75914d50dfe35285b30d823f1c722434387f222ac26e88a306fe2eb456991c116a60bb41cb8463180e1a949b38a1102fa15c429685ad100a50e460185dd0685118e1cb82ed0bbe092c7c681dd100a1ac444890930e222fc21bfc4dd08c61d6456185a3091e28040be837f175615dc1ca90091b06464436085ad17462ea438894088aef05f426e85670b5a140e2b685d886ff0bb42ef824b25a20dfc3588805212622443888ba2891f0bb49b3895b0d4a2e8c5d587110bbe092c448880511120dec9c5868288c71d648e08b4287f31bf47cc437d8ad61e7c1be43d1925a1d3a1bec79302fe21a4247837517f6302c26e837d162a0bac1fc8ad5041e11941e8846288cb1c1438d8c050bba241a231c74d07b20d5423143d192f60f42231c20f275635a460486c118090fe67cc80610dce25ec1e8874f0b92171ca3543d180c20edc1da8fec86fb1c0c1b18b551f322b5426e85a30e821a9460485df04960df41ca87ce86fb0bb41bd81dd100a1ac444890930f410de63968693115e17e491443758eaa2a221b5c6ad01560a7a1a1c70f11210bee233842682ff0bec38988e705f61c4c46f837902fe0bec531871306d6177c1ba896717d61d645d083d1068628240be837d09b2137c5f290930ac2170c38b86310a890df61958f950d62218c8048d5710160e541be8b5087a32fac2338be90fc64ba42b08889111a2f9443084df0e1a42bc44885ad05da4c1c5a8437588ce102426e83750caa394c2a7822d108e21044459001134a4e442bb436b82fe0bec3898c070eb2271c5d5434380c20a2438986fd129a1abc759836b06850de643682fa86eb1024233876b2722109a17dc8970ad605fc20e82fb0e3621a41bc8bf9180e1e7c233840906e90de6442806102fe107417d886908120de447f864108ce0a2424386d50d9e3ce47b893e301a50de6204837908ce4bc498443798eaa30221bac76b26fe109a1b5c917019a075472b434380c20a242d28741123a084ca168ee924b20f6a17dd40d0ce20dd4434840905f62fe46038c0b1806119c1a1842717e21ac484942fb910a236c26e84090f520bec0bd817d06d60de217dcea905f606747414375970a2e045bf8b871706119c20486b3084d05fe53e8a7f02fe0dd41e8819d08c610241fc8bf917ee1ea443c88490fc6153c2818edb09b249dc5f743f982fe0dd41e886bf09ba118c20483f902fe0dd41e8862308c610240bf837507a2234a231c86d06e90fe60bf837507a20fe45bc43d18e261bf4a1c85eb11aa075493c86fa86eb05fc1ba86c10bd61c6c3a5874d03b623545e2927900621bec9b6873b0d310dd644b856b02fe19c4a06819d02f6107443484091d060dd42048bf918060bec9a94375833a102474188db081205ec3d4888505f721e4424887120021374905822d0af2141c2318525039a3db497f417f82fe1bac37886f50df20dd4232881128721b042d982fb11764c143ea86a71fde46a499084cd07a1204653e8a7f02fe0dd426c886d151210243f1854f0a06211c43b87a91509124e017913487f32e042498b7a86eb0dd433d83f8891f22e45c343f9a2ca117c2a682fa86eb225c1ba856a86ef05f404c81aa86eb05fca0686710dea136420e83770e7e21a42048ea908ca0fe434c8bf906ea21ac3a48f5e88cb1bc45b2858723110dde0bf940d0ce20ddc26c841d10d210241bccea90f260de46058c0306ea1c1c2ee8f5f205e0ecc1768b5286f3236c75487a90eaa21e45fd884902fa141c509811d03650dde20e8b8116f62dfc5c48b8308120d0c4298b7d10d62d94170c6c5212505fe170873f06ee05fc2f585b30a9a0de20bfc37702fe2f8433a93550eb20dbc5cf417f94fe0ddc2328409092605fc5fc8c0309ba123a0bfc37708ca10240bf8bf70f5221e442487e30a9e3fa42b08bee82ff05fc170837708ca124c204841d0cea394c754854f02fa08b442388770f521694507449388122dfc5c38b83117a1ea2232c86d06ef0b8439e873f06ee1c6c2f586c10b661d342a6902086ef225c170856b0ce2503420e84930a9a21a42048ea9112611941bb88b2892719c4a06841d10d2102475483f917f211965c3817d0b4a28421fcc88508123aa4435885306ef05f41b5c7550b4a284a170c37708c2153417086fd0e264ce424183f90df60b9c1bc836b17b6) (q (ReplayFast.packedGroup 6 0x86637f82da80e301c444180710cd22a6a038c75500e22a220a3c6ff0d523e5a038c9ad028e195423f86690bc61bfc4d788ff00e2082c10c8a5d0e360a24128830d0df61f9c13c91a909ea087a128ca3f07b24a841ca8a6713160f7c176837b059a09f4403407188fe051c4d783690caa4df437f88ff06260c6c02e80710c9d051e12881470e4e1e4a0a3c25108fe26bc39386550cd2051c258828104a219a447242818aae19a423f85e3135e19543ab8b4b05d21cac10590b90fea212414085a51fd225e44e3472ba6fa4dac1fe86a9222a04748f18059246912c64728727028e155c2f1875716962814174811f222a0a061fe84031c1a2ec2128c72904a212c43aa872b04a21c6c23f89af11fe19546038b5315a60d643ce85a5041626ec75990b9241e1fcc3f687c910020a045c383ad203a2272140c24b28a20a040bd809303691cae128847f135e1c9c32a879909531c6c2f187550dfe2d4c508835905d2047c9d291150fea0ff4424860f20164aec39f8bf909522fc2128d31704a211fc37f89af0caa1cac3ce820b0b4a1d043548a0b0806375408e87dc941719a4548479d8e361bfc9be936b0d521e741f4864f21911e763ce8f4100b2478a128c251262d28068c884d51125094632a89af08fe19a4395871b0bc628041058a0b21721fd44248a0d141e09441168fe91446287c519c59912f1283e2018a90941b1bfc70683fd04a208b47f48a23143e168c254d41d0951282e4fc825107fa100c7068b56940319549be936b07fa1aa429e80b514020ba488a811f13c5280655f89f914022d5a504c5630d25280604c811f00011b3e7ae811f0d9e1fd24ebc4a508391bd60b583d8899f1bd42de84cf104527562088e0c938f2e8c3348bc0937f49048af86c5090526ee02b805b037126be66f89ad8eae29e43348a6a9353276c530817d14e50d4e38f892d0e9a0b241a949a3882a3832162c2c52525267e49291cc932b262c3348a33150e092c531498ba0e228fa4c4ca9b0aa62a7a4bdc6690aae2a6a4bac0df019a0b7a330c6610e4e339c54446618cd2198455743bb89de0d261d38cea829f053c1dd8348920b1c7c1e2890492df177ca43496b8b321d024b3c01d0161257e2cf818912ab084c05881b4847f05cc11f817681b73e7c92b8e4d01b5254638084eb0df514661e180e487730ee41dd80e4881f169c20b85190a2e103c1d344178b4e13b427783a7082e147a2f7c5ef0dea17b41d385188c9b193432584cd1ee524ee09682f8923b076c0724901a60e13446ab48e58eae2c222ddc951213511fe393879e88fb1d543ab8bca88d316ec2c7846908fa11fc3ec48db89a222ca2aec6cb0d920392274c55d09d121a605585ab0369203e2d193e28f43168c3d04693a57e236c927426b807a09aa137c69323cd0816102826e901721747ca458185d20a12232c46709be05f475a857c864f17242ec406d80da1f5419388690faa240403681370f3211944ba8c0b14221b6449b834717e216b42e485c70b7a0f745fc8b5309be0ba42c0880b170e4c4c2ef85dd180e22ec601480b87b603fc4058863101e0f4a2c0c395075a16045c344658eaa25ec5098937068e2fcc2d685c90b8e16f45fd84df07ba2d541748711123a11945c493130bbe177449d446592f60f6c44b880b11ca11941e9491d926e2fcc26f8395075a2e2448e900687bb0ecc6ab836501a60f724a8c17d270d24ee60288bb181124760bd817d123a2fea496d2c50e99247627593ae90531b04414843f22c9245e27f874c9213061c44b49078766353c44949058b921d3a435c5c70b920ed4435490180da23bc47941b7836e43dc07248fb9c420392479c1310b5215a40dc89b30eb923be09885a90e021d042b485d91c42171c05e4421a7aa1082472c8e51629005611c80150e9d239e85282788b9b1bd437c85cc91cb083c56a456b81ca03e48f1414d8b520d7409885690bb223540d9406d829a1f54036836f254101b6036856a8237191c38f8f9f260e046c2e4819687f31d545a9406d829a1f544a983f900d9203e379865887f32a2c2a9875517e10c9606784d680db21a4407814d0faa191c1d688e7064a0f6c03688e515161d545fc8ad307f22c4a036c5a302aa3efc16b82d9250a1bb4036485f911e065c17f885e864b168c1d69303064a1bb4373898125161b82473ca8b10d205343ea879f25420d543aa86d90bf22f8246fc8df249d23969fa8a1291bf1724405480f829a07943ea46478b7a203a059c0f70165018603086468a3b018428e44ff80c213fa46ec0611ddd1d0e0308742875301841d443a780c20e9a1cec0610739236e03092388673018419c411980c20462469c06118c922f6030906491730184938414580c20512069c06101a522ce030946a9157018457148a980c22542452c0611cad228e030942a913b01849a2489780c23ff2449c0611dd122160308ff690fb01849ce487180c22efa436c06111c90be603082f890d7018448b441980c21062431c06121bd214e030927e907b01848ba481180c245da405c06120a5087e030821e81cb0184072403580c200d2277c06109dd1f9e0308f8e8fc7221c43e47dda846478a3eaca6b0eb22a223d4c36d26011e8635692c08ed720ac90047178b7a26fa370c0611fd90c967df832500310fee2de93af07f6164a367c8492575) (ReplayFast.packedGroup 6 0x35e33c80d70cf5194e4a881190822234443e40d786261bcc37c85e30e060f7c3e781e901fe035c26b464d8c9a4b1c06e464d865a18fe33d821b0c4725c415e87ce8ba30c341ef4315862a0cf40b740d781ae1cac98884cd204115c607781e680eb0d843fd87ff209a1dcc46180750a6602e46eb8dc11a723762284c25d06c21fec3cb85090ae203ac0f3457199a6336c8b08cd48a5736546ad867f1b39142667e8d1b22c2342a256c51518dd0fee26185d8861b03fc8d942e79f0e3dfc33f8f2e853f1aa433542019526119c55341e58b320fea0eec4071e964c2a06ec0dd034b0da41ef8363140a3ee407d831b02663eda094ca9506d248bc355821b095a4ddc7e69237053d037619687cf06d20f7c0f280dd00da284c5c48147141e27545f18ad5045604cc1258099152a37ea06ec7cf076e0da40f2830d06c618fc2a7832d07be03740a3812905120694507822b120e077457080f7172a2884609824b2745077646883b701a6136c2f1871b0512153c1ca8703262216b42e8874101820804329864d085209e430582e70636047428288411002213429587111682309456041a5933a03fc46e4129865a0da41ef87cf0a9e18fc0f28363076e0c3406e8147059a04a46118c3d1442304c32f86b313aa100c08e86d711361422094c32d06d20f7c3e7854f0c7e07941b183b7061a03740a382bd02521b340688a1082530d8c0f28369034a136c09489fb13fe289c50c871105da4e12094c4db06c607941ca836913aa047409481330a0a211c420887f1002189c4e28b9916da22a4176837b095a2ba20d2cc2d0d6610c44c18f5281bb0edc4a38289034a26ac5ca8c39112e199433d822b01ba2b820d2c289076e0e542b886b10e9228340ee84db034a27ec4ff8a250e220bb42ef86650f7906960d28aed0a0a26f45cb88471082225c44588010c462b9a0eecc29133a2e445ae85df112e0bb40ee824b15b515c638d9311104616b451184db15da28945cb8b690ae23112511ca1d18522e445ae8c270bbe1c449e89312928f50343388ea11446308c5ca8c39144205f48ea8947186d288e51186b308623d5c94c8f50944730b48ed8c4a8c7f153c19687cf072a0da41ef8a2b188630cc4ea84db023a14144208801144512b61b4922f0d56086c08c82d90182107c1f584ad26ee3f3431f4a239866136c60581e506c62e745b982ed06f61c44511824b18a22bbc507c2d9141d0cb61b483df238215b41968fb91409288e2ef93b68ca71c0c3299021203e1be41894a1185be283e0f28369245e0304355821b02324ddc2568e66941b022c07b872a94173d4c786861f1ead28161b484a90f9d27565e8831b069242145de49cb86d24c022f4c407273637f228ec40308621172288c5111c5210542d386a91ada3aec02b851d0bd244b2469c9050e3e166446985bd104615dc265848507f62506018819491a70ef42ff48ab8e3e208a3aec1310eb9106e46988aa8833157c20d412b9c5214448e9812b026a22a208cc1191282086c91783130266106218cc5a50ff1046610d86ad0632046437b93728233086c4a0831902321bdc6f9430da38e0c324e3c5630b461fe24d6c5571625268e6fa887a932b2d1c2a3497ba4ca51524afc95f0aae155458e495f961e154c586486d8e361f2e19f86fa882f38a42f4841728751e3e20a87ca88331044436421f8f1e087c20c475d8b4a06e4053925506ba15a4987875c92a31aa49b2942088371694098856903661d74932841b25a6378217dc40905f5251e26c93ae925b0a7c75882a0910703a44414907875a241a1d1c0e9074510663c78418867f1bcc19f47e183a61f8238cc3ed0e311e3e2f389d4894702143c744898706128a19ec33d0911239615390cc830b061434d489d80c64152101c0f104050f4e06f83d2910701148c7485f83924d8a103c48b040d08de0e182368fcf03cca6d475b8d4e1d6a3efc0f121850ad615a87de802f022400b47dd8d46272a3ced3031139189e38686268b9b1bc42e6433f8df20cfc9d74799a1921e4e02e84248e571b2446e47298df643242878f408e13136c9cc4707880e10145c54669875a24b2330c0cd12bd0b9614882e4895305dc25492b68c9f1d6453744f5875a08f2267c11f257512c67f283da895305e4084817688ff0ba459f427d8e0e09f21fcc4dd25d50d2635c81d3061b490c18a407180e2198213ec7090e162d7a128c5990dde133a038c251061a19542f180711bda23fc56484ef0d5638dc1a4425184a21c9c3c9807111e61954038825100da09f42f1870107f21d546038be114221c6c1448937050211fc5f88995170e2fe4232c2ed08c90fe612889af07f10c360368251861a01c447f865504a2178c3558ded159238dc1dd447f8b4211fa19fc5bd067d0c361868669128d0c3603888f300e21c041408071029a0c3403885a10cd226bc12885e314ba2acc548899514ce278c176871b051224dc54f8465154a11fe2de83fb12a20cfe35c874e861b19a433380710caa09f455542818e360eb47fc8647250a1d340ea885e84fb178c4d142518cd2199c55540718caa11fc2f18071287e4c5c1288a7f08fe178c0388655287e4c5c12887270f2611fc2f180710caa50fc98b82510d561bfc4d7872905b612a2128c66912f62a6c32a943d04161aac30783fd135e2974174833f13c6)))) (q (q (ReplayFast.packedGroup 6 0x200c4574a239446153c27885a50ff210643aa8988944713c437f8a230d560b6a511c75509e209bc4bb89a50e161cb445787ef1136293455991ef1007200c2d281b302f628fca2886f514cd28563fc898894271d542a78ad90aa61fe456f42198d460862508c6ab0431257e2a787f912bd1bd62d283ad267e4fb437a91e3050e03dc32c82df0de63aca1abd37906ae402a507c755163128363aa8b2089e313c444d89d493ff047c9718e4b0e5913c6278889b134a1d544ff8b5b15f227e44d6c11f0db2281439688af0fde210c4d64a0596b6155c5a949ff89e21d5454d870b09e21d5444d89a513fe2c642e58b130e5a100c4578843045a4e045958a33164d27fe137875513c61c2c4d293a50fee22d43968557180e25dc278875513c6269438593a50fee22d439687ed2002155c2a78be113121fa45fc895309ba3e540be8b8693ab1d544e54301823e4f0c9d2426f8e4e34b433c817509e23f9c9bb83510d4617944bb889b0dfe09bc3f285b306024c8a4e8ca9b274a278a4e5cebf149913c64d2875512ee0d1c26184d701fa4f8408e889b15122974526893709e2155454f49c58dfe1a8c3a049ada5ea0c1c7248b5a89e30ba41ac84f1060d172e4d68b2089e3405468243018e3a172c27892850601061612f81849233246429949bf85520f3c2b2475b8eb601640a049bd8d461bfc92449ab84f6386a30dc61b0322033c13849a58caa34b403844658baa11924cec08b1222235a4cac7e50b0e4c124c8caf305c914661e2851893171754370898387861d3a4bfc759146115267c88e4d0a9125464ca8544928f13149ed466393ca2a4c04c8a4088bf195422f866284df1794351871b0d8209ba17acbb317aa119c5e442e58d8e1b140724117a49a04bc1b4922505ea0f7c1ec811700ae0b924a1c5c70dde1d1c1ed828724b200846944915876a2dba489c977156d1ffe3aa87fe91bb1b0484948c388c2457a436c4eb04a221b244dc07512ed21fe117851e90fb01d442048718eaa2a6a420c977106120de3ac8b4c8f1f1a9c924470f8e1e2d8c3868b6c8e1f1c3c3888c3c8a231e3c288483395c2026460948318ffe2ada3c6c9e30f1a276a415c67924651ffe3ac8a7a8ffb0edc0ca47fb8d823d0c3f2938f04b645e2278c4f11d951f4e8008f888a0f473c28347cf96e21b322f4c5e910651f364df83eb22bd1ef66e7941100011cce7d0822b0e9908262cf86f11b021bbc16d85bd124a20c43478208822b137408a469d8d361a742f88482862f06640e983168e571d6456646d780361b5a232c46500d91c5e201840714291b5e01684231b311ae660c8c3b010230aa329c5bd0d221c5c41b90c48c9b1a947cb42b59a563b2476f8ebd1dba3b54489844d056904562048e7d022919060ab80e4848f038c123463f8e0610aa311c42b0baa126c2c7461f8aa2287228ac61f0b2a145230fcf591ae611447ad461d92fe38422cac457089235d20a5c18f0b3e13dc2408594816b17c40a580b48c372a5c14d45e98bd230a42018407182d17a62028407181d174648a824b128514566bc844d1ec111e6301925308123062196c9a5240a1a0205ac479231501d61b480b5065a0da403a8563273d0cb61b483df00ea0cb43d082d909ae1314849432d865a0da444280748a131d544f144ad8eaa28fa254c4c309ad119657f8515132212b21e6ccdd19ae11346e78001079a068c71143cd9c621134719421b8062108a03ac07506d24b7c10d4075825e01d210dc075025e086a03ac13700e90d8e44984b086a34f2415d924086930b7c1da83d8865b242c46843158b4e12ba099cd470892351206bc0d70c3a187c7a940d79e06186c786407582660da406b80750f9a1c0c18a85d086371a6c34e809110550c56353842a85e71b04920424380ba108a10dc369062a0f620f4c60d03d104a60948d4a82670da405a40d786c612a203ac07506d204cc12180d70de6086a06bc13306d2272c06b421b8e6607760ee8ab483d34f342114133826601d40ee413386d20f341058075043604cc6048c411862313c32085e8826704cc9c641dd8eaa2aca099c369065a18fc1ef41299e26113478c40b5816a1caa03ac07506d21cac03a80b586d24b0a03ac12906d202d418d813306260bcc17a86f70df23f348cc80750e4e1f3c35c83490c2627443e981e910e21cfc2ca81dc869301d405a812906d20c6c099831300e20f241a88349083a2a5412b87cf1db238646c286b922c63aa21a8c36907bd0d263e787a106c107a61b4831b02660c4c1798fcd2332194a094c369016a0c4c18d813300ea39841ef86f703d204a42e841dd83ba5012102c75516ad07763aa898b153e2a944f18a6708ca2a420d2c42b01bb1b8435740b5834a0da41ef87cf057a0d2203ac0dd06aa0d4418d83130dee193409981dd0fa6184c4e886a9016a1b5c1aa83130de61c0c7e686f9040a0d541ef835506260bcc8cc909f00e9077606e835506a20c6c09986d701ba0d441968355233201b418d811d0f3e28142a781dd15390f3631183de86c30af44b8435181ba0d541ef87cf057a06941a4c34912e107760ee8aac86931c0c1e6407587920c0c1b087ff0ee61ff43dc835506263f343e78349067a142403a8533007a371c6f38de906a2370a254c4a907b11cae18d804f0daf3edc07d83de8c9b03741aa864d065a) (ReplayFast.packedGroup 6 0x4b5437386e9014a1a7c12d8338860b0b8450042fd852617d41e88305126e01b417e875515d50bf617e8755115e30fc2aa8d0487a30a4c1a683058e0202042d39118852702041028293060a168c50943058eaa2b644ff89e8852702042d182fd0eaa22bc36c872d0a9e2852102c0810276168c4af413b8bea1d546828b21115e180403640818bea1c9c43e813b12ee0a4c040830507a20e7c105820505d21d546e58c1a860b0a4c040830507a20e7c1058755142e1b0438d88bb10460e541d68c15212a2e32182c29301020c141e8c35904090c161cf820b040a0ba4142875518310a4e50780818eae117c4bb89d50102172c1cf820b0eaa11e438085a104461e3c49b874105264cfc2cd847f050a372c1828c53187e311c5cd85830fda1c6c26f817d072a0f4223fc2eb08fd11e61cf820b0eaa088c36c866108f2199c17490b91b961fcc3fb8877116a180c3968409185e1b0441385808ccf26b45ad447998562dac4d184788cc31d54142925305d221e443d8b5b10921fdc20486e28b970e7c10587550446172c3c7834d0cc21e222e5c7550db2172a330c937004d0206040813b8cce01b2040c66101020d644ec40818cc202041cf820b02761ae41748dcb0eaa28a209dc75513f102061cf820b01020d541ac89f3119227d420488850c0627dc362887881030e7c1058081027627ca040c081027742e43f9887705e2180a040c9f5081204ec30189f110f2254c424808113ed1b1642480808d730e7c3c782228cc31d544f6461b8c3624b2279c70109d609443e544ed8ade1532256c8270ff50e7e3ab8763073e036c1aa9370880b295c52543d7875a22ea1cfc72710fa275406d4335841e02646f742f18bea101208bd397022d036617880d884df13b419a426b8f5221f20dbc5a5036d091606488b284134afc46f40d9811a03620bfc39f0fc105260de814882cb25043ec40db99be09bc22f80db041209140b2826b05b205fc36086c90d8d05fe12283ad04d605941eb83b71d3205fa135c24502ca1d241da83b7041209bc22f80db0e4e21f4699826b0d92224c704873f0d7109ae137845f01b60824393887d1a6609140b287490e8a0eb41358661098a2292135c3b5095a47420b2c245075a0edc104826f08be036c279866102ca09ac98886c505121b1e1d683b711260234045942d16611b1635390ef286e225a135c26f08be036c1048245075a13cc0b283d7076e1c9c3398cbb19560a5416d416584de117c06d82090e4e21f46998245075a13cc3308893051209141d6826f08be036c0a682450e4e09bc339845f01b60824279887d1a660eb43308893033e0f7c2e3924f02ca05b420e82571dee3a0c6c2826b1db1198670480a10e7e50b42fec1b902162f12279c26f08be036c1048245076a0eb4256859f104616f4378858f0c8211a4242946705b200cc27944ad8b3e1a9c704874125aa1b9c19c424584de117c06d84ad0489134636692c5099613443788924895b0f6c95f93e301a50916137845f01b6082495f84ac841309bc22f80db041209142fe83db04c34b2c4ba80d2848b0824137845f01b61c9c2cf82450d5e4cf437586e70dd209841da87490b1e3b3c26584850d9a00cca0a88ac84c31abc99e82610cc2034c1ed424584de117c06d859f0cc2082436286c7048a0eb46a787490d7317640bf816b0ad5091633083db2596034a104c26f08be036c10482450d5e17f434dc74d0dce0b6a122c26f08be036c10482450bfb0eb41db8cab01f248d42da801d178909161ed874d0ea225d437386f51956250c16d420984de117c06d82090d5e4cf43738822841309bc22f80db0b3e198495f85bd10461f943a8818d0de21bcc3738245076a11a4104812d0ad517e67c0874a88bf1c9c4d78071281a117c38d86c10bd64f243a689950d361ceca2440db99be036c1379407145617e43aa8a5d14ce278c54885fd0f1e24dc2cd8ab3153e2a942ef84df02fa4ecc40545fd93c62a6c4e884090fe60c0443b86df0bf917e651583ad2606254c323811b095a1ac43aa8aa514ba2a4454f8ab30bbe37aa2c1ca291736425462345818f1e424c2c0839514a60bac84c82850fda1fd4400884922a6160c35c45cb8e4e21f459085cb0bf116069c78e990959155e036855713fd12b63a883b38b8e0b562e488b28237097c6e6868681b70b5438f83b3144617fc06d8317095a28aa06dc3b30bfe355c08d86c101b50b565118a330b021c6c51582d50e0221b418b84ad895a083c3aa8a6713c62a445238aa485ab12b410787551536299c16a8a9094a72e4c2a98b8e948f02640be8d131b8d1606511858114571c9c43e8a2a9467288c393887d075a289c45d8a2b0b031d5451f8a5d155e083c2c04a2b8eaa293206dc3b305ee036c08d4a27875a191c7fc933f12ea065c017801d00624a7c3ce4a258aa6136c9ba4a2384de501a320d2bf0b4a11a4320478f8e021e3a484c25f108a0e3c90a84cb1211281658b8409163d1016202806c934b406c0b3851e92cf429460849558ac6176249ac6ff0d564922480d1d10e95186e02a861a84df09bc4bb46e3823e1b8a401c967195516d62d2895489e324d436d426f99be09ba20cc3b312022414459426f91362754278841909e21bfc2d2934d144613c413789771136269437a8755169225dc57c86d9167e28142da8d05023a)) (q (ReplayFast.packedGroup 6 0xe8c04e809b03c208944e08f051df6122c13983cf1c7612ec2c39293241e3bfc02d8f0307061a5c3478c8507e23f3c307409f8ede1dec3b680611e0203fc77e82ab01fa350403180f91be200e40418eb701ce077c3f3886f1dfe06fc7368111013e1234782858b252206740cf83a303fb0e1c77d409f813e027413b819f25363bea0efc0cd019e032425d84b71e063c143708bce82431dd43f5876f0ef61dc477e82ab1a82018c7708121112a440c13d8e3b091a067c0d182d11e0a3a6c0ef810b1382060425e8f0880c303fc77e82ab01fa350403180f91be200e40418eb701ce329c2d88f03097620347838451075e1db43b7877510361f9c437877b0fd63bfc0e181bd037e3c2474d8e6d00c23b84881827b03be0b42030c0fd02f2044406480610a42150429c843307c20ea2030c11101fa03340648d19067a0d1445c90c903fa3f240308589092520362d88f03097603fc77e82ab01fa03e46f880e7101a020c6a080391139203675b81c31017175478445b181fe3bf415580fd1a8203e46f8803901063adc07385b122ae3c2434fc4bd038622722d8cc5b01a20fa47ea80ff1dfa0aac07e8d4101f237c401c80831d6e16c48dc8e6d0d3e12dc78285b91f551a7e0df80e7113916c607e8d411d6e148407f8efd0556018c07c8df10106039c0668f09097a070c81f91f9033e068c2b785491d3511ee389906322f21d32108cc890e8102d667680b50d4a11ec10885b11fe23e9434c869f12ca13fa202c36901b61012401c55126a11fee42989168ff3379459e47cf93221b323e5c1c110dd096612c86cc8f7b21146e68d8e8f53251c45947898492230c2be477981de40fa3b1ca5d149a2a9454d89e309be0c023b0c63305924ab23adc9fb023e2d723a1c5bd0b461bac373859110461d3c0e982cb0dc10d66550835914911cc62c5936c842b0f9424682150ef20272397c4c312391c9e744872f1d09117e22f8b328647021c8be431f9cf20c7c19147159152383221cd17108723d243128f008e1715cc42f45538aa62aea383c2232816329219ac22313ca2ab45208a4f066a2a4a37bc3552601061673f909a80fb1aac2f2890304be05d40c2807d0eb516a62d48a748deb238c3ac88f68ddb0a2448285fb01c91b8e10e821700690eae1b483aa8d9f189425d93348d9301a404484b320f907b60f688e528c10aee38a866f0e6109b615d826c8d8f017c02c892c85270eb4149811a8d8b224c3a68e9701c91afe2de81fa8d73270c37b807e8d37239c21f45b18276203214bd423052e3eca0a2c5b127ae45240a2466d8c624a62189c4530cd903666bb80d9062519ae29f926489331e5c40d85290972506c6774139893204e2333c0df29850b3e51b8a71059e2a7a330cd591e5a1134794465d8d821afa136d00904da418a32cc4491ac1180e76a8edd089a34aa300cc110fb1086e00e821a8b3b13142ce45d1a4c24a643a545cb898a418a2dacf0309723c222d7c5d1139d16a651c82cf155516763e790628b371ef4678844919b911f623e8bcc89df1bf471243bb8b4215a41dd84ef0826145a2cbc5a50262105459a45838bc243a211dc23b0e850da666f91c106d220c22c0c2dd0f3e19ec7784557823e2a722a9cadb023e27aa284ca9f07662aca271c6c106f90526083814889c328fc1078a4c88ff05f47ec44799d5a3a9c2268d1688d3196c1d9445f967a195c59b43d18aa24e4a1d9c4db0aa247521bfcfc718b612ba1bcc2f7077a484a18ad12d06290da666f8976860b241438f898a82971bb4712412f8b5204c47104117811e165a05ac14b016902a601380db022e17d401380db025e0da44b480a924aa46ea06dc94513aa036a17ec6f108d1049e0c5812703650bb61d68981250a236c3a642d7848a0ea2149c9090d7502a609680a88423028c9988243130d04ee2d5847b0312164a06dc02701b608440aa82090baa04ea108c027257e084400c81fb0b7a171c2e48cab0146241c07283db057e12ac34d4211a57e16ac35291190dce04ec2e385c909aa241c172869a83f74afc26a848f09a60d8a09dd2bf09aa134c45240db8bea036c01385a51376089c0fd81f90cb2053401385f5027608242a780db0b4a26ec11381fb03f21964149420984220b5c1044293841617d46828789115e21cc3f782932132180c383806c85270d3430192530d4e513c502424580663aba108d2bf249e0f6c3f4933f10d508362da8803203108160fc837e8277088c06d40279136275401340818d4a0b9432e402792ee2514393887d010204ec2d387011f7e081433e8a270eaa0814013847f275628fa013c2050cfa289c0408205027624dc3aa8a4315ea177c245892715722c9c013892315fa34143c4824b05da22bc108820d1142221c27084e309be1a0c3b0920c827704ec04083ad26060a4c0aa83b3250904ee09d850910e217d42ab413b810208142ef82fd02762834385875515fa091459342fd8eaa2be2122c2ed144904ee2d187f90a9e04ea102c08105fa1ab433582fd040a020435685a302aa1d0437683ad250a4a2c7f18c350b8e09144d0420585fa081418280810b461d546178a2917361b3c4ff85af187d0c161e88081127e0c143aa86d908fe0de44c48d0513fe22bc5ad87ef13a10de650d89fd143e154c1bc8a2487a30eb408d40a58d5a167423d8815130e) (q (ReplayFast.packedGroup 6 0x42e06c8f050966018402a81911be2030c780848d008a0f8c04e8f070892149c8b88637103a20842b788191fa2215420683a50ab63a6c013810b035a053c0cd40d980c201540c88df10852027478380e91cda149c06c85b51d6e0434a268e9a821b150c19b40e9813a3c1c0618f01089201540ad8d41089e1db440d843d1e124a4420d40d980c201540c88df1013a3c1c0618f010892149c8b88821104a21543bb855b089e0e7c8908d4081870274783805500c2030c781806907fe37c404180d91e0a12cc086821f1a82113c074860f0eda1dcc29085230a4e1eec7848e6d0986076475b861d066e3a6c046924301ca0ee415187cb1dfd04360618f03013a3c1c22880d681b3030c781809d1e0e406c6a08451203635041f5849700aa0ffc6f880c31e06113c3b987bb10aa036427e8f4081b30274783805527d6156473685230212036478440c38186027402a8c5b257a04642878815287607a206cc181068a3a6a061c0c31be201541ff40c387d20424736810b1d360714080809d1e0e1f9c0a190610f720d1204ec055194e027406180d91e02017428983e9023243f47a0810d0b461aa41bf91a30bc635aa06cc0d902d235040618df1007203a42ea8eb71e12070c0ef8f05096a0f9424681a31d360a2c2b88291042a20ba148c3c91e0a0154235856f035a074c77f83cf17a63bf2145c7b9042b1dc429941a3834608520efc1df01390366030809d194e130405e842a8187018402a8ca7247e10b40c8409fa8963c2204ecf0300aa05a46a085d51d6e3c2404e8f010a26057c2b1856d1cda14a454080d908a6107429e8f0b0c1218fa04eceb70baa3c240b48d4101de3c0c226803f00ee027c3b6405581863c0404e8df11d6e06bc74d81bd033e018465380551a8200fc07781e30f721dc403b845724623c1c26084d7095610aa02ac09d1be206bc74d819f00c205a478380550982056c73684d7020e329c24e84ab1e0a3ecc78485730a4a12d442f405582d23c1c0618f01013a37c40d78e9b0b4a329c781844900aa12742558f051f66056c78485930a8e148c432405581863c041f181691e0e01a404e8df11d6e06bc74d81bd010a01540cf8061194e02c414588f105224a747d98ee11df63c2402581ef087a20742c3875e8517018477e80f303c61ee483d843d09523c22061c09d1be23adc0d78e9b037a01540cf8061094e4a5c06180d7a0363502061cf03194e03bc0f187b90f761dc40618ee1280607cc2288efd1e0e23c421540c39366129c65392d705160a5c77e8efb0b6a11ba04ec4391d363adc2198d4101d2030c780819f00c2329c04e8f070a2617542158f09094a070c94b841d03c63c0c2fa86090d461ee426b8f0b00e2220426280d70625027604680e9033e018404e92971e061144227876f0ee61dec3dd81e3136207047848eff09860e744088efb07463bf204ec03901d2329c24584a5013a3ecc3bf8f090f7626c221cceb70866350401c80e901863c042d2819f00c20cdc3dc87b720c21dec04e848b087212a42ec44398a2617547a08f0902be0fa47368f03020e33ba219c0c3043e3c02061c0c301d63ada061c0c31e0e10cc7368169008a0ff40cf80611a823adc16987b90f6e1dc43bd844f013a48c421bc48b252d10ce21d80c3886639b4061869708373a6c22b844f0ee61eec1a2c3371d6d09962a68544818710cc736810907fa067c0308ca703a23adc1a28f030892106c245848d1e0a22f40ad8d41046a113c784876d0ee63ecc2c5881b0f76406441c81e304ca1a2c06191df087214848b5441b808a16bc34b43459d6e02342198e6d021201140cf8061194e2054245809d0efe1eec0f181c303823c2477f853f099a19ac19e8345077204b49d091a911aa106a219c4330a42149c7818045033e16c404e84370efd16c62468fc71e0910ce2a78693008a067c2d888210efe10cc04e8f0309162056260880d80c2135a2d8c19f086f1eec1698eb688670f8c2248045086e10cc96c8619018612ec7828f0d1d6e32a4139800f1dfa09dc6848efa8b5f113c074918c8877057c783417780e605da20fc1911be10c3e1878cf883d319ec3cf8f0a81b335042538df1092e3c142d884531e1612cc1f380d9222610ea06ccd4101d200e4245805d103a1dec44c809d04e6067c0d181e901b23a6a10fc05d00c23eda08cc5af00ba43f41f4841f28f201d410f889b0232468c337872505ba3bf22d7c05d07d2107c87e802b011e00a447f8af31f963beca3c8f0b0cde01d408c890b12ee16ba3f3c5210a4a10fc2668f088d3f01848c1469782b63502347c27b1231183e22885b1a8d2113a16bd22b05ad162623a8e9a8b0f041c0ad8e6c8a83068c2b781ad1d3514e60d3903d2065124e0b18e6c80c303e407e8df11a820184299412188ae116c2288f011e1608c4781406180c23c3475b812101fe3bf407e8d410ee61eec75b83d50ae10b460c08e9a83bf158c7e341218386070478487491dfd027e24c815f1cd901860308f07101603fc77e82ab01fa350407c8df10072020c75b80e70d3d01860308f0101fe3bf415580fd1a82018c07c8df10072020c75b80e708ae0ebc3b6809f1e1212f40e1886e813f039c07f80fd01f237c475b80611e02350401c8457075e04843b987bb0ede1dec3b880631dfa03440678ca7013e3a6c0d181bd1106) (ReplayFast.packedGroup 6 0x77c246878281230104782808910163c1c0068eff03820adc0088d41004e38ec8878df101d61234a2f87868023018c22b80ef204603a2006c80b004e05e40138e3b10163c1c0088f010a023c240208f0500c200347868993107a37c4046848d0f06041474d400d804e38ec0088f0100923c240ed80610986214c77d80411e0a0ac40068811011a022c74d81b1177a37c445f848d1fb500360208f051df619fc78080611dfa4484770926b0fae20d4875800c8023035c78481db00c2130c4298efb10163c1c0208f050112009c71d80ef002211440908f031e1a316c8dc82b10a422b74736401181de009c71d803b1e12076c03084c310a63bec1d7876f0ef600446f881a701360e8c13983611df900463b790310eda42443b880ef004e38ec01d806303b6018426188531df60e540208f05011626cc1ff883d0e5e2044139819f1e1a396c1518efd0c760c8c12a926b002206f4844407ba37205ca026d10f1a810106020804d00f6027a026c04d1be23adc0138e3b034e060478080490082053c245813f1a8248c42d7407b9d6e070c0268df1004e38ec07580411f8e148429a85391cd9013624e814e8083009c0208df1035a0134065807b1e0212840cd407b81ea067c06583f1098e024474d807b1e1207240138e3b020a01046f88f0722861e443d181830ade3cf207ac0411be206b4026806101e9032e0208df1035a013403080cb01eb127405740cb80f63c247838f03035a009c71d80911d3604140cf80c3028501ee0208df1093a009c71d80cb1e0213240488e9b008237c4783807b004201342418d410ade115c23a8eb680f7032c78080411be20184057819f1d6e009c71d8f0701223a6c08291430f2a01ec0ec810a819701046f88061194e2a3424f892f270502ee172876a812301046f8849d0122067c64681ac812304342c68061008237c40658f09093a3c1c0488ae5191a0ffc75b8d41046a3c02048c10d0b0a009c9168061008237c424e84bf1e0e38ec45e8091015e344c1ff8f7500423c041cf84850a02073c50e4091821a01840208df101963c2424e84bf1e0e02440c68eb7038602ec24281ad0cfa0a8c02680f5006a09cc12d81eb03963bec12986d3023102ee0138e3b07c20fac1f88f011e06140422485230175043603080411be2032c784849d097e3c1c0138e3b264a15342418f011e060f8428084490481032e24e80910b16075439880cb006200842f8901901620b9490040419e0e009c71d809300823adc07581a7021e3c240868e9b0b163eac7808501042a048c7364215a3c64a42086ceb7021e3c240138e3b034e3c1c08281bd0216076403d87952286043478087b71f561e943e1407b8f7201ea087c1ad004e38ec0208f0700c203ac0e181a722ce078c245810f0f723c0483d843d1e06131c26b41e981de03ac6a081dfa21e37c20e2c0271c7607442c48eb6835b009c0bc41a3a8d201da0cdc3eb0fa21532081c0271c76148429a81031cd906460138172830301841d04125891a04920adc1bf004e38ec0758538827f009c71d849d027e37c43be877f0ef6020c07590610f760cdc74d815b02c63f1c73685212065056e2ea815a82ef40cc736415b9e0601a40138e3b00c23c242da81c3013a1e1c5dd82a31cda074445e414f897e2032086c0271c7606840828f07021a450c6a08143821e3c0209fc0271c76122c24e89611be101ee03088bd097e009c71d87a7223a01ec77e8863057a0cba03dc0271c7604140de87a7030615bc03088bd02323c3406c8eff058601ec78183f11fbe49f42f591a280f706f40428069097601ea08cc2bf05963bf406c8efe821f0fac0298c90821b009c71d810b01de26c41128f091e0246e47d58f030ade114423a410b804e16fa06cc0f321f1030e21e938922850276291852909263c1a02ac0271c7607640ea8e6d1d6e3a6c0d082d2804f036478180c3013a329c260802700aa168427485170de21be413c4055821a39b408480c31e020274783815b1a82115c085402781b23c0c260810d1cda030c780809d1e0e01543b98855021e10fc290815b1a82115c2ad81191e1626bc0388027085e2a0a08cc0c3013a01540868e6d01b23c0c21f84e90a7614fc0848ca71f9e0c3c1cf85a30bb1043e3b7881901b23c0c260806107c2043c78584d701863c040868e6d013a056c6a0803f1e0e115c653848b081a17d47dd410f813a030c010810d1cda00b408486550e72043c38a81e8821f036440a8f02821b04fc086869f1a81043604e817682170154030844f1be248fc086819081d300fc1d740d981863c0404e8f0700aa112406c84fd0b42145c08780e91cda149c9f5885110361e5c24c92d9074a3c241688f0481d30364061809d239213f47808f07089201540308e4d1d6e3a6c0ad8d41007e03bc03b876f0ee620643dd840b066e122c20f40d980aa018406c80e91be248fc0858e6d021204363d0947a8217027478380c31e0211242938a81013a04fc06c806100aa03a46f8923f0d5a10a46538fb30a8d03a604e8f0701863c04224842900aa03a473685271502151c2dc85c5035a3adc0868e9a81d3036406180930b4602747838f01089203a425786a900d9036604e8f0701863c04224805500c206446f880d91e0a12340858e6d02b63504441844f0c1e1db429188171e1211b475b81d90a81))))) (q (q (q (ReplayFast.packedGroup 6 0x184204ec09d203a468a04fc75b15f502768d18fb107ea1852048c5e70c2901560da821301f20152046c74b041a01fe378864080f7168c1a140498dfe1b0448a87e50e360122032c5e500fe085c10e8391090200d2030c3691395013675d80ad1d820c52024c6a305e60df4a1b883f27e614dc2e64045a8660992020c5c108bd00ee71e8a4c804725dc392822328161602006c87d001a16ac6cc80230ade122c25784770076173c2c580e50362010438f804480830b744bb8725008101162fd83c30e9a0b24022815d025a0be41a9404592760d2a020c3ab06e245ac020403b8b5621f401183ab001a0b746cc856f091600ec2c886f10e9e1d2c165911f01ca0f144bb83710e4a01067988e031d8639c40a48e9e807706342d584af08ee00346cc8023033e122c0c7818901ca0a8c01d887d07560b7438d871f088e25dc1b881590e4a3cc47018e711d863cd47998735010603ac02281bf09724162006c5ab1b32008c67680ab125213bc434898708ee21f41d5818f0312162c59880e51376089c0fc81f725920afc15e875324121c6c38f84470ce650344bb83711e160034558403b930608e2013c5bd10460b2c3a7402380824d3c2d58d99004e00ec7d28b03267a46b48a38ced0916012499f83db016a08ac48380a301fa1e7c33d8c7318fa008c48c40498b56366470e80ff05be224c8ce40418d4a1afa01dc36b0f821ab44948e091f4e0ae40ab88bc804f33b42d5822301561ab449480a51f4e052c70e847302ae0bb444b82050539005e1aa92a1075500461a483de801b4d045054009870e2eda001ceb7001a3c0400481c300823c140138e3b000604946f840038022000c00680090386010478280271c76005c78181e90d9200ec830804c802f004400180411e0a002425a81c301120184653807b0a6a040c7368fd100ca005c063403b8006009c71d800d1e02012400481c300823c140f486c920f61dc403b92d90076350203dcfa90042130402a84010982015416d80ae80ab12ac05e9234809b48c40b1809d02ed005e077804c80233c1c0068f0100823c140138e3b0012005c74d8089096a070c00180111a82064402a856f1c9a443c8f140559e0e01ec42880271c7601047828009001a3c0400b8e9b096a14041f280610322023411b855910ce11244168054811b07442d68041194e148429192651e0613047d4844507e649bc768899f018901ee0208f05001a3c0400484b507ca018440d8817087a015623584371e05005e08281a10ae6450c4be84348007018400b85210006350401d8e351e0500ee04e8008800701cc00b8521001a3c040208061194e00ec22c92311e161304222863109ae18d4786800304f20adc1588eff09123bea01dc00d00e6005c29082a3004e3c04004806100aa3c0c2608fa9005a039401d816e80ab009c71d8049017201dc3b682a300823c1425a806123c2126430c8e6d0076015426287cf00d9015678686b5151100ee0208f0503a24d1c0e240178172009c71d800d1e0201240208f0500aa39b400b8d41035a00ec7819231034500ee1518061098214d47d48445150200b422c91931e163bfc31882b71e19005e02a8e6d00f63bf4151800d1e0200242d68041004e38ec00b81051d3602340e8803b114e06748e68f0312e62a0422480ca802f0154736807b1dfa3ee477080bf0172003478080090386010478280271c7601840488efb055e0ac40f78eff1e1a005c88f87bb011a022c6e481e281230154736807b1dfa0a8c0068f010012009c71d808f01223c3415b8eff03ae229c781809f0186032e0b18f06813f009c71d819f034e1da46f8409180823c1400484b5004e38ec06981d11d360684385407b80c20aa415282ab1dfe3bec786808f223d01560138e3b206601546a0815b03bd01567e88773004e18f471d400d804e003480d816e8077023403082a301ca131478682b7056207f477f400da036350401d8e9b00c600340208f05001212d40e180890ef204440e8808d004e018415180e5098a3c3415582b705623bf477f8efb070e4a6c1438470807735040138e3b00823c1400485730d7900360138e3b033e069c1ff8df080133c2440580411e0a00242598f03096e3c340068f07004e38ec03d8f010a0206440ec853f22b23ea433687370062146c7858bed135e0562006cf07004e01ec78084551e1619b429f817280130024786880b1e0e00340908d410076406c780403b80123c344058f07001a04846a08f09089211547818f0b221e19b46f885210a7e056c736400d80123c340068eff03823c240208f050112009c71d8061013e350401d80ef075e02443b982af0f76015427f409f80123c340068eff10163c24013806101ae036404f82af019613fa06cc80b1e1201a478180651cda14fc78380271c7646e47d48f010a3614044b140d79e12202c01380eb01e637c477e808b01a6032e0ec8172813f0024786800d1dfe07040208f05011201843c3886f0ef61ed404f878b1be1027e0e080271c76069c4b680d903c209cc77e83c9001d0246031809e801302446f880271c76069c07580091e02003477f82b70382202c78480411e0a02240b991b91e0601a481f409fa0460eba048c0091e023c240308ca7098626cc05e8fb28013003477f82b70382202c78380411e0a02240138e3b0a0200446a080910012) (ReplayFast.packedGroup 6 0x196233817d0352485c84d81c10fe61fb43fa888b200220043d98f950af648440d586df09ca139c126824f012e025434084bd208d013e3fa88490fda40040498579234205ec24692fd0361009e36e90ae802b223c1c4401380ca01f2006c00d004e18e436585bd047a4b9c00993af03a61b82009c6eb001a009c31c86cb0b7a08f497385990dc2074c09c8592801b004c006846310fa16f4013823d0c721b2c3f282890e3601fc973859903ca234c0e980e504723c8c00a91bf256e03ba00ac027051216f43f281e5047a1c6c00988d300fe074c11c92e70c721b2c07280ff12ee497c2798251067e0034231887d090a49cc746803300421bfc39d80f90bd20a746418cb318f208a4134855280270034013871b25ce4d0c3f4807f0b7a004c0278305093a0052027c027001a18e436585bd0fca08f414492e703ca074c2b54013804e16f431c86cb25ce08f42cc859303a60034144856a801b118c43e80270c721b2c2de823d0fd20a2438d807f25ce1664a0f808d001a0e048df85930b1e074c37c80e501fe004c3ed823902d6057c096806e8027178c37f813d28f21b6ca3d8cf9009e05ac0af86a90d560e7c9be90450e4a18cc1d58f351ce235747998e030026000a006c027011a178c37f85990b7a507c231887d0fca1fa438d8569001a0cfc36d849b0c0100362de80270fca4f74a33859912f2023437f846305121c6c05b86010d52135400640b78df20da405b408d811a16642de941f08c621f401386390d961f9411e87e905121c6c03f92e70ad2035c2c9858f03a6497c37580e50472034c07c818f19f20a640d240d7804e16f43f2808d0e3602dc37586f90272180205bc46310fa009c31c86cb0b7a1f9411e87e90e3601fc97393af03a608e437088f502150236231887d004e18e436585bd0fca08f43f4871b00fe4b9c2cc89051e2a1bb437080f904a2234c4bc816b02be04b4037858f1f8e1f640198271115a1f64019833b00462724300406f84760e6a013c463021e040c2de802701be4f8c366813b01c5009e973810f0b3225e405b810300fe16f408880270de21c7c3a2858f275e49940374027a5ce16644bc80b710fa040c03f85bd0e9e009c07280fd011a0f1c791815924e902369738103004e039407c810d0b7a023408780d30b323c542bb8d090d16434443e807f01ae25aa088c10302210236081808d02231bbc348810c811b043c2de92e7016e06342cc8979020601fc08885ff0e9e0564378858f00df19e443e837108c225e4358816f01fa0b9403784d7074225dc706806d281a0c7c0464111821e4b9c05b8103059615aa087c5bd0ea201fc41186f1275e074c08788c10b321bc437387e90c461ada087c5bd20c621f405b8751115601fc41186f1275e074c84992650b32163c1df88bd01df03f493a40d99066288205bc7e90ada21f406c80b701de043c32985990b7a507c3f485690a7a33e49f18175073e15dc338940d0bd21a2c45840d9821e02dc07786530326166403f8691067e1fa497383cb01a61aec08886eb0de213ac394826b0ada1c8c06c4111821e1a44077833f02221bf438986fa8223166405b810f0b7a163c34592c101de194c0c992e70796034c35d807f0d221fa4a0f85690db6008a05bc5bd00fe043c34890631156208c3a8887d0de24ebc92f9241016e008a087c7e90b32043c269810d0de21b9c311410f81de043c41184c50219043e3f485bd0b321bc4389858f10fa042e08587d8821b009c3668822821715a42ba40ef8fd201fc2de859901de1bc437387131266163c25f86231c3a042c08686d109ad04362cc85bd0de2163c25f8745064a1342085c87d00fe1664351892f004503be3f481690b3216f49738027104603bc2c781570dc2240491d84810d160b6c8a389b70dfe50343388f4100da041663980f5998e113466140ef9046009c2de874f00fe4b9c37580ef03a606bc0c7933d01a608e448086a30d1a434413591c1004503be3758823004e16f42cc859312021a2c16d40d982ea008a06bc6ff004502d643e8370811b2ac45a48b7316c6189c3f1832c80ff023406b85bd0c8e16643f4807f01b218e42fc8751076e241c0ca84d501f200bc05a925d248203ba06cc07f011a191c2de859901b2033426a80f50fca02d40f240f581b216f426a825100fe166432380cd0aee033c3f4808d0d9a1a2c07a856d0ad220aa07ac07f01b2135407c87e901ae03be03a856d281a19c4111839f0669036606c808d01ae241c1ed40e38ca61b3206cc0d704c101fe2de80d907b61d3c3a882bf01fe01fa06cc7e9011a035c97383b7120e0ed42b580ff0209023606b85bd0c8e166407180d101c212fc26984c5011a15da06bc5bd0c8e166406b810b01b2163c25f85990b7a191c06b810b01b2163c97380f501de24bc373802710460ce434a82d901f24342085c0d725ce08240c487a9076a040c2b58897020b05ac1ef41038b320bf474340f58b321d0c7df40ef8b3216f432380d701b2163c2428031032a0334247836281b31bc427c87fd0e9d035e2de8599275e164c2fc86eb09ee3e6c265892f0909032e198836916810316266928881874dec05440bf8b3a418a05ec7130472203c2ec40b98a8e4da43188d3e816b05948da40af815e349c0798d62815f03c40778ec6815b1d3c19e86fa81570ba41e840a59842)) (q (ReplayFast.packedGroup 6 0x5a637f84f082cb0b6444b81638b922292032ceab1d4a113468a4045808a01920afc0450d9d056e02291dc82af0114101414f808a22720a6c045208d01e602280788297011440f40c7808a031a0a4c04520ad050e02288b6827f0114813413da48219ea09dcf371ac504e62e387fa826b2004800817d0f124842087cd43021d04ce0e981d51b0504c63ac8aa4825b0ca4333812d01920354171412d81a6228a095caa50eb20ca45394083875a020c3de412384ee09ec772412181d6069c0e190cf0c79046e04b8a5e8197001c3598ab4813f42e404f80ca8153155c527408984d61bdc1aa83d90755021e1ac836914a902162d2895481070eb4149825f0d0e4854050838f03aa0b9203dcb1b13de026455d4045808a1d5c03d4013802607c203dc085008a020c03d89b906d202a203dc6ff010a00344da826b124e09fc4db82db133601ec46740858eaa0112041c0450eaa255a022c04502422382022c083008a1d6448640838106021c04287b10f9215fc003408581120214041811b11d6487413588d88237022408d80850106003409640898236231a03dc0850112020c42c404584d609fc022812b0dfa4922022c12b001a046c0428089010e048c3d787b10f5a1fc44459001100204cc905857b0afa04c42d686df09be1a14831898d127a1ac42b0807b008a1a244cb4133825609ac006811b024223344a78921131e047c6fb91c11261048e13581230236048404280831196246c90e89488247046c0918759119d048e099826b010a020c90e8122825b06ac08e812c82671d644cd413184d6247a096c5a10ad20fdc67583ff1f56176444784a28237046c095c12112ba1d644e941299386097c17f838f078202ea092c00d2675046e135811a82471d644934121865223f208dc27f129904661ec800d076e0832022c25f0d4e1c74170811b0d3a0f043a48549008a1ae2088d0b50541043e9e48d4d05350436386871114b1016620e842300b21efa014c02927ad042e094813308ae1144788410382063e147bb844d1b35040e0818f6b08a2361a081c44908ae3642077c443088a00cc12340e9882e165c026c5a704de144420a86a9026a472402640e38c62455483140df8daa001a06dc75914e901f679b8320805300bc014840f043501863aa800780c229e403e826b000d0016002882881af1bac2e6401395e6004a061c45701d1025e2028976811b09f4387407f86d24d82002c6c30009013e047899c8077059c96140078186018401d8a4d009e278c0068aa514ba001c54f893700f62a6c54884dd0119001e526856d001a2a940618a5d00c229e429080db02f6025c54d85a1064e0e4c06b856d0b4217642d680c314ba1c440068aa509be394c174804f13c601843f987ed0fee1f2480087651f121184003866f1556177c55984ad0b664c1451f86a504923f4c54840078ada23dc2d08327001a2a9426f85210e2601fc533804f13c62abc16085e115562acc8af8813000e01bc2e882670dc210c41dd8d13026a337204bc0c314ba018401d8a4d009e278c9d2811f0fea212404b900a81b7003455284df0186018401d8a4d0ada013c4f18a5d14f2036c54d8763274a1fb43fa90010f6615e42be921d0b5a12342ec85a31521036e26f85210ada168419385d9072616b42bc885d0fe2035e6fb811d10fd01fe2b6804f13c6003455280c314ba018453c817d072e14b440287f104d6293401d8f5d00fe2a6c54f85a109be142c2b340c380c229e43ab91c1156d025608f84dd02fa16ec90f921680ff013c4f19217023a047c9108a9a809f018453c807d26021694030807f016a1bf43a0804f0fde256c52e8a7906da29346fb92510ada04742e3805512f6478a027c07f00c202d44ad8a9f0e261bf442780951332494432a85ad0b8e013c0a6826d153601bc34d8803155e19bc3d580c2809f018403f8095009e1be41ae8a9b0b4a02d437e874124a2171c2d6871313321954427895b153e01bc02a8803070a2abc33788bb01871424555404f80c201fc05a92510b8e17242d6856d149a003455288f712b62a7c26f87130dfa29741aa928b0dc203940db806f152203e408e812d02624bd454d91a5009e100c2a88e14812b018403f836d016901fe1b38061122501f63ab8ab680e316949fc8b4480c30ca41358a4d156e018403e8a9b126e2adc037826b149a018403e8a9b0ad22a7c2aa8071073e04ac555867b0f3e02a41b28f5480e3082c0378a9f0aaa1b641358a4d00c201f454d83470b5a15a42d0870111ee01fc1938aa507ba0d7c26f8a5d01b608fc85c8aab134a1fb43fb934d27c2213445a901d214e404c3968fa9155e1eac038407d80fa2adc04a88c5153d025603e8ab709b602544f1811f238229749d287f5109202de28280978aa201ba04ac07d156e024e1b7856d0d2501f604984fd153e262403e89e3099e27fc42589af0fee4e9452e407d89fa262436c85a500fa01c439688af1086216c55985a500fe2a941ad83570b5a07ec54840938ac61c84552809311da278a049c11f12a646442988a6680fb024c55b807d138a2aaa049c67d01262a4489791468127470452e88c506de15b454f869309b6278c046c301080601ba03ec8f7015210640618a6705d602a418184e1050a5104557406f80de4c04037836f0fa901be1ba8a8a80931b0438d8d5f0091) (q (ReplayFast.packedGroup 6 0x389201fc65f00dd00be098802f007e04ac5e4403f8eae00bc946403d80123e62017c329154e1d541948061189100962b4840f0be600bc00f85a30d4a0c9c26a808105ca0634072401b82d20002004c00900361cec01e8025221e0a8201ed46d00110096004910f0012025c0b3816102da01bc030873d0dfa1c040dc803d007e009464a8c771946069c30f8150807f006c63f8c8104f6000201ec06f00121bfc37386fd0e021c0c3758ae715b6154c2038c871906154402990fd0a962b82015c0610151009637f86fd0e06027a004c0ef00121bfc37e80250cf631cc6528ccb007e01e2012c06f004a002400d873d0dfe1bf4380873b0056018c33d8cb7194a03c401e805f00e6330c12b820700d21b5c0f986190982006c65b876d0ede41343bd9463112a32b463e82c70c8a03e4a338ccf01ca332415581bb240501a6260801b196e11149318441247614d466680331992192459184b502ae32b202fc01b196e1bfc380841d094e122c3478c7c80571bfc37e867b18e5009602f802b0012317c633801b18c6009430c8c5d038201a463081ed02b6315ca338c6d0baa12d4638406980d231ca015c02b28de006c65b8cbd05521bfc37e870307b6326c01183cf04e61f7a015c009005501a6373816e80bf017c00486ff0dfa01bc03b80690cf6332a034c06f00361bfc380807918c6319c63582a900d21124634841d092e129c2458c6d18ae12cc02180ed04f61e6c0e08c5c80f301bc00d86ff0e02115c2288cbf196a1074253848b0d1e31ea03bcc5f19421144651405fa8de31cc665803f89821cf439d806f025247f4a2c852100ba054410840258dce1d3c00d805f196e31cc0048ca501e232f40128cc3007e1bfc37e870319360f6c03c80770eea1fac8888273004501de03b80c324c6047a03cc1c1003632dc15480f1198e01cc03b80790eea12ec25987eb199e33246868d09195d017e37e86ff0ce500fe01f8c690096317a012c6ff0dfa3ec43388009194a32f46638c73007a006c65b82a90e7a1bfc380873b1936070402f84b3199251741f5849718fa1e4c012821080bf31cc00d8cb701e2053a004c05f00de51bc082809728de01bc00d86ff0dce1cec38184c101de31cc65b8063025203c408f8223048a09cc220843f0c3214842978535199a323c0e680a50c8a32b405384b51992519c14e81110c862734004874e814f0a9c3818149027e0c741e482ee814b073400d8cb701e2018c39e86e90dce1cec667864b055612f405580c704223f445dd405f80be006c37f87010e761c0c111824523d610942538110812f1bfc37e8097014a19ec65d40a58036037c65840978e06006c37e83df0755006e04b801b0dce034c262866702ca25d204bc0a500de322c37f86fd0e06029c33b940d18e6333c07d91c51f6e330c00f80210bae110c6568cc70c4a11245588ccb012e05b465d40a7a8de029437f86e90dce1bf4325915d014e1e7c63940a781f63edc0108152814b029407f84c109ae02946458e9101fe006c0b180a6814b51bc05240ef8dfe1bf43cf40a5814a01bc37f870100e6107424580ef094e246463e40ef8dfe1c0420e848b014a01bc22984a7123231ea039c07301de03d2094c45b08ae330a08fccc108b2332a01fc03f007a327a082c10501df03bc1108c6a81df112c2298c68814b1bfc37e879f04e651bc03080a4817701842f4402ba8de329200dc01b011e00ac04589c9259502ae02d9482814f1b9c17182bd2339029637f86fd0e061c1a04fc061281501b604580a1014e04a40c581870175004e03081a304d61c4c0098b1b0e3a2ca438d8ab10336293458a931f0a39004e0308713001a02ac0aa806d0d461c7438d819b0e3e1bbc379826b0cf210bc69680a524660ff43e6820b215a1a6450880130e8a022404f87f51092141c08f89e48157051c036c1910e261c6c558819b0e3e1c740368fb5281a10c40d185e9083a3fac7b48847253203bc43b8f7b1e2e4d4c31080aa83470554373864c83231c4c38e8aa082ab06a40d287130e3e018438d8ab10346003438e8af103361c140368fb5281a06440aa84d309aa3a4448381af035a175425841af96c6310461c8b0115c106b62a88f8283231c7c03081a300da06a4389871b15620644006871d15e2066c38285e9036e02ae5b480ab187106a638980610e362ac40d1871d035e066a0d2c71f00c2068c00687130e3a2bc438d819b04d61c1437381ad10ae11f40308ab10322003432b81c305d2261481790870fda1024107872b0352069460e41a980c209ac71281a88387018441b41b78cb640bc1748b4907662d8a0d7c26b16522ccc1a68469162906b6389891283530eac9d289e48347252c0a38713156a1c4c006871d15e21c6c558826b0e3e1c1452785e1001a068c174889f1116080497441a3801a2d9c0d18b58834b1784174889f11164ba43ac82f483471acc2f092ed08ce2224446889110c21d641758b4d1e362d020cec4310b05066e389819580c22a720c8c5dd0bc2313a00bc26b002d0636131831a83131c742e189512321060e7f980a312b20c420c0c5fd036901668cf805882f30a241d684f526060b520b1c289122a1c6c26a81630dc105de1a886790e36197201ac5e70bca37b435586e3006a1b1c30b417389be04d205fc71320c602fc11c899101f21aea0b7c6330e99) (ReplayFast.packedGroup 6 0x747298047004e19d2023c5d320c5009e3048062803b003c15d8029004e2ddc00e4027a126003c15d80292696402400a800d0e26168c00e87190486025c37a85ee803b003c84990630b920e641174015801e394c11883e900b2418a007c01d002a394c9a5800100de012c8c88d83201216b42e486b1001e19b403e82cf009e19d42d486cb0d82011c000800d005e009c3708a3d12de28d2027c00d005e012c8c8934b0002394c804801d001e01bc336807d059e137c00a91c10d624ea432a826b057605d408686cd01aa009c5168a2f147a28ec174819c80974704729800104d6012c02787490c62176433a873f0139013e2608e5300021c4c135909320c617447d480f10b920aec02f802d077e0374039404b80de3ef48ec8015003a013c01380012696015c5184027803a01f400a8e531f7a4d2c389805b01f2012c2ec802700ca019c03b82751de6114477a40779e4e1144330406780ca115c226866104ea3be2032c06700ca09d46ac84491aa9019e69a82751aa5016e03e805b00ce34d413d8ce280cf019413d8ce908923392032cd37089234ea02dc05b08ae11344d58ef880b724e42288ef304f6384a027c07d008f023c045804f11ae336422884570246384a00ece531f7a1c4c00e8161008e1744a4780e2808f170c05c9092803b3ef40068faf02ce03f4037910f02c2007402d806503620004135806707f60c9c26b81470ece011a033c5d30b963d8a023c00126961e1403780150e2617641a183fb0ff6135c0a38007008e1d644f3404785ba24443ac804714de101c5014065801a04cca1381b9032d016e0cf859b0266065a02bc759000d011e16e8eed1de639ac29382ce802b0054000826b1ca6088c037934b05ba183430582bb203a2f0c0069121234601f44db80ab129a4f8c0cb8333079a1e3200ac00104d6088c02b81472469000600a856d26963ef472980010116012c03c40018002424c831900903b600542b68fbd1ca609ac0328d490732171c85480470e26019c02d817080cf089c03b80d70ce901960009063006f174c06040018002174c06080010e92174c2e185c90ada394c00a8761008e3ef49a5800d0e2609ac91582451a92277c1cc806f0cea18642ae80e709aa03d40858515056600dc0cb81c700ca1be427d838d0a3e47dc0f5800704661f1c3ac87bb1352079c2db40659a9203bc0b840379956018c4dd828d0f3900062b685d91ca63ef4389874f23b209ac00a8065076200dc2d185a1048a51f44ef873f022247dc6a49425015e169400687e1008e4d2c139802f00de19d41e69439091202941a0852100ce02fc0008e431c8238fc3078cf280cf01bc38b806714dd02fe05f80cf1dae11e4a148e16819f033c68785731afd033e2288ed50242385205fced31afa3d9c0908e1280cb15b42ec85a31f7a1c4c3a791d926960aec9f18367017d01662e19154808f448400ac12d0e26011c14c8129002a140c013c5c90271005607e856d1ca619547de8355008e04a408b85d9269603441a18299001a1c4c26a806f23824f240798619057612b406780152012035c0bf848901a601a42f685ef00b2001c12b811f0c9e040c085855108ba019415a8ef51e7612ec09f4015895a0a642d686550492003435887490c5200541fe802f004e001a00ac2990b5a0924094800d005e001c00a812f04ae009e08f80270eb229da00ac5ad049200541c686f90a2e095c08f800d005e09ac26f802716920d344f083011531009e43a8027151d033e26a856d01e64d2c8e084ad008e0a6409485d90b5a033c1a18249001a00bc23d86b1000e1d645388a6d004e29da079c56d1ca6011c09480c10ce902be34a812480cf1d6450d40478ada394c7de934b008e045c025c5a50b463234389826b01f2064c2e9874f20c6131488f85190015011e2b681170e2617642e485c70096033c3fd804706d6135a023c117001a1c4c2ec85c90b8e012c1e9804700dd012e07c80e4808f0ffc8e08117068609ac38985d90b8e03c4729934b04da003418b910f0b9219547de82730216491407c87fb01ca011c0ae804b00ca180c33081bd03ea18b415180f302561454165810302be1c9c6c58f7d1df212dc0a1404b854604ec080825d009611246bf8d251a1e340425980f3020e149c0a5404b84ba04ec1518067015e349c6aa8d111b1234dc6818d7d025607d408383e50b2a012c0a682cb096e040a080c45708a204c47694047854600341fb817102b204040a2813b008e115c2288ed31c7e3bcc5928ea2808f011c6938cf51a2235f428081a113b9011e03384491aa635fc6928cf31a6a343c0fa83e7096603cc02381bd029904ee09d8f370cb1051603286030cc226a431681f5037a03cc1e785150596040c0af8e47209e362a09fc1bd02b504c609883d50ac904c60df81bd1cbd04ae0e089be82531cfc150411f8eb229c2082c00d005d0026004896681ff002421040158012005205cc009017102b600480ac81f7002482240f580120512078c0090d3503be00482d681db00242fb40df80121e62069c0090c55031e00491188187002414040ab80123e5a054c0090751029e0048fbe814b0024317409780124082040c00905b501e600490c080ef00247e4407380123eca034c0090df5018e0048740809b105c026405f80123f1c8aa83f30c560e0c98240538012)))) (q (q (ReplayFast.packedGroup 6 0x3626e81948007014c006912b005e05ec38f82f701160ef450880d30006177c0188f14801b014c007800d0e8e0f041df8a110b4a171c47792bf01ca028471081b5070a037c2e1874701f64bdc33d8464801b0d1c009874b0d62169413592bf0bb2003450880270102041400780d30006177c33e8979015e049c05d841d098a4adc02a803902f60e140b5832b01f63d147a38e750a520242007c02900a62844007875d00dd003e00a82491422034c00185df04d60034358868311122234430803702f600bc01f800f00c20cac3ac84df0149018604e93b5012100fe039808f1bd600fa01bca1101a6000c00a86b104d600341c686f30e9e16b401b80cf00c60a3ca1640378bbe0924341888d10c200dc00780610eb2521c052403780e6023c6f583f9006d00fe9bc803680631d342d686b1279e018200ac38b0de60e3c017817b1422034c00185df01021ab43a7874d0b5a1ac49e78064800709ac5088273033e07743538827002a0de412f806d281a043c339922b002e020c05a80031e4a383c15681f50f0200c46b8403794de157c5384035819219e401f8075028e1aac0148011020a26dc0098035006e1d3c942874b076e035404284cb1cca1f1201bc03700e900d603a80c10ba601d4355802904d626dc00981690bca176c08280511bda051c00893070e9e4a143a58e9900d20ed430d80350d9a082c08480c50612387c3f680af011a1d92042ce4f1caa15cc7164075810a00f403a408581a6503403a80c90bba00440328105010a04540ca408584d60144082878f126e0774065805d290e37ac2d69307009501d6135801101a603242ee940d013e494c43d87f70017027c069805900a2002c18482e9018501be009874c8017083c97c800a8057004c2e386c48043038406685c901b9007e00984d50e9e134c483401181ce004403a8329005601fa008c0930b4a03a408e91e3010a06cc07385a501f200a404084ab0162008400f9423249e00440b689b328ce0c3426b8fa907b6131492e80eb0d5e01bc30993110cf103a608e85d501d1038e26480d680df038c03740eb80ea00a410c802d027a1e7c04f8a8d01763bda037c6af03ba1814173852b00de1942074d1e301f216941fd84d709560202008c3df00c603dc14a801081cf04749f283f681c700fc3cf85e3019100fe01f800681bb224c06dc74f068e004a06cc2890b66002600487c480df113403740d78ade121a06ac56f033100be0c7802e819f167c01740c386d2046a05cc56901d101060bc804080ab1cfc02a40ad8e36138a045ccf705d901061eb80c2801b00f405c80d3012e02b40ee8a4d001a00bc233808b0192010435982f1084d02e605c80c9011729340bc808a81731aac49a8013149a02b430c800d01020f4c334808a815b02b4526808301171d6403c406985d60ba4034400f817201bc2fa893704d6003446e800f005e0324a06840726a621e4424822d1bfe153c18c808b019d02e605c89c700c102e60378937001e424c358800d005e077417d86651225022e3ac80b8801f29bc3ac800e80c3022c3ac808e804f018401340d380c22ab203dc06100f5032e03080ca81a3018406c40cf80c21fe2064c0611561031e0308662817f018456340bd80c21c9205cc061140d02be03093d0815b018449540ab80c2243a052c0611885028e0308b28813b01845ac409b80c22b5a04bc061163502460308c12811f01845d9408b80c2307a03fc06113c901f60308a1880f30184585407780c22bea039c061169901c603088f880d70184566406980c22d02033c06114d101960308a9280bf0184570405d80c22a8202dc061157501660308a4080af01844f7405180c2293a027c06114f5012e0308a5e808f0184510404380c2287200cc061003233b4556403b8b4a003404089a701461aba01cc5a500720f041df88fa80731a1c3a8823d04b100ce3548411012100c68878fb900a242da016c5ab018d00a60388a1100a6095c508807100a6107404985a504e6067c1e4879f0cf63b6403580630f721edc3b8877b0052478c70c80eb0136010c01c8ef700763612014d10f00f20a546c28ef703e63cfa013caad06aa009c03f869300e2282402980ed0a9e2a4c55a8a9d0f3e1c245504027802e0d5403f92bf0b4a0f7c1ec800d0052009c08c40298b56031c47981fb0026171c2e48eb303060392013c0f7030100763578080802b01b40a0400f80c230ca000c56d0001002e107830a80031c4c135934b1f7a394c0079349002a0074019802d006200841f683ef0312406c00085a50b42174ca3c80ad00150006729800f00024d2480d801d006600540168021031209ac01883fd0caa3ef41aa934b064e0e640b8811d004e104c003897f0eb2036c7a68a44804f51e44a6860913ad0076013800f2692394c38980470b9200741cc93df022600a43038068803b007402385c9001e394c9a4901b004e4d2c389817100ba012c0278243028e3d02027c5c904d6013c07f860900e5012e0068719098a09ac025804f09ae2ddc064925b074d013e20a84d50cea1bd42ae404b84863d04303860919da05a2023c00f2692406c0138e531f7a4d2c389826b0e9e02f42ec83470782168c7f38f410732002a013d349001e4d2c00a83fd1f7a0d5413589370b8623b474084d9000e1d6452289db14de0c04528401d801e) (ReplayFast.packedGroup 5 0x1c438d8289008a059496340178ffe002413580170032014408281dd00060bac03280590112009c12583951f3a4b3c6124019802e00240ee801903ba006c13580508037000c1258011020a426c0c287f3072a222c0ff80c9271e1ac47ce806480330044082800304d6016c04d80ab004e426c23387f30fda0114445900127f61a042d286df0afa05ec00c401780ea002400183730e361ccc0ee81050512035c069800304d601940288059017e088c7734009800609ac00b80090046014402c806500ea1b04017400980121a9c082836900060dcc135801a802f0414004836900060dcc13586a3002e016400dc3ab0f1e00d400980d8802f0024135800306e60da4351810506aa26f400980d915e601441d58065110a00c402e40099082005c001826b00a2002401a40178ffe005c001801121361fb43fa87b3001201d410c8801020a000c00d8395232200dc03f801d026a137c02f403780fa05cc048401d802204141bb807e80370414001847f00fd0026008810506e609ac38d86c1051222ec2f59441072a061412480090d41005e001837304d6041400b80750e361b0445d88dd262251041ca80a30b5a01dc06c84df0ace1cfc0bd817d0032015a00bc011020a09ac04b805b00060dcc10c805700f605f40d587b11076125424883fd05e2118423380d303ba457c0ba82c511d1000e001806700ca001c01b826b0eb2005c03c80a3267e0eb4008810509be036c2d68039019201d437281dd003a1a8c2f280b300f626dc009801a802f01643ac8055002e00dc135803f013e013c02e810526f60eb400884df0096036c97a85ad0fda400478d90af08c207743ee86a302ed0156166933f017900fe3ac8017006e013c02e8105075a004406d830b0b5a1fcc3f687c920020a0c85780c7003a077201cc91512e1000e03388410006010401a403792a62102019cbc3069d00c608284df002201d410c807f02fa026409a87ad035500be24582eb1aae0044082826b06e6034c03a820f0e364e3c1448309072a1fcc3f6888b10024b941bd81dd049200249824027820a1ac484982eb04d600bc008802701924c449c780490b5a0e540ee84670062021c02c8f89200a3092018c2eb030a0c1c12587ed0fa6017a017c10509161ac41b9802f03ba119c35980c90e364c4439980e305ba02f43ac8f1d049601aa017c48b020a1ac41b988e90d4613b405680c9004f1ac435981dd2482092447484612126041410c807f091605f49088807101220ec43084910afa137c068401d8432007200cc213003100761358081002a000c00e802307ae01d200cc5a5246a06d200ac0030d4a0062007d01d0065)) (q (ReplayFast.packedGroup 3 0x41401e800d003e16b40448395200e05f403f4013802a002442080130032041400e8016802b006c00488410086000c0088105001a007c2d685ba80132104001801500a6337c468802d03f60084004401d8022426c3fa884909b602da00dc03d0005005600a80808033271c0014017812a011a004c05319da00b495f803b0055001e00185a300c6010435480748007001c135800903ba005c3ff805100321aac0828029136e00d400982890bc6035c0b48065002606540828467005200440018373003605f404a8e270112074c06a401b805201fa00cc26b002e1ffc028800903ba000c0828011005201d4032807f25de) (q (ReplayFast.packedGroup 2 0x1c004800d0006001400585a7014e1c6c6768033069e14440078e2901521434026400b802200140ee80090006001c2d380a7013e034c3cf92f310f61fdc2ef800a800b000c00385a7014e003449b8005009219ea006c075000e0a7c0014009826e001e13580511082002400380670006004c17580091082) (ReplayFast.packedGroup 0 0x10006001400380b9000a001c7148024800b000c01e826b0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34124 : (runProg 6 (evenMask 217) (s34124,get4 s34124 0) p34124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h94 h100 h104 h112 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34124 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z4979 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1714,(R Z5696 u100 100),Z1714,Z1714⟩,⟨(R (R Z2585 u54 54) u58 58),Z6980,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z194,Z3795,Z194,Z194⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5129 u20 20) u84 84) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1914,Z6126,Z1914,Z1914⟩,⟨(R (R Z2740 u54 54) u61 61),Z7269,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4202,Z387,Z387⟩,⟨Z1282,Z5342,Z1282,Z1282⟩,⟨Z2151,Z6756,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7589,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z620,Z4523,Z620,Z620⟩,⟨(R Z1473 u61 61),(R Z5526 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2323,Z6859,Z2323,Z2323⟩,⟨Z3378,Z7827,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z911 u84 84),Z5027,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1761 u100 100),(R Z5758 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2626,Z7058,Z2626,Z2626⟩⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,⟨(R Z1128 u94 94),(R (R Z5163 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1957,Z6374,Z1957,Z1957⟩,⟨(R Z2771 u125 125),Z7360,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z461 u12 12),Z4283,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1347,(R Z5379 u120 120),Z1347,Z1347⟩,⟨Z2189,(R Z6783 u80 80),Z2189,Z2189⟩,⟨(R u121 Z3058 121),Z7641,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z653,Z4603,Z653,Z653⟩,⟨(R Z1577 u63 63),(R Z5588 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6885,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R Z5071 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1814 u100 100),Z5812,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2656,Z7146,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z314 7),Z3931,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5220,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6614,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u127 Z2862 127),(R Z7432 u80 80),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4412 u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,Z5429,Z1384,Z1384⟩,⟨Z2234,Z6808,Z2234,Z2234⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7714,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4699 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1595 127),(R Z5622 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u112 Z2432 112),(R Z6902 u80 80),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3739,Z88,Z88⟩,⟨Z1060,(R (R Z5102 u20 20) u84 84),Z1060,Z1060⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨Z2674,Z7184,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4139 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1232 u120 120),Z5283,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2097 57),Z6721,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2946 57),Z7491,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4471 u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5478 u120 120),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u112 Z2274 112),Z6831,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3321,Z7778,Z3321,Z3321⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4917 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1659,(R (R Z5660 u100 100) u120 120),Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R Z6939 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z859,(R Z4992 u100 100),Z859,Z859⟩,⟨Z1729,(R Z5703 u100 100),Z1729,Z1729⟩,⟨Z2598,Z6989,Z2598,Z2598⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3805,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R (R (R (R Z5135 u20 20) u84 84) u100 100) u120 120),Z1106,Z1106⟩,⟨Z1923,Z6162,Z1923,Z1923⟩,⟨(R Z2745 u61 61),Z7276,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4223,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5349 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6762,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z7594,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z629,Z4547,Z629,Z629⟩,⟨Z1490,(R Z5530 u100 100),Z1490,Z1490⟩,⟨Z2334,Z6863,Z2334,Z2334⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,(R Z5051 u120 120),Z915,Z915⟩,⟨Z1765,Z5777,Z1765,Z1765⟩,⟨Z2640,Z7064,Z2640,Z2640⟩⟩,⟨⟨Z291,Z3841,Z291,Z291⟩,⟨(R u7 Z1137 7),(R (R Z5178 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1965 104),Z6418,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z2815 126),Z7375,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4306,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1359,Z5388,Z1359,Z1359⟩,⟨Z2207,(R Z6787 u80 80),Z2207,Z2207⟩,⟨(R u64 Z3088 64),Z7663,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4614,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1581,(R Z5593 u100 100),Z1581,Z1581⟩,⟨(R u126 Z2393 126),Z6889,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z5079 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1820,(R Z5835 u120 120),Z1820,Z1820⟩,⟨Z2660,Z7155,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z318 71),Z4064,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5243,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),Z6666,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2868 127),(R Z7440 u80 80),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z519,Z4431,Z519,Z519⟩,⟨Z1388,Z5439,Z1388,Z1388⟩,⟨Z2238,Z6812,Z2238,Z2238⟩,⟨(R u127 Z3257 127),Z7747,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4711 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,Z5630,Z1606,Z1606⟩,⟨(R u127 (R u112 Z2437 112) 127),Z6919,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R (R Z5113 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1885,Z5998,Z1885,Z1885⟩,⟨Z2683,(R Z7200 u80 80),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4147 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),Z5305,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),Z6727,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2951 121),Z7508,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4478 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1432 76),Z5497,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6839,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3326,Z7801,Z3326,Z3326⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z4934 u120 120),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u65 Z1689 65),(R Z5667 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6947,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,(R (R Z4999 u100 100) u120 120),Z883,Z883⟩,⟨Z1744,(R Z5722 u120 120),Z1744,Z1744⟩,⟨Z2608,Z7006,Z2608,Z2608⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3818,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1114,Z1114⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6266,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2757,(R Z7299 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z424 65),Z4246,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,(R Z5355 u100 100),Z1328,Z1328⟩,⟨Z2173,Z6772,Z2173,Z2173⟩,⟨(R u57 Z3034 57),Z7605,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z641,Z4566,Z641,Z641⟩,⟨(R (R Z1498 u94 94) u125 125),Z5549,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2344 u125 125),Z6868,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R (R Z5060 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1773,Z5784,Z1773,Z1773⟩,⟨Z2645,(R Z7074 u80 80),Z2645,Z2645⟩⟩,⟨⟨Z296,Z3861,Z296,Z296⟩,⟨(R u7 Z1145 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,Z6494,Z1977,Z1977⟩,⟨Z2825,(R Z7400 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z479 76),Z4339,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1372,(R Z5405 u120 120),Z1372,Z1372⟩,⟨Z2222,Z6794,Z2222,Z2222⟩,⟨(R Z3118 u128 128),Z7689,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4635,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1585,(R Z5605 u120 120),Z1585,Z1585⟩,⟨(R (R Z2424 u48 48) u63 63),Z6893,(R (R Z2424 u48 48) u63 63),(R (R Z2424 u48 48) u63 63)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R (R Z5089 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1827,(R Z5860 u120 120),Z1827,Z1827⟩,⟨Z2664,Z7167,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z322 71),Z4116,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),(R Z5250 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2023 71),Z6713,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2885,(R Z7459 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z526 76),Z4451,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1392,(R Z5444 u100 100),Z1392,Z1392⟩,⟨Z2244,Z6819,Z2244,Z2244⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7752,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4722 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u64 Z1616 64),Z5645,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u112 Z2481 112),Z6925,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1075,(R (R Z5118 u20 20) u84 84),Z1075,Z1075⟩,⟨Z1897,Z6018,Z1897,Z1897⟩,⟨(R (R Z2713 u100 100) u120 120),Z7238,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4175 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1268 121),(R Z5315 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z6735,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),Z7520,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4499 u100 100),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1442 u84 84),Z5504,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2306,Z6846,Z2306,Z2306⟩,⟨Z3353,Z7807,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z819 1),Z4952,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1698 65),(R (R Z5677 u100 100) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),Z6961,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,Z5010,Z899,Z899⟩,⟨Z1757,(R Z5744 u120 120),Z1757,Z1757⟩,⟨Z2613,Z7014,Z2613,Z2613⟩⟩,⟨⟨Z267,Z3825,Z267,Z267⟩,⟨(R Z1123 u94 94),(R (R Z5153 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z1952 104),(R Z6322 u80 80),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2766 u125 125),Z7320,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4262,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u94 94),(R Z5370 u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2185,(R Z6779 u80 80),Z2185,Z2185⟩,⟨(R u121 Z3048 121),Z7614,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z649,(R Z4578 u120 120),Z649,Z649⟩,⟨Z1565,Z5579,Z1565,Z1565⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6879,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3674,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z956,(R (R Z5067 u20 20) u84 84),Z956,Z956⟩,⟨Z1790,Z5805,Z1790,Z1790⟩,⟨Z2649,Z7092,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z305 7),Z3868,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z5205 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),Z6542,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,(R Z7415 u80 80),Z2848,Z2848⟩⟩,⟨⟨Z484,Z4362,Z484,Z484⟩,⟨Z1377,(R Z5412 u120 120),Z1377,Z1377⟩,⟨Z2228,Z6800,Z2228,Z2228⟩,⟨(R Z3123 u128 128),Z7706,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4683 u120 120),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1590,Z5613,Z1590,Z1590⟩,⟨(R u112 Z2428 112),Z6898,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,(R (R Z5097 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1834,Z5958,Z1834,Z1834⟩,⟨Z2668,(R Z7173 u80 80),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4127 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,(R Z5274 u120 120),Z1222,Z1222⟩,⟨Z2083,Z6717,Z2083,Z2083⟩,⟨(R u57 Z2939 57),(R Z7466 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z545,(R Z4460 u120 120),Z545,Z545⟩,⟨Z1398,Z5462,Z1398,Z1398⟩,⟨(R (R Z2264 u12 12) u48 48),Z6825,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7769,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4906 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5653 u100 100),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z6933 u80 80),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3527⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3782,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1082,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1082,Z1082⟩,⟨Z1903,Z6070,Z1903,Z1903⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7255,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4181 u20 20) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1276 121),(R Z5324 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6746,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z7548,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4507 u100 100),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1464,(R Z5521 u100 100),Z1464,Z1464⟩,⟨(R (R Z2318 u46 46) u61 61),Z6852,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3372,Z7815,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z843 65),(R Z4963 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R (R Z5684 u100 100) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,Z6969,Z2570,Z2570⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4985,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,(R (R Z5699 u100 100) u120 120),Z1723,Z1723⟩,⟨(R (R Z2586 u54 54) u58 58),Z6982,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3799,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5132 u20 20) u84 84) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1919,Z6138,Z1919,Z1919⟩,⟨(R (R Z2741 u54 54) u61 61),Z7270,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4206 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z5343,Z1288,Z1288⟩,⟨(R (R Z2157 u46 46) u58 58),Z6757,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7590,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z621,Z4530,Z621,Z621⟩,⟨Z1484,(R Z5527 u100 100),Z1484,Z1484⟩,⟨Z2325,Z6860,Z2325,Z2325⟩,⟨Z3380,Z7828,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z912 u84 84),(R Z5033 u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1762 u100 100),Z5759,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2630,Z7060,Z2630,Z2630⟩⟩,⟨⟨Z288,Z3837,Z288,Z288⟩,⟨Z1129,(R (R Z5167 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u104 Z1961 104),Z6386,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z2803 126),Z7370,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4301 u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1349,Z5380,Z1349,Z1349⟩,⟨Z2194,(R Z6784 u80 80),Z2194,Z2194⟩,⟨(R u121 Z3059 121),Z7645,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z654,Z4607,Z654,Z654⟩,⟨(R Z1578 u63 63),(R Z5589 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6886 u80 80),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R Z5073 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1815 u100 100),(R Z5814 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2657,Z7148,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z315 7),Z3935,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z5235 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6622,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2863,(R Z7434 u80 80),Z2863,Z2863⟩⟩,⟨⟨(R Z515 u12 12),Z4416,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1385,(R Z5431 u100 100),Z1385,Z1385⟩,⟨Z2235,Z6809,Z2235,Z2235⟩,⟨(R u127 Z3254 127),Z7739,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4703,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1597 127),Z5623,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6903,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3741,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1062,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1062,Z1062⟩,⟨Z1873,Z5986,Z1873,Z1873⟩,⟨Z2677,(R Z7193 u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4140 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5289 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2099 57),Z6723,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2947 57),Z7504,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4473 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1423 76),Z5479,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u112 (R u76 Z2275 76) 112),Z6832,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3322,Z7797,Z3322,Z3322⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R (R Z4918 u20 20) u84 84) u120 120),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u1 Z1663 1),(R Z5661 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z6942 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z4993 u100 100),Z864,Z864⟩,⟨Z1734,(R (R Z5705 u100 100) u120 120),Z1734,Z1734⟩,⟨Z2599,Z6990,Z2599,Z2599⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3806,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1108,Z1108⟩,⟨Z1924,Z6178,Z1924,Z1924⟩,⟨Z2748,(R Z7293 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z418 65),(R Z4242 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5350,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2164,(R Z6764 u80 80),Z2164,Z2164⟩,⟨(R u57 Z3022 57),Z7595,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z631,Z4548,Z631,Z631⟩,⟨(R (R Z1495 u94 94) u125 125),Z5532,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2336,Z6865,Z2336,Z2336⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z916 u84 84),(R Z5054 u120 120),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1767,(R Z5780 u120 120),Z1767,Z1767⟩,⟨Z2642,Z7065,Z2642,Z2642⟩⟩,⟨⟨Z293,Z3854,Z293,Z293⟩,⟨(R u7 Z1139 7),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1966 104),Z6438,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z2816 126),Z7379,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4308,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1364,(R Z5394 u120 120),Z1364,Z1364⟩,⟨Z2210,(R Z6789 u80 80),Z2210,Z2210⟩,⟨(R u64 Z3089 64),Z7665,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4616,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1582,(R Z5594 u100 100),Z1582,Z1582⟩,⟨(R u126 Z2394 126),Z6890,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R (R Z5082 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1821,Z5855,Z1821,Z1821⟩,⟨Z2661,Z7156,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z319 71),Z4071,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5244 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z6694,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2869 127),(R Z7442 u80 80),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z522 76),Z4434,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1389,(R Z5440 u120 120),Z1389,Z1389⟩,⟨Z2239,Z6814,Z2239,Z2239⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7748,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4714,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1611,(R Z5640 u120 120),Z1611,Z1611⟩,⟨(R u127 Z2439 127),Z6920,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1072,Z1072⟩,⟨Z1893,Z6002,Z1893,Z1893⟩,⟨(R Z2689 u20 20),Z7207,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4151 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R Z5307 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),Z6728,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),Z7510,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4490 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1433,(R Z5500 u120 120),Z1433,Z1433⟩,⟨(R u76 Z2284 76),Z6840,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3341,Z7802,Z3341,Z3341⟩⟩,⟨⟨Z811,Z4935,Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R Z5669 u100 100) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6948,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R Z5000 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1746,Z5723,Z1746,Z1746⟩,⟨Z2610,Z7009,Z2610,Z2610⟩⟩,⟨⟨Z247,Z3822,Z247,Z247⟩,⟨Z1115,(R (R Z5146 u20 20) u84 84),Z1115,Z1115⟩,⟨(R (R Z1949 u46 46) u54 54),Z6286,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2758,(R Z7300 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z427 65),Z4247,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1336 u94 94),(R (R Z5360 u100 100) u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2177,Z6773,Z2177,Z2177⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7608,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z644,Z4567,Z644,Z644⟩,⟨(R Z1499 u125 125),(R Z5556 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2345 u125 125),Z6870,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5061 u20 20) u84 84) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1787,(R Z5786 u120 120),Z1787,Z1787⟩,⟨Z2646,(R Z7075 u80 80),Z2646,Z2646⟩⟩,⟨⟨Z297,Z3862,Z297,Z297⟩,⟨(R u7 Z1146 7),(R (R (R Z5187 u20 20) u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z6502,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2826,(R Z7402 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z480 76),Z4351,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1373,Z5406,Z1373,Z1373⟩,⟨Z2223,Z6795,Z2223,Z2223⟩,⟨(R Z3119 u128 128),Z7690,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4638 u120 120),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u127 Z1586 127),Z5606,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6894,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3727,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1046,Z1046⟩,⟨Z1828,(R Z5863 u120 120),Z1828,Z1828⟩,⟨Z2665,Z7168,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4122 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),(R (R Z5255 u100 100) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6714,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u64 Z2887 64),(R Z7461 u80 80),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z529 76),Z4454,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1393,(R (R Z5451 u100 100) u120 120),Z1393,Z1393⟩,⟨Z2245,Z6821,Z2245,Z2245⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7753,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4723 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1623,(R Z5647 u120 120),Z1623,Z1623⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6926,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3522⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨Z1076,(R (R Z5119 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1899,Z6022,Z1899,Z1899⟩,⟨(R (R Z2714 u84 84) u120 120),Z7241,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),Z5317,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z6740,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),Z7539,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4502 u100 100) u120 120),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1447,(R Z5506 u120 120),Z1447,Z1447⟩,⟨Z2310,Z6848,Z2310,Z2310⟩,⟨Z3355,Z7812,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z821 1),Z4953,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1700 65),(R Z5678 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),Z6963,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z908,(R Z5018 u120 120),Z908,Z908⟩,⟨Z1758,(R Z5747 u120 120),Z1758,Z1758⟩,⟨Z2619,Z7018,Z2619,Z2619⟩⟩,⟨⟨Z268,Z3828,Z268,Z268⟩,⟨(R Z1124 u94 94),(R (R (R Z5154 u20 20) u84 84) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z1953 104),(R Z6342 u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2767 u125 125),Z7322,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z436,Z4263,Z436,Z436⟩,⟨(R Z1340 u94 94),Z5371,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2186,(R Z6780 u80 80),Z2186,Z2186⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7630,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z650,(R Z4579 u120 120),Z650,Z650⟩,⟨Z1574,(R Z5581 u120 120),Z1574,Z1574⟩,⟨(R u126 Z2380 126),Z6880,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R (R Z5068 u20 20) u84 84),Z958,Z958⟩,⟨Z1791,(R Z5808 u120 120),Z1791,Z1791⟩,⟨Z2651,Z7097,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z306 7),Z3875,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5206,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),Z6562,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2849 u63 63),(R Z7416 u80 80),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z485,Z4364,Z485,Z485⟩,⟨Z1378,Z5413,Z1378,Z1378⟩,⟨Z2230,Z6802,Z2230,Z2230⟩,⟨(R u126 Z3204 126),Z7708,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z705,Z4687,Z705,Z705⟩,⟨Z1591,(R Z5614 u120 120),Z1591,Z1591⟩,⟨(R u112 Z2429 112),Z6899,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1053,(R (R Z5098 u20 20) u84 84),Z1053,Z1053⟩,⟨Z1838,Z5962,Z1838,Z1838⟩,⟨Z2669,Z7176,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4130 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),Z5275,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2086 57),Z6718,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),(R Z7468 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4462,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1401,(R Z5470 u120 120),Z1401,Z1401⟩,⟨(R (R Z2267 u12 12) u48 48),Z6827,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3317,Z7772,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4908 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5655 u100 100),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2507,(R Z6935 u80 80),Z2507,Z2507⟩,Z3530⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3783,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1088,(R (R Z5125 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1905,Z6074,Z1905,Z1905⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7263,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4182 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),Z5325,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2131,Z6748,Z2131,Z2131⟩,⟨(R (R u121 Z2964 121) u125 125),Z7568,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z599,(R Z4508 u100 100),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5522 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6853,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3373,Z7817,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),Z4964,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z5685 u100 100),Z1706,Z1706⟩,⟨Z2576,Z6972,Z2576,Z2576⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z4988 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,(R Z5700 u100 100),Z1724,Z1724⟩,⟨Z2587,Z6984,Z2587,Z2587⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1103,Z1103⟩,⟨Z1920,Z6142,Z1920,Z1920⟩,⟨(R (R Z2743 u54 54) u61 61),Z7274,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4207 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5344,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6760,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3018,Z7591,Z3018,Z3018⟩⟩,⟨⟨Z625,Z4535,Z625,Z625⟩,⟨Z1485,(R Z5528 u100 100),Z1485,Z1485⟩,⟨Z2330,Z6861,Z2330,Z2330⟩,⟨Z3382,Z7829,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),Z5045,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1763,(R Z5765 u120 120),Z1763,Z1763⟩,⟨Z2632,Z7061,Z2632,Z2632⟩⟩,⟨⟨Z289,Z3839,Z289,Z289⟩,⟨(R u7 Z1132 7),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1962 104),Z6394,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2806 126),Z7373,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4302 u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1352,Z5382,Z1352,Z1352⟩,⟨Z2196,(R Z6785 u80 80),Z2196,Z2196⟩,⟨(R u121 Z3060 121),Z7650,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z657,(R Z4610 u120 120),Z657,Z657⟩,⟨(R Z1579 u63 63),(R Z5590 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6887,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R (R Z5075 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1816 u100 100),Z5826,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2658,Z7149,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z316 7),Z3955,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5237,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6638,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u127 Z2865 127),(R Z7436 u80 80),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4422 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1386,Z5433,Z1386,Z1386⟩,⟨Z2236,Z6810,Z2236,Z2236⟩,⟨(R u127 Z3255 127),Z7741,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4704,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1598 127),Z5628,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u112 Z2434 112),Z6909,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3750,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1064,(R (R Z5111 u20 20) u84 84),Z1064,Z1064⟩,⟨Z1876,Z5990,Z1876,Z1876⟩,⟨Z2678,(R Z7194 u80 80),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4142 u20 20) u84 84) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5290,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2100 57),Z6724,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7505,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4474 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1426 76),(R Z5485 u120 120),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2278 76),Z6833,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3323,Z7799,Z3323,Z3323⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),(R (R Z4919 u20 20) u84 84),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R u1 Z1666 1),(R Z5663 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),(R Z6943 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3606,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z871,(R Z4994 u100 100),Z871,Z871⟩,⟨Z1735,(R Z5714 u120 120),Z1735,Z1735⟩,⟨Z2602,Z6994,Z2602,Z2602⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3808,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,(R (R Z5138 u20 20) u84 84),Z1109,Z1109⟩,⟨Z1931,Z6202,Z1931,Z1931⟩,⟨Z2749,(R Z7297 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z421 65),(R Z4243 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,(R Z5353 u100 100),Z1316,Z1316⟩,⟨Z2166,Z6769,Z2166,Z2166⟩,⟨(R u57 Z3032 57),Z7596,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z632,Z4555,Z632,Z632⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5539 u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2339,Z6866,Z2339,Z2339⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z928,(R (R Z5057 u20 20) u84 84),Z928,Z928⟩,⟨Z1768,Z5781,Z1768,Z1768⟩,⟨Z2643,Z7066,Z2643,Z2643⟩⟩,⟨⟨Z294,Z3858,Z294,Z294⟩,⟨(R u7 Z1141 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1968,Z6442,Z1968,Z1968⟩,⟨(R u126 Z2818 126),Z7380,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4318,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1369,Z5395,Z1369,Z1369⟩,⟨Z2217,(R Z6790 u80 80),Z2217,Z2217⟩,⟨(R Z3095 u58 58),Z7669,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4627,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 Z1583 127),(R (R Z5595 u100 100) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2401,Z6891,Z2401,Z2401⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,(R (R (R Z5085 u20 20) u84 84) u120 120),Z1038,Z1038⟩,⟨Z1822,(R Z5857 u120 120),Z1822,Z1822⟩,⟨Z2662,Z7160,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z320 71),Z4091,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z5245,Z1182,Z1182⟩,⟨(R u71 Z2021 71),Z6702,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2874 u120 120),(R Z7446 u80 80),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u76 Z523 76),Z4438,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1390,Z5441,Z1390,Z1390⟩,⟨Z2240,Z6816,Z2240,Z2240⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7750,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4715,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1612,Z5641,Z1612,Z1612⟩,⟨(R u127 Z2441 127),Z6922,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1073,(R (R Z5116 u20 20) u84 84),Z1073,Z1073⟩,⟨Z1894,Z6006,Z1894,Z1894⟩,⟨(R Z2690 u20 20),Z7217,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4167 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),Z5308,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z6732,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2953 121),Z7514,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4491 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1436 76),Z5501,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6841,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3351,Z7804,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),(R Z4949 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5670 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6955,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),Z5006,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,(R Z5729 u120 120),Z1755,Z1755⟩,⟨Z2611,Z7012,Z2611,Z2611⟩⟩,⟨⟨Z262,Z3823,Z262,Z262⟩,⟨Z1118,(R (R Z5148 u20 20) u84 84),Z1118,Z1118⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6294 u80 80),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2761,(R Z7303 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1337 u94 94),(R Z5361 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2180,Z6775,Z2180,Z2180⟩,⟨(R u121 Z3046 121),Z7609,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z646,Z4571,Z646,Z646⟩,⟨Z1553,Z5557,Z1553,Z1553⟩,⟨(R Z2346 u125 125),Z6872,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R Z5062 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,(R Z5793 u120 120),Z1788,Z1788⟩,⟨Z2647,(R Z7078 u80 80),Z2647,Z2647⟩⟩,⟨⟨Z298,Z3864,Z298,Z298⟩,⟨(R u7 Z1148 7),(R (R Z5188 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z6506,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2832,(R Z7404 u80 80),Z2832,Z2832⟩⟩,⟨⟨(R u76 Z481 76),(R Z4358 u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1375,(R Z5409 u120 120),Z1375,Z1375⟩,⟨Z2224,Z6798,Z2224,Z2224⟩,⟨(R Z3120 u128 128),Z7694,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4639 u120 120),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u127 Z1588 127),Z5608,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6895,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R (R Z5093 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1832,(R Z5869 u120 120),Z1832,Z1832⟩,⟨Z2666,Z7170,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4123 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u20 20),(R Z5256 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6715,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u64 Z2896 64),(R Z7464 u80 80),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z531,(R Z4458 u120 120),Z531,Z531⟩,⟨Z1394,(R Z5452 u100 100),Z1394,Z1394⟩,⟨Z2250,Z6822,Z2250,Z2250⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7764,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4904 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u64 Z1626 64),Z5648,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6928,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3778,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1077,(R (R Z5121 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1900,Z6030,Z1900,Z1900⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7249,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),Z5318,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z6741,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),Z7542,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4504 u100 100) u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1459,(R Z5509 u100 100),Z1459,Z1459⟩,⟨Z2313,Z6849,Z2313,Z2313⟩,⟨Z3357,Z7813,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z823 1),Z4956,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z5681 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6965,Z2560,Z2560⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5019,Z909,Z909⟩,⟨(R Z1759 u100 100),Z5748,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2620,Z7020,Z2620,Z2620⟩⟩,⟨⟨Z269,Z3830,Z269,Z269⟩,⟨(R Z1126 u94 94),(R (R Z5155 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z1954 104),Z6362,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2769 u125 125),Z7333,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z440,(R Z4266 u100 100),Z440,Z440⟩,⟨Z1341,Z5373,Z1341,Z1341⟩,⟨Z2187,(R Z6781 u80 80),Z2187,Z2187⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7637,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z651,Z4584,Z651,Z651⟩,⟨(R Z1575 u63 63),(R Z5584 u120 120),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u126 Z2382 126),Z6883,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R (R Z5069 u20 20) u84 84),Z961,Z961⟩,⟨Z1805,Z5809,Z1805,Z1805⟩,⟨Z2652,Z7100,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z308 7),Z3881,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),Z5214,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z6594,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2850 u63 63),(R Z7419 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z491,Z4383,Z491,Z491⟩,⟨Z1379,(R Z5415 u120 120),Z1379,Z1379⟩,⟨Z2232,Z6806,Z2232,Z2232⟩,⟨(R u126 Z3205 126),Z7709,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4688,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1592 127),Z5615,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6900,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1056,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1056,Z1056⟩,⟨(R Z1839 u40 40),(R Z5970 u80 80),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2671,Z7179,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4131 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5277,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),Z6719,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),(R Z7470 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4463,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1407,Z5471,Z1407,Z1407⟩,⟨(R u112 Z2269 112),Z6829,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3318,Z7773,Z3318,Z3318⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4911 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5657 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2509 57),(R Z6936 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3786,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5127 u20 20) u84 84) u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1908,Z6094,Z1908,Z1908⟩,⟨Z2719,Z7265,Z2719,Z2719⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4183 u20 20) u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1279 121),(R Z5337 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R Z6749 u80 80),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7578,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z609,Z4514,Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5523 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6856,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,Z7819,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z847 65),(R Z4976 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R Z5694 u100 100),Z1712,Z1712⟩,⟨(R (R Z2581 u54 54) u58 58),Z6976,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z4989,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,(R (R Z5702 u100 100) u120 120),Z1726,Z1726⟩,⟨Z2589,Z6988,Z2589,Z2589⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3803,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R (R Z5134 u20 20) u84 84) u100 100),Z1105,Z1105⟩,⟨Z1921,Z6154,Z1921,Z1921⟩,⟨(R (R Z2744 u54 54) u61 61),Z7275,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4215,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5348,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6761,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z7593,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z628,(R Z4543 u120 120),Z628,Z628⟩,⟨Z1487,(R (R Z5529 u100 100) u120 120),Z1487,Z1487⟩,⟨Z2332,Z6862,Z2332,Z2332⟩,⟨Z3384,Z7832,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3653,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z914 u84 84),Z5049,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1764 u100 100),Z5766,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2634,Z7062,Z2634,Z2634⟩⟩,⟨⟨Z290,Z3840,Z290,Z290⟩,⟨(R u7 Z1135 7),(R (R Z5170 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1963 104),Z6410,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z2807 126),Z7374,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4303 u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1358,(R Z5387 u120 120),Z1358,Z1358⟩,⟨Z2198,(R Z6786 u80 80),Z2198,Z2198⟩,⟨Z3071,Z7660,Z3071,Z3071⟩⟩,⟨⟨Z663,(R Z4612 u120 120),Z663,Z663⟩,⟨Z1580,(R Z5592 u100 100),Z1580,Z1580⟩,⟨(R u126 Z2391 126),Z6888,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R (R (R Z5076 u20 20) u84 84) u100 100),Z969,Z969⟩,⟨Z1817,(R Z5832 u120 120),Z1817,Z1817⟩,⟨Z2659,Z7154,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4051 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5239,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),Z6646,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2866 127),(R Z7437 u80 80),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z518 u12 12),Z4430,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1387,Z5435,Z1387,Z1387⟩,⟨Z2237,Z6811,Z2237,Z2237⟩,⟨(R u127 Z3256 127),Z7745,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4710 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,(R Z5629 u120 120),Z1600,Z1600⟩,⟨(R u127 (R u112 Z2435 112) 127),Z6918,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3752,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,(R (R (R Z5112 u20 20) u84 84) u120 120),Z1067,Z1067⟩,⟨Z1879,Z5994,Z1879,Z1879⟩,⟨Z2680,(R Z7195 u80 80),Z2680,Z2680⟩⟩,⟨⟨Z334,(R (R (R Z4144 u20 20) u84 84) u100 100),Z334,Z334⟩,⟨Z1235,Z5301,Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z6725,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2949 121),Z7506,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4476 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1430 76),Z5486,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 Z2280 112),Z6835,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3324,Z7800,Z3324,Z3324⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4924,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u1 Z1672 1),(R Z5664 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6946,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R Z4997 u100 100),Z882,Z882⟩,⟨Z1743,Z5715,Z1743,Z1743⟩,⟨Z2607,Z6999,Z2607,Z2607⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3809,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R (R Z5142 u20 20) u84 84),Z1112,Z1112⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6226,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2755,(R Z7298 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z422 65),Z4245,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R Z5354 u100 100),Z1322,Z1322⟩,⟨Z2171,Z6771,Z2171,Z2171⟩,⟨(R u57 Z3033 57),Z7603,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z635,Z4559,Z635,Z635⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5548 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2342 u125 125),Z6867,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R (R Z5058 u20 20) u84 84),Z935,Z935⟩,⟨Z1770,(R Z5783 u120 120),Z1770,Z1770⟩,⟨Z2644,(R Z7072 u80 80),Z2644,Z2644⟩⟩,⟨⟨Z295,Z3859,Z295,Z295⟩,⟨(R u7 Z1143 7),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1975,Z6486,Z1975,Z1975⟩,⟨(R Z2821 u120 120),(R Z7399 u80 80),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4322 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1370,Z5403,Z1370,Z1370⟩,⟨Z2220,(R Z6791 u80 80),Z2220,Z2220⟩,⟨Z3117,Z7671,Z3117,Z3117⟩⟩,⟨⟨Z683,Z4631,Z683,Z683⟩,⟨Z1584,(R Z5596 u100 100),Z1584,Z1584⟩,⟨(R Z2423 u48 48),Z6892,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1041,(R (R Z5086 u20 20) u84 84),Z1041,Z1041⟩,⟨Z1826,Z5858,Z1826,Z1826⟩,⟨Z2663,Z7161,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z321 71),(R Z4111 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,(R Z5248 u100 100),Z1197,Z1197⟩,⟨(R u71 Z2022 71),Z6710,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 Z2883 64),(R Z7454 u80 80),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4439,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1391,(R Z5443 u100 100),Z1391,Z1391⟩,⟨Z2242,Z6818,Z2242,Z2242⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7751,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4716,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,(R Z5644 u120 120),Z1614,Z1614⟩,⟨(R u127 Z2443 127),Z6924,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1074,(R (R Z5117 u20 20) u84 84),Z1074,Z1074⟩,⟨Z1895,Z6014,Z1895,Z1895⟩,⟨Z2694,Z7225,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4170 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),(R Z5310 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2119 121),(R Z6733 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),Z7518,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4498 u100 100),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u76 Z1439 76),(R Z5503 u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2295,Z6845,Z2295,Z2295⟩,⟨Z3352,Z7806,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),Z4950,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5672 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6957,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R Z5009 u120 120),Z897,Z897⟩,⟨Z1756,Z5741,Z1756,Z1756⟩,⟨Z2612,Z7013,Z2612,Z2612⟩⟩,⟨⟨Z265,Z3824,Z265,Z265⟩,⟨Z1121,(R (R Z5151 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u104 Z1951 104),(R Z6318 u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2764,(R Z7305 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z430 65),Z4254,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,Z5368,Z1338,Z1338⟩,⟨Z2183,Z6776,Z2183,Z2183⟩,⟨(R u121 Z3047 121),Z7610,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z647,Z4575,Z647,Z647⟩,⟨Z1554,Z5575,Z1554,Z1554⟩,⟨(R Z2347 u125 125),Z6878,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3422⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨Z943,(R (R Z5064 u20 20) u84 84),Z943,Z943⟩,⟨Z1789,Z5794,Z1789,Z1789⟩,⟨Z2648,(R Z7079 u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z304 7),Z3866,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z6526,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2847 u63 63),(R Z7413 u80 80),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4360 u120 120),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1376,Z5410,Z1376,Z1376⟩,⟨Z2226,Z6799,Z2226,Z2226⟩,⟨Z3121,Z7705,Z3121,Z3121⟩⟩,⟨⟨(R Z703 u94 94),Z4644,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u127 Z1589 127),Z5609,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2427 u63 63),Z6897,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R (R Z5096 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1833,Z5954,Z1833,Z1833⟩,⟨Z2667,Z7172,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4124 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,Z5266,Z1210,Z1210⟩,⟨(R (R u104 (R Z2079 u100 100) 104) u120 120),(R Z6716 u80 80),(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120)⟩,⟨(R (R Z2901 u40 40) u54 54),(R Z7465 u80 80),(R (R Z2901 u40 40) u54 54),(R (R Z2901 u40 40) u54 54)⟩⟩,⟨⟨Z535,(R Z4459 u120 120),Z535,Z535⟩,⟨Z1395,(R Z5461 u120 120),Z1395,Z1395⟩,⟨Z2256,Z6823,Z2256,Z2256⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7768,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4905 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,(R Z5650 u120 120),Z1637,Z1637⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z6932 u80 80),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3525⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3780,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1079,(R (R Z5123 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1902,Z6046,Z1902,Z1902⟩,⟨(R (R Z2716 u84 84) u100 100),Z7250,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z5319,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z6745,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z7544,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4506 u100 100),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1461,(R Z5518 u120 120),Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),Z6850,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3359,Z7814,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),Z4957,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5682 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2563,Z6968,Z2563,Z2563⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,(R Z5026 u120 120),Z910,Z910⟩,⟨(R Z1760 u100 100),(R Z5750 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2623,Z7045,Z2623,Z2623⟩⟩,⟨⟨Z270,Z3833,Z270,Z270⟩,⟨(R Z1127 u94 94),(R (R (R Z5162 u20 20) u84 84) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1955,Z6370,Z1955,Z1955⟩,⟨(R Z2770 u125 125),Z7343,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z459,Z4275,Z459,Z459⟩,⟨Z1346,Z5377,Z1346,Z1346⟩,⟨Z2188,(R Z6782 u80 80),Z2188,Z2188⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7639,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z652,Z4599,Z652,Z652⟩,⟨(R Z1576 u63 63),(R Z5587 u100 100),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u126 Z2384 126),Z6884,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5070 u20 20) u84 84) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1813 u100 100),(R Z5811 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2655,Z7145,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z312 7),Z3898,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),(R Z5219 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6602,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z2851 u63 63),(R Z7427 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z493,Z4403,Z493,Z493⟩,⟨Z1381,(R Z5428 u120 120),Z1381,Z1381⟩,⟨Z2233,Z6807,Z2233,Z2233⟩,⟨(R u126 Z3207 126),Z7710,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4695,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1594 127),Z5617,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u112 Z2431 112),Z6901,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1058,(R (R Z5100 u20 20) u84 84),Z1058,Z1058⟩,⟨(R Z1843 u40 40),Z5974,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2672,Z7181,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4136 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5282 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),Z6720,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),(R Z7485 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4470 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1419 u12 12) u20 20),Z5476,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u76 Z2272 76),Z6830,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3319,Z7774,Z3319,Z3319⟩⟩,⟨⟨Z761,(R (R Z4915 u20 20) u84 84),Z761,Z761⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5658 u100 100),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),(R Z6938 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3533⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3789,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5128 u20 20) u84 84) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1911,Z6114,Z1911,Z1911⟩,⟨Z2735,Z7268,Z2735,Z2735⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4184 u20 20) u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1280 121),(R Z5340 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,Z6754,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7588,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z615,Z4515,Z615,Z615⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5524 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z6857,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3376,Z7821,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z849 65),Z4977,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1713,(R (R Z5695 u100 100) u120 120),Z1713,Z1713⟩,⟨(R (R Z2582 u54 54) u58 58),Z6978,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3585⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34124 ok34124)
