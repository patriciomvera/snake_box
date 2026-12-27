import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s21507 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 9150611993433217990732) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15369674949) (lf 136905372803241) (lf 125355869569124)) (node (node (lf 1237015) (lf 936853185225162760) (lf 1237015) (lf 1237015)) (lf 1712209) (lf 974935) (lf 1008908582387449896)) (node (node (lf 1351717) (lf 107764891648068) (lf 1351717) (lf 1351717)) (lf 66526963769429) (lf 3506533) (lf 1053959972092461142)) (node (lf 16040583343) (lf 7181475939) (lf 1116987275789402136) (lf 1053965470187470944))) (node (node (node (lf 11342651529) (lf 8486511197877514797142) (lf 11342651529) (lf 11342651529)) (lf 7047159879) (lf 130857655943338) (lf 102266796474422)) (node (node (lf 119307817394327) (lf 8191327221019652587528) (lf 119307817394327) (lf 119307817394327)) (lf 6107603027) (lf 210014640652382) (lf 8486511172588747358248)) (node (node (lf 100067236446375) (lf 999907981678854214) (lf 100067236446375) (lf 100067236446375)) (lf 136903762026649) (lf 3506545) (lf 981884786405228598)) (node (lf 12148162724) (lf 125909249589412) (lf 7896026202248525037592) (lf 1008908583326974006))) (node (node (node (lf 1302673) (lf 9150666049822886068324) (lf 1302673) (lf 1302673)) (lf 58829979623499) (lf 1080995317913600174) (lf 98967590600744)) (node (node (lf 102265185861787) (lf 972881983183716374) (lf 102265185861787) (lf 102265185861787)) (lf 52232775721031) (lf 3277107) (lf 125356406571108)) (node (node (lf 128104984289417) (lf 8191327255104513048646) (lf 128104984289417) (lf 128104984289417)) (lf 122060489179290) (lf 3441023) (lf 954875283268862028)) (node (lf 450585) (lf 9076870068535266394278) (lf 8855392002071987912728) (lf 9150539923744552026166))) (node (node (node (lf 14027071633) (lf 891800696276959240) (lf 14027071633) (lf 14027071633)) (lf 936861435992506508) (lf 974931) (lf 1053941280126353448)) (node (node (lf 12819095707) (lf 1071975469308297304) (lf 12819095707) (lf 12819095707)) (lf 9076798002144061571222) (lf 3490135) (lf 116560716202068)) (node (lf 97318390292621) (lf 1008928926440472734) (lf 7895963151853741735960) (lf 1117009267901005908)) (node (lf 105015911309471) (lf 7584161893) (lf 98967322066984) (lf 9150611981338590085174)))) (node (node (node (node (lf 1613961) (lf 8412679184486756958292) (lf 1613961) (lf 1613961)) (lf 98531217821735768159698950) (lf 1117024664621465768) (lf 100067639001142)) (node (node (lf 117658348617879) (lf 7674728314962298044424) (lf 117658348617879) (lf 117658348617879)) (lf 7584096337) (lf 16712130791) (lf 9150503887250951602216)) (node (node (lf 12148088997) (lf 972885283463430212) (lf 12148088997) (lf 12148088997)) (lf 66526426865689) (lf 3457383) (lf 1080983768879988826)) (node (lf 132503030833321) (lf 15772475619) (lf 954862087250280472) (lf 1053967669210726500))) (node (node (node (lf 614411) (lf 8855464093750886432854) (lf 614411) (lf 614411)) (lf 7047094341) (lf 62129856929895) (lf 1026920781068402742)) (node (node (lf 119307817394313) (lf 972881982512627724) (lf 119307817394313) (lf 119307817394313)) (lf 14698602707) (lf 2040049) (lf 9150611973642008690728)) (node (node (lf 1384489) (lf 999917877283504216) (lf 1384489) (lf 1384489)) (lf 1117012018962530456) (lf 3252619) (lf 1053942380443287606)) (node (lf 1499191) (lf 108203214782563847118798918) (lf 8486322012608304431128) (lf 1116994974384062518))) (node (node (node (lf 1695903) (lf 855765302187819016) (lf 1695903) (lf 1695903)) (lf 129207314784459) (lf 1657386792662138960) (lf 1035922483570327592)) (node (node (lf 88521223397517) (lf 7674737329858134196246) (lf 88521223397517) (lf 88521223397517)) (lf 103367511432038939215151174) (lf 3424585) (lf 136351522848888)) (node (node (lf 1044928033423917192) (lf 8781695123058330501190) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 53332690034775) (lf 112162266251275) (lf 1026932877306921036)) (node (lf 991273) (lf 9076870067985174806694) (lf 8412679151501408124952) (lf 8634040096878999814198))) (node (node (node (lf 1220629) (lf 7674584199774221926408) (lf 1220629) (lf 1220629)) (lf 5302214727) (lf 2023635) (lf 7527091329569755938856)) (node (node (lf 14966841503) (lf 8191102056431446442020) (lf 14966841503) (lf 14966841503)) (lf 1777753) (lf 3473755) (lf 954875282731991116)) (node (lf 96768634470540) (lf 193520556818520) (lf 8855193843688383250456) (lf 1035945574119817302)) (node (lf 105015575691422) (lf 7047258153) (lf 954855490448949288) (lf 954875283671515212)))) (node (node (node (node (lf 1351829) (lf 9150593983432754987092) (lf 1351829) (lf 1351829)) (lf 126458200178887) (lf 1630363545428901930) (lf 117659825045590)) (node (node (lf 1677910037) (lf 7969885227341442498568) (lf 1677910037) (lf 1677910037)) (lf 123709085556881) (lf 16577781943) (lf 8855392010868080934952)) (node (node (lf 125906229502117) (lf 999917876343980120) (lf 125906229502117) (lf 125906229502117)) (lf 8120901657) (lf 3457387) (lf 1053967668673855588)) (node (lf 1080961229026328720) (lf 1603338648727339044) (lf 1026919681288339480) (lf 1080990366486626406))) (node (node (node (lf 13758505101) (lf 8855446081551400173658) (lf 13758505101) (lf 13758505101)) (lf 7046995977) (lf 132507192090855) (lf 116560716070996)) (node (node (lf 972861642219094152) (lf 855766402504769556) (lf 972861642219094152) (lf 972861642219094152)) (lf 1531270608053633044) (lf 3260675) (lf 9150666016837537234984)) (node (node (lf 7046766601) (lf 8560181070686570725444) (lf 7046766601) (lf 7046766601)) (lf 1558297154224275530) (lf 3449251) (lf 117660227895382)) (node (lf 135802505322647) (lf 128108608643239) (lf 1035930179077980184) (lf 8633995060882726027318))) (node (node (node (lf 5435957257) (lf 7231799291609604079624) (lf 5435957257) (lf 5435957257)) (lf 128657491853515) (lf 202317723664464) (lf 102266662354984)) (node (node (lf 87971467575436) (lf 108864403144774) (lf 87971467575436) (lf 87971467575436)) (lf 122610110881991) (lf 3457357) (lf 963870387358842934)) (node (node (lf 102816082665643) (lf 8781650092559614853200) (lf 102816082665643) (lf 102816082665643)) (lf 123710025195735) (lf 819740904289386520) (lf 1117004869854494796)) (node (lf 105015911276715) (lf 7047274597) (lf 8412724187497681911832) (lf 8412697182392592056374))) (node (node (node (lf 117108525703317) (lf 7674593206973476683784) (lf 117108525703317) (lf 117108525703317)) (lf 16040730831) (lf 1728691) (lf 8264961092519480180776)) (node (node (lf 123705863938201) (lf 882809991709884454) (lf 123705863938201) (lf 123705863938201)) (lf 48934106603545) (lf 3440993) (lf 963886880033259604)) (node (lf 11879702695) (lf 15101321425) (lf 918828892184739864) (lf 1008926175378800730)) (node (lf 55531042021443) (lf 132506789404901) (lf 1080956280015552552) (lf 1035945574522470486)))) (node (node (node (node (lf 73735) (lf 8855473099850629562452) (lf 73735) (lf 73735)) (lf 4765294601) (lf 131407411765419) (lf 126455918067814)) (node (node (lf 5972893705) (lf 7969930263337716285448) (lf 5972893705) (lf 5972893705)) (lf 1080987069898670224) (lf 1693419988264484952) (lf 9150548923247225389096)) (node (node (lf 56628540153895) (lf 936856487383924804) (lf 56628540153895) (lf 56628540153895)) (lf 123709622509721) (lf 3408241) (lf 102266796671030)) (node (lf 1378131176212152338) (lf 128108474179749) (lf 1116991673835913240) (lf 1117024661063794800))) (node (node (node (lf 11611119757) (lf 8634112179761805312100) (lf 11611119757) (lf 11611119757)) (lf 7047159817) (lf 131407411994831) (lf 1117009266290393172)) (node (node (lf 102815008792731) (lf 104464343285782) (lf 102815008792731) (lf 102815008792731)) (lf 972894631594852500) (lf 3227913) (lf 116560313548884)) (node (node (lf 128104447402121) (lf 7969930297422576746566) (lf 128104447402121) (lf 128104447402121)) (lf 122610245001371) (lf 3416479) (lf 126456320917606)) (node (lf 1107986125593821334) (lf 128108608413863) (lf 8855355973274968883224) (lf 8412670160794827784246))) (node (node (node (lf 10805715081) (lf 738678308946083848) (lf 10805715081) (lf 10805715081)) (lf 114912724082829) (lf 16175145137) (lf 981883686088294440)) (node (node (lf 10805829783) (lf 1044942876427747396) (lf 10805829783) (lf 10805829783)) (lf 135804250415255) (lf 3424597) (lf 1035927981396901942)) (node (node (lf 102266259734699) (lf 8781695132953935151192) (lf 102266259734699) (lf 102266259734699)) (lf 122610245099679) (lf 774711505085333528) (lf 1026937275353432148)) (node (lf 104466155454618) (lf 8121032807) (lf 9150593950447406153752) (lf 8855446061760190873654))) (node (node (node (lf 12147990677) (lf 936845488643768328) (lf 12147990677) (lf 12147990677)) (lf 14966972615) (lf 8121147495) (lf 9150404808059149271080)) (node (node (lf 1008894837821505680) (lf 8560181054193896308774) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8120901719) (lf 3375461) (lf 1053958872580833364)) (node (lf 12819226795) (lf 15101206689) (lf 1008900884732313624) (lf 1080983769416859738)) (node (lf 55531042086981) (lf 136904835915945) (lf 12483657884) (lf 9150539935839179931724))))) (node (node (node (node (node (lf 1155209) (lf 8855473095452583051340) (lf 1155209) (lf 1155209)) (lf 125358554316997) (lf 1117024664621465828) (lf 126455381196902)) (node (node (lf 100615985504407) (lf 972881982244192264) (lf 100615985504407) (lf 100615985504407)) (lf 6510223437) (lf 974903) (lf 1080966176425508904)) (node (node (lf 99517413531813) (lf 118760007925848) (lf 99517413531813) (lf 99517413531813)) (lf 53332287332377) (lf 3359079) (lf 1080981569856733270)) (node (lf 97318524526761) (lf 7181492323) (lf 819754098428919832) (lf 1080987067951743072))) (node (node (node (lf 92919001391241) (lf 8634085150467459645526) (lf 92919001391241) (lf 92919001391241)) (lf 5973270537) (lf 129207784521898) (lf 918834390011314230)) (node (node (lf 119307280507017) (lf 8560262102494514708488) (lf 119307280507017) (lf 119307280507017)) (lf 6107619411) (lf 25636552814) (lf 8855446054063609479208)) (node (node (lf 126455515512999) (lf 1071965575716913222) (lf 126455515512999) (lf 126455515512999)) (lf 136904298930329) (lf 3359091) (lf 1008906384169500726)) (node (lf 12148162708) (lf 127558718357668) (lf 8043600154838469885976) (lf 1026922981836488758))) (node (node (node (lf 1433745) (lf 9150639029324633423974) (lf 1433745) (lf 1433745)) (lf 99740291233317385788735498) (lf 1080995317645164718) (lf 954857690277511208)) (node (node (lf 119857371906203) (lf 999903580947988502) (lf 119857371906203) (lf 119857371906203)) (lf 52232775720983) (lf 3277113) (lf 126455918198886)) (node (node (lf 792726454291169416) (lf 8560262136579375169606) (lf 792726454291169416) (lf 792726454291169416)) (lf 120410617757850) (lf 3473791) (lf 963882482523619404)) (node (lf 991287) (lf 8781695141208057757862) (lf 9150539907251877609496) (lf 8265105215404137693238))) (node (node (node (lf 14027202705) (lf 936836692550746120) (lf 14027202705) (lf 14027202705)) (lf 114362968260748) (lf 811091) (lf 1080962877890625576)) (node (node (lf 14966579355) (lf 1071984265401319528) (lf 14966579355) (lf 14966579355)) (lf 9076770979996205891734) (lf 3359067) (lf 125356809224292)) (node (lf 97318390243469) (lf 1843297) (lf 8264898033328603856920) (lf 981902378591273046)) (node (lf 105015844192430) (lf 62129454227497) (lf 819747501627588648) (lf 8634112154473037873206)))) (node (node (node (node (lf 1220749) (lf 8634040113371674230868) (lf 1220749) (lf 1220749)) (lf 14362984647) (lf 1117024664621449384) (lf 12483723420)) (node (node (lf 117659959230615) (lf 7969876220142187741192) (lf 117659959230615) (lf 117659959230615)) (lf 123709085573325) (lf 16712130775) (lf 7896161319033439420456)) (node (node (lf 125906229469349) (lf 936857585956028486) (lf 125906229469349) (lf 125906229469349)) (lf 8120967257) (lf 3359083) (lf 1117012565899018330)) (node (lf 132503030833297) (lf 1876069) (lf 963869286505037848) (lf 1080989266974998628))) (node (node (node (lf 1155085) (lf 8855473100950141190230) (lf 1155085) (lf 1155085)) (lf 5436383241) (lf 7584211051) (lf 1053942378832674870)) (node (node (lf 720660063086346376) (lf 1044939576550686732) (lf 720660063086346376) (lf 720660063086346376)) (lf 1744981) (lf 2040033) (lf 8855473075661373751336)) (node (node (lf 2751782949) (lf 1044953873557291096) (lf 2751782949) (lf 2751782949)) (lf 1117015867454570648) (lf 3375481) (lf 1080963978207559734)) (node (lf 3691307031) (lf 108203214782563847118798886) (lf 8633895965198249279512) (lf 7822338321638029361206))) (node (node (node (lf 1695919) (lf 7969660047360073564168) (lf 1695919) (lf 1695919)) (lf 129207314800843) (lf 202317723713640) (lf 1080958479844114472)) (node (node (lf 86322065875085) (lf 747687708834709540) (lf 86322065875085) (lf 86322065875085)) (lf 103367511432038939215151126) (lf 3490121) (lf 102266796605494)) (node (node (lf 1044931881915957384) (lf 8191327260602071187536) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 6510338139) (lf 756690509506084888) (lf 1035940076561678412)) (node (lf 991257) (lf 1908841) (lf 9150548914451132366872) (lf 8855401025763917086774))) (node (node (node (lf 151734215417874) (lf 8191093033839028895752) (lf 151734215417874) (lf 151734215417874)) (lf 14027448523) (lf 2023603) (lf 7822239234749645635624)) (node (node (lf 88521357631641) (lf 7969930278730879074340) (lf 88521357631641) (lf 88521357631641)) (lf 53332287348821) (lf 3490139) (lf 963882481986748492)) (node (lf 95119165653132) (lf 193520556818512) (lf 9150341748868272947224) (lf 1053959972629332054)) (node (lf 860289795624386718) (lf 8121098345) (lf 963862689703706664) (lf 963882482926272588)))) (node (node (node (node (lf 1613973) (lf 8855464092651374805076) (lf 1613973) (lf 1613973)) (lf 5436399685) (lf 1630361895557480490) (lf 119858848301146)) (node (node (lf 1677910025) (lf 8191246156226359771144) (lf 1677910025) (lf 1677910025)) (lf 132505178579089) (lf 16577650871) (lf 8265105207707556298792)) (node (node (lf 15369347237) (lf 1071975470382039128) (lf 15369347237) (lf 15369347237)) (lf 123709622509781) (lf 3506539) (lf 1117018063457157220)) (node (lf 1080961229026295952) (lf 13134550210374361710628) (lf 1035926880543096856) (lf 1117019163505655910))) (node (node (node (lf 95118293082253) (lf 8855464099248444571744) (lf 95118293082253) (lf 95118293082253)) (lf 7047159889) (lf 132507192090831) (lf 125356809093220)) (node (node (lf 972865490711134344) (lf 104464343269396) (lf 972865490711134344) (lf 972865490711134344)) (lf 1531272257522401300) (lf 3482023) (lf 100067639132214)) (node (node (lf 97318121824421) (lf 7969930296323065118788) (lf 97318121824421) (lf 97318121824421)) (lf 1558297154224275482) (lf 3473785) (lf 119859251150938)) (node (lf 855784546461073558) (lf 131407277777095) (lf 7822338305145354944536) (lf 7896161326730020814902))) (node (node (node (lf 10805715085) (lf 7674521149379438624776) (lf 10805715085) (lf 10805715085)) (lf 128657491869899) (lf 16175194345) (lf 918833291304992808)) (node (node (lf 86321998758028) (lf 114361961283664) (lf 86321998758028) (lf 86321998758028)) (lf 122610110881943) (lf 3490125) (lf 981884785868357686)) (node (node (lf 129204361732267) (lf 8781695128555888640080) (lf 129204361732267) (lf 129204361732267)) (lf 123710025162959) (lf 102265051611160) (lf 963886880570130516)) (node (lf 105015911276699) (lf 66528037642343) (lf 8486511163792654336024) (lf 8855419040162426601526))) (node (node (node (lf 12147957909) (lf 8191102041038283653128) (lf 12147957909) (lf 12147957909)) (lf 13893198023) (lf 135255098540210) (lf 8412535045109425029160)) (node (node (lf 123705863938193) (lf 891817190964641830) (lf 123705863938193) (lf 123705863938193)) (lf 6510288983) (lf 3473761) (lf 981901278542774356)) (node (lf 12819243183) (lf 123710025113761) (lf 954857689203769368) (lf 1026940573888315482)) (node (lf 5704884293) (lf 136904835916005) (lf 1116985077034582056) (lf 1035951072080609376)))) (node (node (node (node (lf 581639) (lf 8855491114249139077204) (lf 581639) (lf 581639)) (lf 5973352519) (lf 129207851638955) (lf 128654941323370)) (node (node (lf 88520954929301) (lf 8191291192222633558024) (lf 88520954929301) (lf 88520954929301)) (lf 1080987069898653840) (lf 16712130777) (lf 8412697174696010661928)) (node (node (lf 100617059377319) (lf 972885284402954308) (lf 100617059377319) (lf 100617059377319)) (lf 136903762043033) (lf 3441009) (lf 918834391621926966)) (node (lf 12282405043) (lf 127558718603460) (lf 837769596450029592) (lf 918836590779400246))) (node (node (node (lf 13758603405) (lf 8855473108646722584676) (lf 13758603405) (lf 13758603405)) (lf 12101532535098593296452) (lf 131407411994799) (lf 1026943870812586080)) (node (node (lf 120407194837147) (lf 972865490509299734) (lf 120407194837147) (lf 120407194837147)) (lf 117112082825364) (lf 3260681) (lf 117659825176662)) (node (node (lf 97318121808009) (lf 8191291226307494019142) (lf 97318121808009) (lf 97318121808009)) (lf 120410684874907) (lf 3359103) (lf 128655344173162)) (node (lf 1107989974220062870) (lf 127008828350631) (lf 7896161310237346398232) (lf 8486457137089800208438))) (node (node (node (lf 11879456905) (lf 747685508200841224) (lf 11879456905) (lf 11879456905)) (lf 112713566560397) (lf 16174948529) (lf 1008905283852566568)) (node (node (lf 12819112095) (lf 972886381901316166) (lf 12819112095) (lf 12819112095)) (lf 122609976533143) (lf 3473749) (lf 1053942379906416694)) (node (lf 128654538801323) (lf 1008928926708973774) (lf 810740302104297496) (lf 1035944474608189524)) (node (lf 104466155389082) (lf 66527500754985) (lf 8855464059666025971736) (lf 8486529194683838267446))) (node (node (node (lf 14295474325) (lf 972874285662797832) (lf 14295474325) (lf 14295474325)) (lf 16040714439) (lf 8121147479) (lf 954865386858905640)) (node (node (lf 1008894837821472912) (lf 8560226090190170095654) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 5973401625) (lf 3391845) (lf 1080980470345105492)) (node (lf 16040452267) (lf 1013431976446263456) (lf 1026915283241828376) (lf 1117012566435889242)) (node (lf 125908377247941) (lf 136905372803301) (lf 112161730035788) (lf 8265105227498765598796))))) (node (node (node (node (node (lf 1220745) (lf 9150666036628746534988) (lf 1220745) (lf 1220745)) (lf 1630279) (lf 1080992019110461608) (lf 128654404452458)) (node (node (lf 118209782161559) (lf 1044939576282251272) (lf 118209782161559) (lf 118209782161559)) (lf 7583965261) (lf 7986798679) (lf 1116994973444538408)) (node (node (lf 11611218085) (lf 891820490170613828) (lf 11611218085) (lf 11611218085)) (lf 8120901717) (lf 3408231) (lf 1026940573351444570)) (node (lf 132503030849709) (lf 15504023779) (lf 102266662223896) (lf 1117015864970772576))) (node (node (node (lf 92369178460297) (lf 8855446079352376918102) (lf 92369178460297) (lf 92369178460297)) (lf 7047012361) (lf 1071985919098699946) (lf 954863187030343734)) (node (node (lf 119307817394325) (lf 8781695088973470040072) (lf 119307817394325) (lf 119307817394325)) (lf 14430150867) (lf 25636552798) (lf 8486529186987256873000)) (node (node (lf 126456052383911) (lf 972891881472720976) (lf 126456052383911) (lf 126456052383911)) (lf 1117015867454570708) (lf 3391859) (lf 1026920782679015478)) (node (lf 99517749035156) (lf 1892455) (lf 8264961083723387158552) (lf 1035930181091246134))) (node (node (node (lf 1695889) (lf 9150666050922397696102) (lf 1695889) (lf 1695889)) (lf 120410416455883) (lf 1076488969238724782) (lf 981879288041783336)) (node (node (lf 119859250970779) (lf 7305793441184017317910) (lf 119859250970779) (lf 119859250970779)) (lf 48934106488855) (lf 3211591) (lf 128654941454442)) (node (node (lf 1044931881915957412) (lf 8781623065464292442182) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 999919527894007962) (lf 3506559) (lf 981896881033134156)) (node (lf 8120623129) (lf 9076843046387410583718) (lf 8043744270026546003992) (lf 8412679167994082541622))) (node (node (node (lf 1543675923) (lf 972865489569775624) (lf 1543675923) (lf 1543675923)) (lf 112713499443340) (lf 1666396739890462770) (lf 1116991674909655080)) (node (node (lf 12819095703) (lf 792724804888477732) (lf 12819095703) (lf 12819095703)) (lf 9076798002144061472918) (lf 3391835) (lf 126456320852070)) (node (lf 792728653582860428) (lf 53332690018385) (lf 8412471985918548705304) (lf 1008923976355545174)) (node (lf 105015844192414) (lf 8121032805) (lf 102265856950312) (lf 9150620988537844842550)))) (node (node (node (node (lf 1351821) (lf 9150548947436481200212) (lf 1351821) (lf 1351821)) (lf 15436726471) (lf 1630363545429098570) (lf 112162266906700)) (node (node (lf 117659959279767) (lf 8560172030501967134728) (lf 117659959279767) (lf 117659959279767)) (lf 132505178595533) (lf 16712130743) (lf 8265096200508301541416)) (node (node (lf 15369314469) (lf 972886382975057990) (lf 15369314469) (lf 15369314469)) (lf 6510288921) (lf 3391851) (lf 1026943871886327904)) (node (lf 132503030800529) (lf 55531981545509) (lf 981883685014552600) (lf 1117018063994028132))) (node (node (node (lf 147335631970314) (lf 9150621006130030886998) (lf 147335631970314) (lf 147335631970314)) (lf 7047159877) (lf 7584211047) (lf 1116992773615976502)) (node (node (lf 7969714099905612644488) (lf 8560172032700990390284) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531272257522516036) (lf 1974497) (lf 9150620980841263448104)) (node (node (lf 2751782921) (lf 7674737355146901635140) (lf 2751782921) (lf 2751782921)) (lf 1117015867454554264) (lf 3408249) (lf 1116992775226589238)) (node (lf 105015642841239) (lf 108203214782563847118569510) (lf 8855256894083166552088) (lf 7896125297933001785398))) (node (node (node (lf 113261375897744) (lf 720658412878348296) (lf 113261375897744) (lf 113261375897744)) (lf 119860593524939) (lf 202317723713616) (lf 1116987276863143976)) (node (node (lf 88521223348365) (lf 104464746020902) (lf 88521223348365) (lf 88521223348365)) (lf 119311441748167) (lf 3195211) (lf 918834391085056054)) (node (node (lf 1044931881915941000) (lf 8560262142076933308496) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 6510338135) (lf 94568470216728) (lf 1053954475071193164)) (node (lf 8120508441) (lf 62129454243941) (lf 8265123213309972791320) (lf 9150548930943806783542))) (node (node (node (lf 10537345173) (lf 792724803009429512) (lf 10537345173) (lf 10537345173)) (lf 14027448519) (lf 1859795) (lf 7896026211044618059816)) (node (node (lf 123705863954589) (lf 8781623046772594769956) (lf 123705863954589) (lf 123705863954589)) (lf 5973401685) (lf 3375457) (lf 1026932876770050124)) (node (lf 96768634421388) (lf 193520556769360) (lf 98967590469656) (lf 1080981570393604182)) (node (lf 5033746499) (lf 7584161833) (lf 981877088213221416) (lf 1035944475010842708)))) (node (node (node (node (lf 1613989) (lf 9150611997831264501844) (lf 1613989) (lf 1613989)) (lf 5973270597) (lf 13355938164155175485482) (lf 123157383184480)) (node (node (lf 5972893719) (lf 8560181037701221892104) (lf 5972893719) (lf 5972893719)) (lf 1080987069898670284) (lf 2039929) (lf 8486466136592473571368)) (node (node (lf 15369412773) (lf 1044957171152650334) (lf 15369412773) (lf 15369412773)) (lf 136903762043093) (lf 3285391) (lf 1117021361992040554)) (node (lf 1080961228892078224) (lf 1603338648727093284) (lf 1053941279052611608) (lf 1080992565509881962))) (node (node (node (lf 112710479126669) (lf 8855473106447699329120) (lf 112710479126669) (lf 112710479126669)) (lf 5973352457) (lf 132507192090799) (lf 126456320720998)) (node (node (lf 972865490711117960) (lf 855775198597922836) (lf 972865490711117960) (lf 972865490711117960)) (lf 118761551708356) (lf 3514795) (lf 12483723436)) (node (node (lf 128104447402149) (lf 8560226106682844512324) (lf 128104447402149) (lf 128104447402149)) (lf 1558297154224209946) (lf 3506553) (lf 123157786034272)) (node (lf 1107989974220161190) (lf 131407277777063) (lf 8265060162915189489688) (lf 8043735279319965663286))) (node (node (node (lf 11879456909) (lf 7969669054559328321544) (lf 11879456909) (lf 11879456909)) (lf 1495239061920104516) (lf 132507191877809) (lf 954862088324022312)) (node (node (lf 87971467526284) (lf 118760007794776) (lf 87971467526284) (lf 87971467526284)) (lf 135804250415303) (lf 3375445) (lf 1008906383632629814)) (node (node (lf 129205167038635) (lf 8560289168072744091736) (lf 129205167038635) (lf 129205167038635)) (lf 123710025162911) (lf 954848893110747160) (lf 981901279079645268)) (node (lf 105015911211163) (lf 7584161895) (lf 8634085116382599184408) (lf 9150566945342316298294))) (node (node (node (lf 14295441557) (lf 882802293115224072) (lf 14295441557) (lf 14295441557)) (lf 14966972619) (lf 2023543) (lf 8633895973994342301736)) (node (node (lf 725166411895472272) (lf 972881984257458214) (lf 725166411895472272) (lf 725166411895472272)) (lf 66526963769431) (lf 3490145) (lf 1026937274816561236)) (node (lf 16040468655) (lf 15101272273) (lf 963864888458526744) (lf 1035947773143072858)) (node (lf 6778626117) (lf 128108608659625) (lf 12081004700) (lf 1035953271103864932)))) (node (node (node (node (lf 2751668233) (lf 8486484176279750525014) (lf 2751668233) (lf 2751668233)) (lf 7047094343) (lf 130857656139978) (lf 131953476206704)) (node (node (lf 119307280507029) (lf 8560226073697495678984) (lf 119307280507029) (lf 119307280507029)) (lf 1728595) (lf 16712016089) (lf 8855419032465845207080)) (node (node (lf 127005338443943) (lf 936857586895552582) (lf 127005338443943) (lf 127005338443943)) (lf 136904298930389) (lf 3457393) (lf 954863188640956470)) (node (lf 12550840499) (lf 127558718603428) (lf 7527091320773662916632) (lf 954865387798429750))) (node (node (node (lf 13758734477) (lf 9150621013826612281444) (lf 13758734477) (lf 13758734477)) (lf 12101532535098593280008) (lf 1080995317913796814) (lf 1035953269090599012)) (node (node (lf 120409073885339) (lf 999887088273571862) (lf 120409073885339) (lf 120409073885339)) (lf 118761551593620) (lf 3244301) (lf 119858848432218)) (node (node (lf 128104984289445) (lf 8560226107782356140102) (lf 128104984289445) (lf 128104984289445)) (lf 122060489244874) (lf 3383707) (lf 131953879056496)) (node (lf 9076653868811560468630) (lf 131407143297191) (lf 8265096191712208519192) (lf 8634031089679745056822))) (node (node (node (lf 14026940553) (lf 104464343171080) (lf 14026940553) (lf 14026940553)) (lf 114912724033677) (lf 1085498367650955440) (lf 1026919682362081320)) (node (node (lf 14966595743) (lf 999917875270238296) (lf 14966595743) (lf 14966595743)) (lf 9076798002144061571270) (lf 3490133) (lf 1080963977670688822)) (node (lf 128655344124075) (lf 1008928926708973726) (lf 6715371531134182948888) (lf 1053958873117704276)) (node (lf 102816283967642) (lf 7047274537) (lf 9150611964845915668504) (lf 8634103147273783115830))) (node (node (node (lf 117110136348821) (lf 882809989696618504) (lf 117110136348821) (lf 117110136348821)) (lf 16040845519) (lf 8121147447) (lf 963872586113663016)) (node (node (lf 1008894837687255184) (lf 8560262118987189125158) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 66526426882073) (lf 3424613) (lf 1117009267364134996)) (node (lf 12819226791) (lf 1859683) (lf 1053936881006100504) (lf 1026943872423198816)) (node (lf 14295867589) (lf 132506789388457) (lf 116559776546900) (lf 8412724216084984234060))))) (node (node (node (node (node (lf 1351817) (lf 8265105231896812109908) (lf 1351817) (lf 1351817)) (lf 6912925767) (lf 1117020816129425576) (lf 131952939335792)) (node (node (lf 100066162573463) (lf 7305793433487435923464) (lf 100066162573463) (lf 100066162573463)) (lf 62128917192781) (lf 7986667575) (lf 8265060171711282511912)) (node (node (lf 125905692598437) (lf 936856486444400708) (lf 125905692598437) (lf 125905692598437)) (lf 5973385241) (lf 3424615) (lf 1053962171115716698)) (node (lf 97318390276241) (lf 15772459235) (lf 918833290231250968) (lf 1035953270701211748))) (node (node (node (lf 106507) (lf 9150593984532266614870) (lf 106507) (lf 106507)) (lf 5973352517) (lf 1957999) (lf 1008906382558887990)) (node (node (lf 119307280490633) (lf 855775198061051916) (lf 119307280490633) (lf 119307280490633)) (lf 14698586323) (lf 25636487262) (lf 8855464068462118993960)) (node (node (lf 126456052433063) (lf 1044949475510779984) (lf 126456052433063) (lf 126456052433063)) (lf 1008925627905638552) (lf 3424627) (lf 1035927981933772854)) (node (lf 12148048020) (lf 61029808136231) (lf 8412535036313332006936) (lf 1080966177365033014))) (node (node (node (lf 1433759) (lf 9150666053121420951658) (lf 1433759) (lf 1433759)) (lf 129206509478091) (lf 1974385) (lf 1008900885806055464)) (node (node (lf 88521223397525) (lf 7674728322658879438870) (lf 88521223397525) (lf 88521223397525)) (lf 52232641372183) (lf 3408201) (lf 131953476337776)) (node (node (lf 8560081976655523119240) (lf 8781650087062056714310) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1826911) (lf 112162266251271) (lf 1008918478797406284)) (node (lf 335897) (lf 9076870068535266164902) (lf 8265105198911463276568) (lf 8486466144289054965814))) (node (node (node (lf 3422724115) (lf 792723703497785352) (lf 3422724115) (lf 3422724115)) (lf 114362968211596) (lf 2023651) (lf 837769597523771432)) (node (node (lf 14966579351) (lf 7674593222366639472676) (lf 14966579351) (lf 14966579351)) (lf 9076798001593970114710) (lf 3440987) (lf 128655344107626)) (node (lf 96768634470564) (lf 1585320401457315920) (lf 8486258962213521129496) (lf 1026938374865059926)) (node (lf 105015844126878) (lf 66527500738601) (lf 918826693429919784) (lf 8855491097756464660534)))) (node (node (node (node (lf 1613965) (lf 8634085149367948017748) (lf 1613965) (lf 1613965)) (lf 15436792007) (lf 1630363545429098538) (lf 116560313417812)) (node (node (lf 1253401) (lf 7674737322161552801800) (lf 1253401) (lf 1253401)) (lf 132506252353741) (lf 16577781975) (lf 8486457129393218813992)) (node (node (lf 12148121765) (lf 972891880533196880) (lf 12148121765) (lf 12148121765)) (lf 66526963769369) (lf 3441003) (lf 1117015864433901664)) (node (lf 1080961229026328744) (lf 1603338648727339076) (lf 1008905282778824728) (lf 1053968768722354278))) (node (node (node (lf 11611021453) (lf 8486511200076538052698) (lf 11611021453) (lf 11611021453)) (lf 5973254153) (lf 7449960551) (lf 112162669559884)) (node (node (lf 972865490711134356) (lf 720658413683654676) (lf 972865490711134356) (lf 972865490711134356)) (lf 1531272257522515988) (lf 16644964576) (lf 9150638995239772962856)) (node (node (lf 2751766537) (lf 7969885260326791331908) (lf 2751766537) (lf 2751766537)) (lf 1794139) (lf 3424633) (lf 116560716267604)) (node (lf 105015642742935) (lf 128108608643271) (lf 9150404799263056248856) (lf 8265060179407863906358))) (node (node (node (lf 1140957193) (lf 855766401699463176) (lf 1140957193) (lf 1140957193)) (lf 128656686547147) (lf 1657386792662138960) (lf 819754099502661672)) (node (node (lf 87971467575444) (lf 12752126112) (lf 87971467575444) (lf 87971467575444)) (lf 119311441748119) (lf 3391821) (lf 954863188104085558)) (node (node (lf 1400875) (lf 8781623070961850581072) (lf 1400875) (lf 1400875)) (lf 6376087639) (lf 98966516727832) (lf 1080976072835465292)) (node (lf 1405189058061467672) (lf 66527500755045) (lf 8855419023669752184856) (lf 8265123229802647207990))) (node (node (node (lf 99516339658901) (lf 855775197792616456) (lf 99516339658901) (lf 99516339658901)) (lf 14966989007) (lf 1859763) (lf 8043600163634562908200)) (node (node (lf 88521223381137) (lf 972874287676063782) (lf 88521223381137) (lf 88521223381137)) (lf 66526426882133) (lf 3408225) (lf 1053954474534322252)) (node (lf 11879702699) (lf 123710025179297) (lf 819749700382408728) (lf 1117010367412633686)) (node (lf 1613893) (lf 8121032745) (lf 1008898685977493544) (lf 1117009268303659092)))) (node (node (node (node (lf 882795696851353736) (lf 8634112170965712289876) (lf 882795696851353736) (lf 882795696851353736)) (lf 7047012421) (lf 131407411962059) (lf 125356406440036)) (node (node (lf 1677893641) (lf 8781541966586139164680) (lf 1677893641) (lf 1677893641)) (lf 1008921229322190992) (lf 8121032793) (lf 8855401018067335692328)) (node (node (lf 1026919682631073957) (lf 891820491110137924) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 119311441764505) (lf 3375473) (lf 1117024660526923888)) (node (lf 1466419) (lf 128108474425541) (lf 1080962876816883736) (lf 1117021362528911466))) (node (node (node (lf 112711552868493) (lf 9150666047623862812768) (lf 112711552868493) (lf 112711552868493)) (lf 7047094281) (lf 132507192058031) (lf 128655343976554)) (node (node (lf 1269787) (lf 7969885233938512265236) (lf 1269787) (lf 1269787)) (lf 118761551708308) (lf 3211529) (lf 112162267037772)) (node (node (lf 128104984289447) (lf 8560262135479863541828) (lf 128104984289447) (lf 128104984289447)) (lf 1558295504352788506) (lf 3219847) (lf 125356809289828)) (node (lf 1107989974220161174) (lf 135805324288199) (lf 8633995044390051610648) (lf 8265096208204882935862))) (node (node (node (lf 14026940557) (lf 8191029983444245594120) (lf 14026940557) (lf 14026940557)) (lf 1495239061920055308) (lf 16175145169) (lf 963869287578779688)) (node (node (lf 10805829787) (lf 122058542678110) (lf 10805829787) (lf 10805829787)) (lf 119311441649815) (lf 3391829) (lf 1026920782142144566)) (node (node (lf 129205167055019) (lf 8781650096957661364312) (lf 129205167055019) (lf 129205167055019)) (lf 122610245099727) (lf 1116978479696379928) (lf 1008922876843917396)) (node (lf 104466155454634) (lf 62129454243881) (lf 8855446045267516456984) (lf 8412724203990356328502))) (node (node (node (lf 117110136316053) (lf 891809492369981448) (lf 117110136316053) (lf 117110136316053)) (lf 16040714443) (lf 991351) (lf 8855256902879259574312)) (node (node (lf 1008894837821505688) (lf 999903582021730342) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 53332287348761) (lf 3514795) (lf 1035944474071318612)) (node (lf 11745452199) (lf 15101272225) (lf 981879286968041496) (lf 1053962171652587610)) (node (lf 6778691653) (lf 132506789404841) (lf 100067102130230) (lf 1117019163908309094)))) (node (node (node (node (lf 9740061028098951421958) (lf 8855419057754612645974) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 5436399625) (lf 130857656139946) (lf 136351522717816)) (node (node (lf 88520954929289) (lf 8781587002582412951560) (lf 88520954929289) (lf 88520954929289)) (lf 5839167571) (lf 136905708339416) (lf 9150566937645734903848)) (node (node (lf 127005875314855) (lf 972886383914582086) (lf 127005875314855) (lf 127005875314855)) (lf 123709622493337) (lf 3482023) (lf 963870387895713846)) (node (lf 12550856883) (lf 1044961022799544484) (lf 7822239225953552613400) (lf 981886985562701878))) (node (node (node (lf 112711552966797) (lf 8855491123045232099428) (lf 112711552966797) (lf 112711552966797)) (lf 1663051) (lf 1080995317913796782) (lf 1117018062383415396)) (node (node (lf 120409073901723) (lf 891817189890899990) (lf 120409073901723) (lf 120409073901723)) (lf 1761367) (lf 3195157) (lf 123157383315552)) (node (node (lf 128104447385737) (lf 8781587036667273412678) (lf 128104447385737) (lf 128104447385737)) (lf 122060489244826) (lf 3408255) (lf 136351925567608)) (node (lf 450601) (lf 9076870068535266394310) (lf 8634031073187070640152) (lf 8855392018564662329398))) (node (node (node (lf 11879587985) (lf 882793497022201864) (lf 11879587985) (lf 11879587985)) (lf 114362968260804) (lf 974947) (lf 1035926881616838696)) (node (node (lf 10671579287) (lf 1044953871544025176) (lf 10671579287) (lf 10671579287)) (lf 8191327264458147414166) (lf 3359063) (lf 1116992774689718326)) (node (lf 97318390292645) (lf 1008928926708908190) (lf 837761899868520472) (lf 1080980470881976404)) (node (lf 105015911309487) (lf 66528037642341) (lf 94569275555880) (lf 8855464076158700388406))) (node (node (node (lf 14295670933) (lf 891817188951375880) (lf 14295670933) (lf 14295670933)) (lf 8781650092566125297862) (lf 974951) (lf 981886984623177768)) (node (node (lf 3422855203) (lf 8781623047872106397734) (lf 3422855203) (lf 3422855203)) (lf 6510288981) (lf 3457381) (lf 981902378054402134)) (node (lf 16040452263) (lf 6913040483) (lf 1080958478770372632) (lf 1035951071677956192)) (node (lf 15369609413) (lf 136904835899561) (lf 117659288174678) (lf 9150593979034708475980))))))
set_option maxRecDepth 524288 in
private def p21507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcca546c4b5055d2a2e0bb8122826705c40998122898b021415282e105c609a613c820c83db13942778368805304d4091401b84d207b400d84c500510dbe1b78360951301cc0d34a8781c207540604a8588fe128a4acc05f01b6013247ec05f01ba013225fc4bf0a550e9e1ec895911fa0e9c4a14a8385522872540c313135b0a944d64a7f896614ca53ec9d506650ef61de81268973010c07d40278972009a53dc179009929d6022804308811cc606f808c8bcb09e4108419589d6151427485090856103422f84a0831f0654021818e893700fc06a447588ea11ac0d1848b08d21cc4255873509360adc538872e8b63258c2504475895217942d88069091611d4398873d085a128c305853f00e2135c3978a7509561cd253cc9c709451796246846b14e6068431085f9020606fc2f24a7786fe0e4253ac29f05d60aba3d2c29f0f4929c617587f7869a1fce29d87f186d21fb627a85448f4b0bac29d82af0c6b13642a045b189121ce424485b100ee1fb22d8c46b034616c424587f1053e12343d28069055e13544b189b109161fc41a684ab0fe516c6174846b0c6a29cc2d887f70fda01f45384a7380de068a538c469056d1fde18482f10fee122c3f843e787ce1262537c2a9067d29b621584a294d711b41cd4a6982f207a2533c2a7056929961c383a1049200341324a63871e298627b850e94bf00fc0b64a5d8966114252dc46f074129661a5836894af0a9c15b4a5589ae13ec1c78a5388c60ab2528c29f09ae0ab2527c2a7057529360ce81a4942700fc5094a4b8222069a524c03f017a034a523c085148b124c1734a43892606da15cc2a5057129062848412947f11b451ec39d002a0e6a51dc2a5056d28e600883a0946f02f451ac249068528ce0fd83a09463124c04281b6945f04444c04a2d82aa0772515c42b082128a61c3841c944f092419e4a2589ae0d34511c4ef06cd28860f782b4943f124c042831705c1287605e833e9437040c4bd4a1980f60aea50bc28106cd285618082ad03de284e133828106d92846153833c93c306144f040f381e603b40264a0f80fa0692506c3df0931282e0aa841e94130e1c1ce4a0780fa069a502c52f0a1d280e1c0841294030a8419b49ff80a60132266c0dd00c213324fec389083927ee154833c93f3037c06049f785520d4419e42d3810e023416980b493eb035c06380c093e7036c07d49f182e606424f7c2a50569261606d81e692f7066c0d0497581ca013244ac0e7010d14f61c3839a8a73079c298c1e9033e0772293c0e90a4d10ce219804c8a53039429441b184fa147a0d6c1b1035a11ca293c18112f5148e1c483c48a3f0604221451584f60832288c4e30661142e04b8018837706040f441b3836611ac0dd42df85be0b82104c3cb130900b602f8974803f08d444a40198032007a013c0270059006e00d820884870a1c12a40298052090a283c5310a4d13f62988506899314c426444f78a6213f2267c539099d13d627b84f489d713dc27544e189ee138226ec4f709b9134e27b84d2899713dc26545098a3e1442281c51f0a11134628f84d089ff147c27f44658a7a1192261c53d0a15130629e8502833314540cc44b18a2a130a232c52308c906662608198800312c4000437380c20dca294c1810a51026e06c809b010d27b61af836113d70aa41a149e9869a1bfa4f3c0d9009911160bd844493cb0f544ca453780c61336137804c898b131429b84cc93c705bc02649e183160132292c045032512f629c852508c912de025829880d712dc03544b9897212f24efc2a306920cca4eec17303cd276e06b80d4896b12d426e49d982e204824ebc29b06d1275629f84e58a721392297c5310a5d274e27084f70a89135e29c84d68a7712041a684a4897f14f429d89bc896f12fc29b84b68a5309c402644b98a5212e20f5c04903d527464b184f8939f09ac02649cd8a7e143629c850c939705f409049c982fa048a4e3c5430a3b112c259c4b30a39271623b84a312cb259424c49c38502097a0f2c10b0341078e0f2804703c52646185828907d6264225ac4b50a69270604281b8937f11e41ec8498937b11dc25249bb80de26d24dcc1cb0af526de2428207059126d60cd81a293670a9418a89ac9363120c25249af80de26aa4d6c07d056d26ae0ce81a293530d9c4d3c4d70a7213ba4d2c2a5062e268e03882b69343067403b81a28a4f149c23244d98a6213624cfc4d509c714f4271499d8592135426fc53d09bd266e0ad81da933305dc0ad499783f6097a4cac4a10892264e29d853d0a2d264624c8367053714bc29884f0852b0a54022829a931f0bb44c6c29f0559262e0ec81dd131305e40ad498784e6094a4c2c985113208744484985912a2274110888e93070104022835e912b08cc10d8894876f09cc10683af076e11ca4c0c19d03410b7e24782df12ff09cc106497d84e6082a4bdc27d009925e6233846d05c10dae244849e81fb0d2c1b540f781fa010407b437386e625de137829892eb064c4b9c04701f125c602f819092df05d4221435d84e60932172c2e508d20b7a1adc35d00920d6a4b6c26d041925ae136820a92d314b427dc53909f5259e120833692cb14ac4b1c53d0a7525860bb812692bf0d24151833092b70bcc141895a92bb070c0e4867105ea19b23ffc28505121ffa4adc2070475) (ReplayFast.packedGroup 6 0x2d3c20a4b9f87d612625cec42d07a627125cdc06105312e660e1872696e3070c391416196e205840a7823f0c361874515842b0a12150c30f8b9788ee128a5cac3df08952e4e1728595010a1ca25c8c27708812e3e0ca877292b325645b74b7182c20e445b84b8d87e60e145ba4b71895608fc5b8861a97170f543c14b8987fe041c1d14af787e62bda5c3c50d170b14642244b83851211224a3c34f128d2e063c087950eba1ddc3c7834b16de27545bfc47f085a128240dc75f032a1d5a40bc81710352df61e58b7b851211425bcc06303252dc65b8861496ef07840db415f8296057c0a44b7589120efa4a3c207128d205e216881696e7198c0ca865896e3184c0ca861c965f10ac2178818963f10ac58f4161872205845974b6f85422aca12dc2ad0592084c1b3420985fe0bb43b24161851a012402284ad04b603e40b0401f8412007a4cfc2a1133e28025b5c7770f021e5c150830115af2acc4cfc99f055905860b08267130e030c00980090952054422c8ad703d22dbc5b5820896df007c5b5c325065a0214055425b84b600f41334821869e20825b0c65b03921e1259ac1f714aa14b212dc25b16692cbe1c88252874f0c141d34ad782a22b5c5974b4d83921782425c60f169a212c1c084130a1e13dc5644b3d88ae099a271c4e309d929060e4865a909702ac3be884b0b2125661c08a4109d10e461c8895916d6091401f8959167a2dbc5b0816c96df25645b24b6d86020aca5b5cb6b0022005424d837915c92dae01f8b6996ca05b25b3cb1b0f2d2d960b7815c96c702340594b6182ba010c00a829915c9256601f8245017a2924068833f08e207644ac8b5f802205b25aec04701f52cf61228b3d007e05740b7816d020a12a432881c90e7d2cf601f80bd01a20cfc2388b3d157e076258ec20707510e461c88b1d0c1510561c1842f08292d6e0fb898e96b3137429a8a9c96af13545aac9630a752d4e4b18af296a310ac4e24b4b802a099a58eca6f029e08fc5a58b1d0956186c30e8a2b085614242a184a308ee12043b74a0d8f2a1dac3c4847705de283258ec23f0c36185458e86110a12150c29d4411882210ac3c54b4f8a12150c2514b4d81561e04425859496970cfc23881d902a209142548b3d009a07845974b4983861c925a3c1ff168b044c1d04b3d806e2cf25a1c1c90cc52d0606b804c967f07fc1334b3d8526062c59bc267166b00540b64391807a2ca459b824507222c8c0318a61822605b21c8cb37048a053c11f8b351646018c149816d02021d643af875d07020f842098a6107212cd659b8245029e08fc591829316692cde59b8b28967711641ce4b398a5a126259bc60f04ce07fc1338245047e0054591816d0316053c59acb350c360e0430b4b358c36104c28784f70c2e1874599c3e115912cc6179880890170bcc4054b2f8c3e2cb60e18608965705dc0ae4b2982ba011c0604b2783861ca2592c72b03861e62425c30310952c8e0a880bf00992c860e18582963f10bc3c84b1d9456187258dc1c90cc10b4e07382d295eb11fc57a4239862e08e256cc17715b10656215819495a7072c569495982e625621b7c0dd06dd0ce6071833896330f3453b43bd82fe0ef257fc3b115fd2c5e0bb8158961f003c5874b15817a0d02589c0bd16230cfc23881dc961f002c5278250961b09f40bd804c96170a1c1b34965817a2592584c19f03692c1e23881b8960b06740ec48af89ae0aba451c1cb0b0915562aa83050aad212e45788550122212a41ec3e107aa0fac41e43bb8776124c24885e4877709e4239820b041a0eec582422580aa058c0c84209844a082209dc13b046f016c0c9401f844a227400f88a2844b089411b4b0589260b6c0dc48ad87da0fac354488d915a00644464b038bf618040fc85fc92cb0a9c19f404f88ee259425040278766145200cc04f004e006219cc27506720d7a21fc0e503d110f621e804b087d2c060aa816695ff04dc0b8812295fb0a841564afb89de0db2431c39b10c311b415d485f90be218c109886095f329fc2244af7870a0e6a57ac42d07512bce2168a8495e312d424c44cb899608ea262c47108d60b9a112c223043e08944a642398926131211bc239046a08dc4a14239927208e449e446588ca14aa577c38507392bb6236846705c5132e265853495d7102c204838507410f1e1bf838e87870f1c23383c295d311dc2504ae784921072572c03f04cd2b8e10f894095c3025442648af812e024c4574adf89520a622d8c5b109d92b760888a5b94b6068256dc3850789106e55e8a228833106420d83be95b32a2c0c4815a95af05740cf81d895ab10e41c483be95a7071c3324ad1839616b2567c50909d12b3623c84989597124c2394ac983ee2b1e1c0838e958b02142498ac385520cf44bf82e6958307d41f2838e957f036c53d4195869606542318461081a27342504195869606545594abd85fe0f8455dc1f714a92ae6068800b019d2ade124826489a7134c2804ab589260b72531c42b0702298c2064ab386960cc2558c03f02d12abe18f8a56955b01a40d34aab89ee146a554c28508912a9e46181ab11ed2a961fc81269547258c2514aa189ba0ab254fc52d153b11dc24c4a9b88de068254cc31314752a5e1c08390952b0f2c1ce4a9386062a4615082ae80d7013c0358018951f137415743338696)) (q (ReplayFast.packedGroup 6 0x303e0e4865682b70584587815b177a00ec0fe8266981b032c15d4c0b8076099a0adcb0f02b508ce1418366845b25a424c4221846608b4110892c981311bc0eb415b84a6012c024815b0a612f061538bc0980f0ff41d14c05870a0fc41cd4c01891e11ca5e0c2b50026295a587cb0f02c225942fa4b2383fa0aea587cb0f02c20a9c19f80bf164609145e04b0f82c2259430f816112ca2c3c5e6816d03122d325e6c2a7002a004415d49cd885e2f344e68a8482c312a40b04bc5833e123423941af831205b20b0c1af0ec2300435c81af02c206241c84bb9979a27342504b5f83ee2b265648aa1954214020d7c4a9095a06ba250c42f08fe1282520c1f914a913a608f8bc4835f13a40d7823f0d7a1b2435f8b6f069613ac2a289bc82c32d7c0b08ab089d306bc11f825114821dec2748784948306bc11f8b5f02c200fc558818918062ee45204c0383921962600c1af04a114c6061853103b5280e0a78a0297ff0d342504bfd870610bc58e4bfb83fe0e8a12dc4f509c21374240829f069a096a0d7c1af131217d25fcc47113152fde0ff83a097eb11bc4c54bf3833e12440dc4bf189521e125f7c2a915692fb60868bd486770cec2394b13808e03d24c4c0bd16260cfc238898903b12fae249808505c12fa6254879697cf10bc3c9499993322c225f2c3e515912f8e254861e97c3070c3594bcd870610bc2064bc589222c220d7c4a9035d212e5d38760835f2f145e6860f095a2f840d7884b17be2d825f0c1af178a2f341b1884b0c3e2d345efc189020e059a425cbc5179a18545e28bcd0c362f145e6861f035e2f145e68b110676212a5e7c38f12d22a72425c30110962f8430b8b2d17be2f3c5ab861097bf124416e8bdf05cd2f8618086170c320f3c21789c497bb295454f4ba183861c6a0d7c4a9035e2e845ee4a45948a2ad45efc08506592f763cb81c90cc22f6e08383fd031205345ecc00302d92f5e1c283f102260e725eac38507e20e725e9c1c90ca52e860d78bc5179a053c11f861f17a611dc5d04bd38c322f461c283f1147906be25481ae979f18343088a4783f226320d7c4ad178a2f3442581af0552291a56cc3e50f11291e30f81c30c12072c523854e835f2f140d7841584d6093a0d7cbc5035e212c20a41af978a06bc024824e909709cc1274415978a2f3430f860f064a080c18283a7924a247c109891a835f12a40a88bc5179a08fc0ea81e9067e29bc14e846908da093c256804504d609cc13b80f9095a053c307861f074e11741e5884b02da002c0018325082a06bc30c4415860a2b3429684d70a1a0ab420a81f70f11212e1e58011000e04141928407035f0f240d7884a874f187c256860f08b20efc56c8325074e18625e6c0bd049e12b402280490072034c068806d01f52f2e2378b4696fb19940df872c8a63030c2984b5f978a2d7c5be4bc981ae036c0ed4bab833e07840eb4b7d82c22f145be81db03ba067c5d581e896fb2f145be4bc783ae03840614bc582c2091458880bf1783278401e8168977f09ac14c4bb787de0f643524b9388b2007a591cb2317252ed61a78330975b1fb41b34b9383fa00f45c8c25304d6099a5c7c1fd007a094c1468266970301240f4429b86d20a6c24c4b7d81862d7e024825296470a9c5918b2983fa2862591c2a7067e2ca412282a7164600dc0fe82670576018c5af4b7381c2079a515c4e51445284e255879687cf12542574391839219520b0c391175a05841c883e6941b070c3ef451385121132287c1c30fb913a61a58b6f09ca13bc17f836887cf2f041f3441187360e84083840887cf05440a7823f07ce13a42898a130822143428785190eb21d7c3b083df1419104620983810821284e3b9877b0ef20f7c5158a0d130f130c28b45139722261c11f84ab1036284c287841307021df45c7878a8a1f0a8401f823f0a1e144c26c84eb140202dc0698069056207bc5df4a138ee61de43b8842b1456142428685430a3224543908a0d07960f341f18775178e2dca506c42b14c611240f7828115c9245624184a289d300fc4c3823f0f121ddc3ae879509d21e5c509847707be245405b8a0109ce14bc50684990396070c1748b92922b2ed406844e98eee1d7415087951722261c11f84ab17021e041a58ab309d213ac259854516fa26c41e18729023e094c330804507c6064c48a4ba783861c724acc1c30e41141e075804c87cf05444c3814f047e12a45db8bc507ce1d643aa87610702104c28485430a0e12b43ab4507869626f21f3c4ad095200fc11f83e70542256423b8bb90efa0e04209850f0a26136428384eb032e280419880b7069e034c06881d90eca01a406d82af039607a41748ba70b1d25663c689590f090f9e254823f0ee61dec3b88381060211dc209850f0a5e0f9c54e81c30cb20f2c1e787210eea2f1e08f83c2978b09dc1294bb78eee2edc3ae4bc388be12625e0c1ff177f2b945dec26b04a5284e3bb8a130eb92856296853509ae13d450a4bbb839616425dcc2a116de139c27284d909de28525dbc23f095212b45094bb581e22dae0e5859494271e5c3c08b6b06022dbc0f784e509de284a5d9c48b05b90eae09583aa976313742804baf82f605720b0c39102c22eb60ae8bab8096094a40dc75510361d725d4c31905b92e9e04282e4974b0f4c5664ba388da119c16e4ba1885e) (q (ReplayFast.packedGroup 6 0x15de12783350952173a276c01103450cd627584ed0aee0cd43624577849e1af4276c4eb049e26bc0ca89b30de60d2c61384ed0dde15f414381f906061c2407e44ed86962e0a0cac9af09d6093c2bb834b032a1bbc380857d050e13b20cac34b0856065412085710dd60bdc24085b08e13269c57e450986061422276c2f706ce2d5427644eb81721c243608709017213ac12789b30e0a1bd44d7819d069631742bd470989522fe4363824f095213ac5fc8709069606744d789b30afe317437d45cf833a26bc2e78c7f821206825fccbf90d8a2fe4275842b18f21ae418a807b14752fe6275824f033a26bc4d986f30696309c5fc857d18bb0c0c1b484ef09ae1394549833300d202dc4a34bf989d626cc12786f306962fe4613c6f9170710ac62e8b828de71bcc3838bf9885631e25c1c3e11705277e1f1844a92a3151425244eb92a202dc12789df135e1af427586ba93bf254405b84a9049e27a45fc87030e1215fc4ef82f703d92fe64f4857709d61c0421584a70a8a13d414480fc89d7277c27586ff8a8a14ea2bbc9e90aee1bfc38382f7090210ac2d8c5b106d1207e1a5834d103d2546640895093d30d2c4f44b4f8902120c38f4b0f80e22a9619082b69337050c552814c8b8b0d2c1a685c492a3093c4c5819d17ce067c1ad84a91336306c4a88b0f008603ec46e499b931611c4594832692a31b141ad80470082012414c844112a21b1a25cc0cf00a6011c06d899a881f2d3c1c0840e849f02f425c8bf915060aa41ab824f06852fe605e8bf9184d12e605e8c7f15060d644c5819f00762c3c64084b901a131fe05e8bf918fd309e05e8a1d0686309c6264c8180da00ec0694c7f817a0d0c50e8245184e0d8263ec1f715f931ee555845088370a2420d4c7985120f8455e8b8498eb02f44c54acf959e10324cfc1011301142612081f915fa267c26d80b70a12280c0ee4c5b97620e524c4c2e105c609e41af42ad850a095205cc2ad017a31d405c84a91312316c1564c75855a31c605e8c749387072c2bf469d847e270a2eaca730ba9173e34e81c70b9d288e2258c790a2d0e7e085839e89b30d2c150819d060213642a089bc89b31364511445383de097a156c45318e20ab2511ca23055d31e64b18c3898ef01a44da4c75833a262a229cb9108a631c435b4c7385da0c1c2e3481b85e60c342dd445388a6206c638c19d18df01e408a81a498db0bfc512ca25131d288e03481a290371afc35e8a230eba0904254881a94470bfc5114c6b83e60a0c17f89a915f9139e27384d915f931a61a68b7e98cf003c0694c6587aa254a4c4c98900762cfc1b980d094d3077453481d898c302f46304c638982145a630c19f1315208e176882298bf05bc0eb4c5d8a2e258c25340b981720ab462dc0bd1312262c2388c598686315e13a824e989711ec578898e987b07cc4c74ab3985e29fc5d24335987a1ada156c0b908a62fd435f83350ea21d843bd87970542090415643358172114c19a86bf17ea2acc4ac8ba114470a840f98283055a2bf412084d71896288a559c4530d7128ae5158ab2855b07cc14182ad04aa134426d4ad78542090417f81f315ad0cd62298bf5033e02e419a86bf0d7a315c27386c50d6e09045b74c5789b22bf40f986b6866b114c3a087550eba1d5c120834b05060cd462ac0b713150cce150833298a70ff408683a2989f0c1c2ec4c2983860724327446588f20e0c2328ba4967f00ec59f4b91807607fc5c840b9895e07fc05c4bf5967a1e1417f8760967b0c2c18287568bb3176417f85c2817302e45fa803b167902e622980bd017230a41af833904de097a25fc4bf1539313613a8360904f209c17f830b1899209e6278305104d31460678731015d313e40382f91021209e1768826989b0bcc4064c2982c230a2229c20108a5312e1a587769893277c1a48a2a988f0e0c214840e89c716640e0872c866b0d9c271833498270ad460982ba88a7114c622c2a7143130fe0ce8c3380fa068a60dc30d05e6162a229cc3308a52546144842b12a22f9e1a6834b0ec52be61428af888a730fc22949978396163a4b3c9670b1e0bf43b24967861e0bd42c5494780a6076406d80ce91af0fac3ca4453895e114c195807b0579114e1ad88d7180a01c415e82bb05d20a7423684710736262c10783cb08a602dc4d089670f2e1dec3b78be7128e1e4a4b3ca9d0a5a139436286b712ce1af246bc9971836056c08a8a3286cb235c1b288d280a7033c069805301f52e465c8826498870994620c057053130c61008c30987f0a9450c4c3d8482065261dc3491456257a61cc42f150930ce03d8c32986f0fcc24f4c35869a0bd45d68ae8981b124408f838507ea0f024cbc99704ca115c1cd846d08de30344c54bf597ea0e6a619c2bd057612745354c31854a0c5415a4c2f885a0f4c2244c2d84023012615c3c5078209ee13d820a985300ec1324c27808e03a44cd4c1b88da306a19bc0b7066d2ed61518bb49333067c4cc4c178642305a612c31b18470fe41b54c2187fe127a60fc20715e93076144847f085a0f541a6899497670a945d94c1b88de262c12980491652030a60cc3cb0735305e03882bc982b11640b6415b8952056a5d9c3151765304e038832a933326640eb4b0f83d2266a0adcb0f02b60942608c1cb0b052e3e0e5859282b705845878b8f02b5) (ReplayFast.packedGroup 6 0x25f2565c2a9159530460b78175083d2fe60b78158974f037c0444b9581be021a073c17902b9032e00780cb01ce2e1603e82bb121711c40d140e7801e242c0734b55837206d4072808894b711b41d040e78196003c00683a108da0aec03880e68197032c007890b807212b448580b8819712b4065482d890220b2065c00f0196003452d40cb801e032c485c387001a0e82065c705001e301400683a108da11bc0738907019600ec5c24907810a12e44e48a428197000c19280cb01cf2d543f940cb81960cfc0738c4d068521e643c89070432242a5c2cb8516c102ee1ac80bb067d2e165aa8a9b8ec21e5c3a88ad70ef50b4e16980aa8e1f010c02081e68dfb2a6c1ce42d98e1e0bfc37e40e781d6039c05942cf85b20b3c2394b838dea17625bec17f0245032e06480cb01692046141836c8bb3313c2ec830d10212d560e4865096672f9c5b04b1d85fe0bcc3a94b1183920f6432f4ad3810a08341724aa3807e098a549c085036529f603781a6945711c40da49c383960be42c549b981e20dea2e6c58d069e162a2e3c03902d917162e285cd069e171a40dc2ff103526662ae856a8cf32b4c0e4855a8ad719e40df81c10ad519e62d781c70cf115760e581c3039215724c5c64f0382156a462c045009203ea406c0dd06c1141e07785068e2f034405280d28e2b0d2c51546f985061be2382cc2916f914e61c38155083e1c1405e8b1103b6060407485388e0b15f41c3870182aa107c211827704991bee0df872a8df307cc36fc2ff126515f61c38b46851710ac4ca40c7817212b40cc828b018e1be436f857d05f21aea36fc6df13711be64e180b88dbf031c145857d833e30ca063c1990516031c37c86df061215f44dd86c48dbf02e42558714818f0a2c0cc80c70dbe0c2438086fb0d8d1c064dd857f0df710ac23b8b95132629b236fc7050d71031e14581990172031c129c4ab0d91031e1748c61017212ac4dd819f0b86124c0d18999131607840ef80c70196094a145c0b9095a066414586df187e02e417486fb0b011b7e36f828b03320c145d346df833a29cc36f46f5860a0c442b946df8516066436f83090e011b7e36781c10ae516ee17c8305062216ea2bac6df05de0c242ba46df8de20bf42b9428b937230fc14586fd0e2a1c5c37a86de8b97123c1e045c38b860c1c2e545c3901a0bec2e145cb85da172a428c8c710a2087c46249bd85c6225416e4199817212b40cc496987022b0237dc9a500e203c44b48731019d066654989bd0df6066436283e5070229f415e81ef179d29f60388a7c9527066405c831f137a1bec5b58a7d87ca072c5a885968827053c20949d5817a0d0a4e1c07b1531094e0ca8252937b1bec4dcc28b0d9126ce03d899f83fa0af24b4c071015d20b623f882c8fe72b4c2cc4413847e104a389c043008207a2386c14b000e051237dcc3f033116fe1e88844833306642df819d033e2c9c05c84ad0b7e06740cc870d0d8d1b760b981e88b7f16fc25680b88b7f16fc36381990b7e1c3436245bf833216fc37d81c30dba26ec4e146fb87be1bb659a8a9c8b7f1bec37687bd1376072c2df46fb8df61c361ef8b508ddb1254376419983320a2c0ce86c88e1702f455c46f588562ccc4e889148bab0f8422844d988522c72199c351150506661458198852313ec5c241998e2a02e425686fd18ea0662129c37b06a6094c13141998e161c5c1508198851712ac05c419983ee0f845644001833200020cac2910516013205cc333032a02e43864195832a0ccc05c85d509b2065419980b90d8226ec4dc44d9832a0ccc05c8b49186602e41998195169202e4199819518ea070c3dc84d90fa117560cf819d16910656199819501721c4a2c0c1c318210cce199819d033e2f84199819d0b01158e2368c2a86671fcc61986f50ac61e0419981cb0ba9158e2b187f38dea1afa2b1c7f306661bd40d08a730392042434683090ac51fce1998477034204041f286ee8fe30be43b243338dea065419987848597274c165433398660cca380c1c30add1bd6380830b0de91c1e0e5856c8deb1bd4380834b0fe226f237ac6f518ea1af2380c1950d921bd661983330dea31d426c8707060211dc1f287008e23070c33747098b7e07143de46f586661bd4382c9bb039615ca381c1c30cd50cce1998581832a1b2225cc49313810cce0ca870f0e06065438289bb0b020c0c638870b06960da427784d709ca2a4c25c83328e0b0674381819518e21c2c36f8c5506960ccc4ea89b08e07065437e4701933e1bba37ac1c3039629cc2cf46ed94e61bb2379c01304cd1bbe24c8969152d1bb60e181c10b851bae0e5859e8b9f08141df45118a2213e22d8caa30a2d142624082a3069e29f42524195832a1afc275c19d09da068225cc069016e12e220dc03b01a90cd617f841a849f0c5451d41ed8fe212920cac0b9049e13ac19a81950e0a1b04376871113662b5c37a4195866a02e436080b9049e0cd438284eb135e0654376871103da15ea19ac3350a1215c22bbc31b093d15c625486c68a130cd427589af0aee16c44d9834b0ae21bac1a5819d0a1231ac37c45098a1212a437d45718ae20c341b484ef0dd2135c63e45b1935e173c2d886eb895215fa2d8c34b03da16c438041ed8696090437582f703da257a375c4a90e05173e4d7857106961bac2d8c2f70fe5)))) (q (q (ReplayFast.packedGroup 6 0x16602c8abe86f7004400680d286a70d4c1bd826d05c9123e247811f13822a4c0428c7d08e20b84171870f04f203a40268173004234840a1484196e21e1241eccd10ec91a961ea83e10d4916fe41e85bf07ca0f6441d45bf907a21041c5883d0b7d08b668583e504590b6e16d89fa9a5f05540b54d2d850e1122417c079105d06be08281ae9a570a9419c4419995a31841ae841896ef020c0cf8b769a5310c46374433886a10ca693c1f9071d13b6276897a9a4b066c03981a49a47066c08781a09a43004468fc007016120be0878a4c903b20741a6882e9063207c4184d1d88d211c40db4d1b911608ac4484c91879a0dfc6484d198f1e0f4c3ca4d1780c625da68ac2a5197d344e18b8a3a9a2310a41ea84489a1f067c6264d0d83de08fc60a4a4785de291a522c1ef14892d66664842708950736248846b0386343453985a5039a19c40f287d707ca070c248846b1a1a123c3e181a300fa1edc0348b589a1b12445b84c4d943a27540718c4c9a170f941ca4d0982aa108a683c24908453416087807f0349340e2378467036910560838c8a84b3096420a4d01887a110c13b842299ff25fc20e4cfd870e0e8267dc3b50885115622a829899f301240208298804b02bc01249e780be279a67bc05b0099337613e844095c300cc06a488b95c2222c10f893295c3084c10c88988bb3176445dc30506220c2c2de44738b0e072c3a842d583123372166c2d5059a11ca432cae110ca024c45d4ae181322b8267ac005015d33ce0428324991f10c464740e183ba03840eb46358c6a2bf2114c229127130061528c0099e31fb407e4cef8216322a676c29f05de0aba567c241159e0cc2675c46b08de0efa674c11f0295339e246849e9467040c53e486183f621845194ce587ca11ec671c22d158d33861f28cb694c7099c13181ef047e298a66fc20116893376081816699270f846494cdb879225f420e4cd9800602aa66bc1f9158d335655e8afa99a70f242014cd185121db2667c3e50ecd333609381429997015406a4cc98712107a663c18702d9331652a8b389987041c1ce4cc1850a114265fc1fb056932f60978c7b98f60e52619c24916292f760f983e517b9038e0718c3289b30f5426c4cbb8926021417142cb89020b2c2524cb9853e120429d834d05d60b2a50fc2a5143d1446150838103f20e3c1208510996f2f94182822c95332a641898cb580260ad24cec98d053e2672659c08501610cee19d81dc98c30e246304cb1879a32be216847f132932b621889fc8aaf155c0e18550945711a45154cab84da0842654c11f0289329e0fa838e8a47110429184428d63329c35483e10d61329e1f683e9108132960c0844091e706ac4794ca38b1e0d342c54ca180ba0a64001829504d609921b2c36511a92bfe1c283f3073905de0bb812080a7014c06c80ce92df016407d44ed833613b2292c1750a4a25ba099caff02660e82645c3851915327e0018142993b02140594c9b80ee069a64cc46f07392d6614f82ef16b20aba64bc07d136931662368c59067d3256238846b05c1324e14281f519231124555838e991f0e241e04c8d8a06150a265c4cb0931322e1fa839c9913042c4bd4b8795e6274458c44cd92c20512206cb870819055e266826d05b905460ab81510171321e06b8061139d030606b80c095bf12ac56f43ad82ee013208cc1190759320626b84c698df0e245054c57847e1072629c29f059130b621389c4951b2a3424c4c2b90c20e8260ac03f04c92fb61b38b938fda129259dc1890206053256bc103034112d625a8c3c9537135c61e4a4582020e52521c1cb0b55276e18f82b69363040c4c0482d869626c2271c1fb073505860ff8c52805300a41fe8161020e06241d1845b801e05b20b0c029105a058219cc491023e30aa0b0c02917da05820c6c58109c50586256802907fa04346298009029a05240b88127031a0e741c3846f0026003c05c81610672116c107846f0172007c1968339064920b61008c5288b3035c07d43c588ee20b219cc08514862614055416182c2231406a4161809a276c06940cb89220f12014c0cb18de00a4088898102223052014c161185a058406580290cf201c419c80d301aa0aec07582a701890ce610081608053058406587050cf2067c03880d504020af415d80a108d211b40db81b907360e840ef802882c331bc5eb84ad019631bc530845902c2032c6378339030a05740b58007148a321a19cc113167605b20b0c4590cf21c1463780cb095a14e40b081ff04c905860cf816104ea0ce406881dd01d62a2c63e836088b3032c6378a6118de032c22c81131829291633c870512fe3204522832508b62e4a22ccc6f095a14e45b08459147e315c4ea8a9b03920e4432c866115ae194a643c45b04c52d760218b5c990b035c0624c838022035262bcc5702c129165228471120d320613a83390a0e034259dc3871675305660a839d070e1fca63ec19f09711fce0b5816d030a057233cc6790fe531be6418c7d190231bc2b54c81990231f2641cc7d19021574637c19b18dd320608a8a7c94d3036c53444e789ce2dba63ecc750d912a6e54d8b6098eb07243204a39802628e2557c071155d31c603e8201057611b408a83a098c310c420f4b17962e309a62ec06d002d315600983a0989f004c0d34c3381d20762613c3c30b96) (q (ReplayFast.packedGroup 6 0xe2430b8619122a11fc30e84170842109c251853f09f629dc1e78be2882f0e2448a861d082e14c6254861f122a18742fa860b02aa1084505846f03ae03840e1860903be092c0e48a788497055458089e1048e092c29849158c32245430c842d0c32145e28b844a922b17d41eb83d3079a178430f88470c2d0cee2fa860b02aa31bc213833b033e182448a854309660f845ac4a79820a178219dc60b0bea31bc21383890676187c1ef847714f133762fa860b198b044c653cd2f001e33f219dc0c3141605540eb80e10375030e6848155091a067c5d5833b018628b2298c53100920932645c187005e3202208c10719160e1c2084ca18a7e2dfa648c7770f3121260498091109122c64588097109d32060aa816898d7040c0d34a05869e1d924bccba5140a311a4b2c96512f11bc617c83050de1316615482e08f8326ac4da81e286131f0418485af05de1682184c2f106121f323e0c59f0f660bf43e04bff80c60a625f4c4710212283a5e1c2c1058622fa5dbc46b08de0f025d7c98f190208ea5c9c3d106fe329a5b5c24913f92c6e1a58c6a960f0ba405744a588fe0d2c2524aed95da0c34183875695db163c17f858895b30c5468a4ac1884e31e2557cc1116f1222e445852c94430a1c2284a1f80ea344a509c0091941275e0918a8b02e20592451c8a30e7d25961348aec925b10ec4fe488f9a3a05f424b488b89ae2a42444c54f0396187a443c663038e165a423c38707fe330a3cbc137165605923cacba10ea11e3e0c18789830e01323c0c107180d1dde0e585968ed719740e385908ebb2eec3c6474d88de11ac5958baf0781132e1f584ca8e5311dc671425b85da096a2e1c48117fd115618d8cb281bf018c22a40c581be03122ddc5bb0b851a761f28bb68b2b25f44b582628a2725643bd449788d22c1a222c4451116088c10d8215111111162228497045e089c4474497925a08d44434445908e24ba187c1f906023312027c30b046613bc27884fb0a5e2f0c560401d809e1e0400e8797088a125c1a6876b06961ddc0e1872905520c3c3a68795067a056c1f287890052288224bc01d0f2e0c3c24b804f0f020da400e879708ee2e4a187c01d0f2e013c3c0830f0ed60bd41a6869c861f013c3c0801d0f2e0c3c222869d0696144c3bb430f803a1e5c222804f0f020c04187875d0b2a287c593469d803a1e5c027878113ae2a72198c3670d3a0cc23a6c447003a013c257473b8502114200ec01d0f1e12a43ca83d5009e1e04168c2890b61007600e84a90f29007639d861b009e1e044b2875d05122b643bb80bd05a21d3462c81f318da1dac54182a9068e00745e28a1285a3013c3c082890d8a0b445578cd50f112b6602786c50f020d2c19a8c6b0f122abc3a64965809e1e04144896515b20b44027878115b729741b349658e76186c0278781068e0d2c4b2877695b31b141f083ed19221e22557c4a90f2a013c3c0828911ae1e3c1ea84a90b621e5228bc51712c62a1246bc385168d0f761a68bec82330f7408c42d1955e1654027878105a21dac17f88d70eb92abe027830d0f01297652e84f29443124c53789f917a22b0a509c4830e5119861a58bec8a27186c541873a888b0d1c23b801d809e1e0400e82f3009e07b43c0426f92ee09bc020836085a3013c1798780803b013c3c0801d09521e5c18586c5003a2c6c168804f0f02062425f8bed0502117413e844515b10b4600e8be90796013c3c0830b097d00763b5801d0f120b443cb8795009e26443c042d18f2a013c3c082d10f1e2dfc21685430966144a243c48b093d0b4624583f3090e0b441b54487870a0fcc56d8b7502fe337200ec79507c21dac3ca84870cc21d74027878105120a944c88797062a235c2ca830d003a0d9c27884c9144208f246bc9a50c3519863ca804f066a1e02243c795090e1e3c3b5804f0f02198414489910f2e308c174831506ce1d7455e84ee890f013c3c082891961046624382070231013e5098b6b155e0d1c256804f05d2235a027cd350eba12b43ca8495155e0d1c69b876b16ce070c394848f0f1e3464216804e9a6f34d43ae82ef155e0d1c25688d791ae12fa69acd3501e2186a69ac075063e0af4699c0090169349e18f89a2973b003c06a4aaf89562d9c2558797095a235c69387890396070c5ce85950e521e3c6988aaf0ed534c618c848e955f1654255879708ee12b43ca82f9173e12fc296834f09ae1ddc30d8b5b155d349e36284150f1e2e76256879509561e5c693876b05f22e72693c4ab0f2e070c39481cb0b2a12b43ca8a1f0eba346e1828b9c93270434645444d8946264c2264c91882a1982639c20f12852ec65d8838e955f2abc3ae404f860a013a5eec37f07a20ea255bc30517b9211e68d8938908b003c1314843908621142178846908710ac216884288ab09c422a4445820e2f54504844517bd2a66009800b156d0a462158291158d206e211841d02f6110a403c42d192116f640d8c730b7a0bec4034a67854a2a6207dc05f01f515de2458576863b0c7453341b7836e27240dc4cd182fa049a5b8cb5309f1271e21689c68def0dfc6934363810a348216cc2ff06c60c2c16c82f30de20c342b98289079616c437b8c250c8606fc36786b9162701cc4da45b188fe10b4227c5b1089d27460f78ce4938f271c25349c180862c4a387c9d1158d) (ReplayFast.packedGroup 6 0x242c4ed4d3780fe04240d34d35823a0642184c1c3061134ae05c86b48b9f109c2e74d2585022a8a19bc1ef066d33de0848a88986b1c8c180871c8d630c041778764888310ac61a434184e211020d7c039035d038e05f86b1068211c407146b1817e0d0a0a3c6b1028d2f4608780731499208603989aa8ccf070c33343ef88f20fba40ec81d069620823e3c10900f301e40d346fd81d2039417242d585aa040c0c484cc87df11ec23e87c687b30f645e883cb022a1bf21ecc3d907ca0fbc03081c30fb530063c0810708b52f461ec83ef00c22e62386c70d18012b460e18ad0952b0e14271474d821629f21f7ccf717a21d3403083ef07d62a5408581c30ced33de5e88061092a0fac5924a95952a1d325e8cbd10e99202617c830510111d361f2806107d628346928cf707ca018424a83cb0be6040c4d882d50e9a0682693c1cb0b4d34960e1806107ca1b5a67bc3e500c22d2265fc045032132e60c380230299304e5458cb8933f003464141b788de06da040cd27182501861f5808100c232fc4cf4ccf870a0ce265fc99307b232243c84c198e9e00741208778933f018460c899e8feb0e6c233846f036e022402380e50fe932e6091817102cd267e1f783eb07b21aaa21ac435133d306665c801501020e1460c4cb981022a561c28a9480c312b40304b11839616223fac1231a05180e04181e10365159e4c281b280c3020403087f5092a00a41ec860280c31fd42b3806118ce1fd458840618fea159c04087f5092a00a465f8cb9010a020c10783cb00c20e8c0088cce80c3004c0048060999f001c030c061016932e604087f5079632e2030c0f900c2007a65fc3cb064a021465cca3d160b11bc5824cb5801202c25f7c3cb04020e8a2b3c1cb0acd2ede0038ba780120e8a2b3c3ef07b2159a535c1fb14d632fa582c467036d2ba603a87e08feb2f440404739808a012407c46e58dca286c39c469d83122c02040c3d907ca02043fa869d18fe1e1a301c6191436180a05dc2a901751a76040869c94a3294429f49d3814206e24cfc68b05ea1a320dec1bd03c2267a0dec19b037a2e9c582499f811206e2386c46d00fe0ada21bc075133d0b260b3800d02d1020621b808116260b2221bc08103920f9432e42c98392072c1f28564845332d415b40818452020421b82c90e1910de08f83cb010a12e45498bf3176e008421b8149130a004405542c9823e12441e582c8810308a4256811f09220f2c04082c90e19020604083cb19ee274c59c8ccf15d20f943be4ae9869a0bd429d854509ea2ba41f2861695d30f941198b290e91274e1f287588e1b0f945dd43c1847e2842040c11f09220f2c04082c9833631fc0da81b901ca2774386408187960f943be80810ecd08a61f2822881030a7c1a682f509220b2423781b9010232e2164c4770922032c1e08205084e0b244e98ae88bb70d445f742cb869e0a8c0dc8081059508a61f584950452072c3c58cf70bb534661a681ec99ef04246924cdd821225ea147c28f19a7297c00a8ae498ff067463f4c8b862627ba62cc35118b1321e01f80d0984f05dc613451d88561472642c4390876013256ac43915aa09cc4fe4c6780ee26d24b9c04312e503d6022804901e9062e0c580d2925b295c15e892d001e062a490c07d1242005415e4c218e762b92604c0e505cd2f9e004814880a72e540294be380fa242a59cc46d1a552b260a28cf7029128d601f849b15ca305464380d283f30f7c0fc8a35144d2a86037849a861f07e41878a3588be1184550838e944f290459c4337807e3054069823f066d149e01f816a85270a7c5644031946a289c12481d50842149c149803104c52f3e0aa8c091a1106c60d881d514692b0e13e89ec836309246838421071206c23f9ca27186611b43f94a8780d226aa3f9c2491a0e2a1c1a0428d94de2e54561418b990a03520c2c03f14be06140c5849b01a62d041468aa3048e09d43f98a4d02b52ec602f816f03252be65cf83eb15f113661c184d89757044437e4a0f86fe2f3a490c07d1242283a474c12f025a23a25acc1f706fe2ec45ad48f380fa0aea34cc699118522fe47988be969b10a42244a7995ce11b45134a0585de26324f0c41f0171253634c88c092870dfc1e6838e925b004c63341bb82aa28b40ed846f033e03a40dd8a0a85370d3414d492188e20ada48ac13519a505ee20e842302f60562456c1f50459218e146829300991f860fd88628f9b25f451447718636122c610475197a61d42358cb2b02cd1a9e5f38a050ee108a635883e5115a0fbc3534217842e08a2354c9371286084c4a646998d320b1c161891e8d33248416289288c5b18b40e181bf0d3118b633681c90f9917ce2f987e1039219ca2f9c1c3037e1aa2298c531037e072431645318bc6070c2f9443585de0c04349443381b603e219dcb7900962ffa125c387125a206a061c5f50c16030c304824b037e17840c481051601092e30585f502aa092c50584330c3a340419d8cdd0c2d10ce21d8435122a1872125c0c30bea182c0aa846f0712075c070891503d218740c08530818717d43058155033e2eac0eb81df01862c046978055009a105c1c489150c3a10cc1258420882f342413b8a0a8187182c2fa8155033e075c0ef8bab082e342450580c304ee187c02685f50c16322c5a644178202182c2fa8155070e))) (q (ReplayFast.packedGroup 6 0x14340c180c502160f6429781e50bed14be078806f14fa033c0808731160e1bba286c50d092a212c5a4847719c11436062810b13b62d240e1810b018a182418f89a500e21c7c4e882bc852701d443040c58386072c06281c30216079624a81c903ca18844d8853083cb01bc5198666839716dc2fb40c58396079439484950e0a21042ba80c5082a2c945cc8ba5051229fc68841cb8396070c08581e503f618a42ba8071182a2b945278bbc83cb1254420830b0396070c1ec8a9f0a1a13ec392857507022b1c54b81ef02020a4c30441cb8c46070c08581e5039617dc1f7ca2f0c41072e0e585b683cb17fc31181c307b212542ba8723186a1c145d0841503ca2e6428d852f1599060e23d84950c5a060c1f741e5892a1c140628415164a07945cc45ff8c46070c08583d90c5226942db85ff0fc518a62fb85ff0c11188e3f381c307b2042c3fe862313421882311c6270c4618a418786248ffb042c0e187e700de16dc51981c90ccf26ac33347e7838618241ec87e7092a21045d08b49061e212a3f3c1c302160f644d287e38e3e1c8c3efc2f5071f0d3425f42b189f6135c1c7846305611f761778a268fb70a7c50a433795222bf403483368f370c144bc474d80e606960888bcb034913360f78c2086a303bc5704259862e27ba062c705082a041c0c48bdf07fa1332056c31901e201bc06a80cf000602b412c80c5001a293212cc31913ee0d4412c89b88e531254420830110951c3601484ae8e13183c513860c8deb03c455046eb88de2fda373c30505f21d4a358c6b10ea60bd43ab46e395e230f2370c0f10d9f00e406a458181e201c418f8c50839701bc525410b8216070c0e58581060a167a2c0c1c30396042c1748551124216022ffc111040217fa365ca45140d157614485a48217042c2ae463795d60e8a302c32d1379166e52f8bb10a4d155e141874e86672da40b541bd81b2021a0ccc07b10c1051e50380151709042e0e18a430aae070c0a383d90b02166c30281bd0332042c54e852d09ae18dc5408333149a01a43678a910da506660e18605037a06641ec863796a21e9a0ccc1990dad06f62c081c3136206f2302c4ad0b37070c2cd85b781721b2a2cdc59b038616041ec807913621bac0e58d430b4e1694187859c8b370f640e185810b3607bc63887291a4d0b561448b4c83cb10a4696419785121ff20a3cd3907b2070c2c0814707de126429985030b6e065c0f286d115a2072c15785a883cb125401485f6832f16dc2c081470386079416a81970dd50b561fe82d48b6f0f642c0814707de126429985030a5a13ec0e181e50b6e18143758be50dad16de1f785b719c21baa302c10308cb0624302419795a2072c56b85a10b52065c14f84648c6705c4093459b97d223ca0f2c5810386155c0f283ef07b2126429985030a5a13ec24a8be900fa31c415d82b703de0cac2cd8ac7095a16da2cdc5330a061f74256859a8c6310a4554460582ce05b44b08c9e8aaf12540e585568bff0e842378d048b6f1f7c3ed87dd055e1f122cdc7e30fce1f242bdc37f183d055e02581568aeb34ac2fa44d9870a2592187c301061d10465c48410809f0f94027448582e625c20e8c1d101cd104e0988cbc873f0f8c4e3430985f2339217ecb990f250abe24284d880f3045403c42938a4e104c60a41e5830616020e2c1010525060e0c181c505d2079463f85f914e611c44d183050dc107960818a331362326c1828630838b060c1ec81c503ca17e4373874d137629f437186cb020211f437741e5838a060c1ec819d130229cc0f281010c0a1804149c4770ddd07160c183d9082a040c51989b1193618dc3188633196e11845af4183892a051c0e2829303060ba415785f9135a2e0a157c2e90e1a22ea0c1c293038a0f640c180b90dce0abc37082fd191225ec4da86e3020201a454b86ef0a02118454742fd838a0a4c0c180b90d9611f40e28293030602e41ec86e7055e1b8465b8cef0dc50abe64b807d17c61b2c15d847d03de338c10086e28307071466e818285270a4c0e2814714ce1bd2149c1c5028e0f6463f85f90dce2a0437082930202042c3718a970dde1404230847d09ba0abc63b86ca8527071463f81470bf22a0437083d912f61b2c23e84990a5a135c55d86e307ea0e141cf81ef155a0aca0e2c9b11436070c0dec1cb0b35051e0a381bd038a12440cd811f16a907160e186ca837b051c0de82e90aea24842a682fd0bfd06f60de8147052633bc0e280c70af507160a381bd0a9a07142fb4293828e06f41848293033a07940cc857b8af6071436b429387b21814149860107ea0e14085839f00262932149c38b0bfe2c0c14985fc837b0674248811f03790c2661f83088a1f10ac57c4309828e060e0e185f6828f040c4d881471362286c20a81830612350c23b83d9093214ac4b1850f141a16dc51381c30f3516de0e1879c8a1f0f6423b85b70e12289c2874a0d94da28320c1c1830206281a2dbc5b7038a1ec20c1c477136210541ec86330c6e34fc65b8630828f0fdc0a3411d823a060c0a14037806e331a6a2c37504cd1e5e00580050f2e050a6a1c103007a35060b68bd982d6060c0ae45b383ee07d42d9414783122f640a34d3f80fe31aa184c495061134f615282288e1b067438649d185f22742522ca45170934ee0f78ac69a73070c52149db80ee) (q (ReplayFast.packedGroup 6 0x2bf2354c3cb14120f6231cc5fd015918ce0e487028c5700340c542b9862e0ae2314c5d91499181e1c48cda8c0b091c0264601837e1f922ffc111034117f61008cfc8b4706fc2d145f990f21b8c31545dd96e626140684197850a065a126c24d084117660058d2e8b6b17f452085fa804f13b4013427d84fa206a2d9cc2103de250a2b1c347084e29e21bac06306e903860eb80e103d115564bf85150839154e1c08c9288cb018c4f88c5f03210ade15b8a3b08d2158a221c8b3012e21721dec0d901190dd66088190845f0dd4117860486eb245c43e8223123508be117821510fd0d565df8264865b00840a142e7917206ac46642df909222c2134c211088908c60258b80804f1f1c013422b965e205a110c3f916e9087602180450885085e00180a901a905d60ba8190804f33dc013419d833a086c11a8896833b227c111893e823b0bb440a40f5823a088407a8935043624c208ec6a9042e24cc10e892e81eb089c10a893c8133026407a881482130534319814882070a2463640f583e607dc400409983ea07dc3fc40938c0e18042fd81f90bf9009e2db8c7f03c6009c69b80990bf22b5c0818c6b03ca11c42358c4f0956002c0ce809301ea16ec64a8355137a09e4134811d0f121ec207ac22b1236220c10c85dd123e16cc084896a8127219404980f5138216ec31c816c833b12ac0f181bd0aaa2352084c37105be099204ccd37004e17e41bb80270956040c627802703c60dd404c87bd0aa502663148328812b0254049c8c10126220a04ac0950132213a06fc9251106087c48f4027804e037c56b810318d611ac0ce85b708ca04246a18c4f052a002c1738231093e2f643cb423183c608c2173c0df0206042456b819d0b6e11940138d43189e03dc17387c90aa50b9e19382d7052a16d2084cd3f01bf31fc2fc4049809632fa013c10915ae040c635847108d611bc0ce85b708ca17fc627800b02d605b40a98187004e012407b886503c611ac23880df05ce26f42da85bd077a2a6414a42e7841e09a464a40df9846037c118404983c6022c04389bd009233e41068c2304631764115c22b1105009e07b83270dc2009c118832d12ee25b4173432d84c225fc2da423181be099a013c32d052a16d411883f9004e33fa118c29503c61f242128919124e08c444047c983c61ef645c809310b91b860438cf9064e18a616b85b488cb040c23283f7167517fe69f81088b6b078c2da417b87ee31841c48cad08622c5a084c10902f517762ee81c30b4d171617985a486b3011c020819082f7069c0d0898108e211ac23781e30bfe313c002835902f612a419685d90b8a25f448d86059106086448f45c58952001430286e10f622fe463043598bfe26040f180f706b20c9c2de88d4877b0d6c2e2892886b317fc62781a7000a26040f181a108de11ac2388359008601040228159010e1ef454c829510160a544c081e301ee18a440283f90292107c1de85b48c53219419683f90292107c1de86288f7b26241af841f065a0b9c22183bd07f205221acc1e301ee1ef454c82950fc60d643fe88050f921f9c025880b841a16d2402c295065a176421289248ffb0a54432832d0f921f9c025820d0c511f9e0c88ccc8f9332141fc85cb1a6a05321acc04700920d640c887c905cd1f8e5ca889514dd1ef63de808713120cb43f1804b0322266a3f1c35f009a0b9c60887c98f6208323dec047009205640c8841f029a33ec0a140e988d611c40748c088dd307d40fb86e88c5318a442f47b1829a0ee40a146219292188445247298e5204bc09688e68dc30cb4134820d0dc20b82394c869025621c231cc8fd192908ae492822b123516d631c85b5043208ac48e4639923221f410f89168aab155418383110c711bd6126881a8dc708ac10f89048dc301240434687850a1a1a2dcc431195a309c63045b590fe084c4404425884a175c14285b4884b0a0c14485b884f725f413d842481bf33e406f89cf13f91b6e09588728daf340420f43b392fa0ecc51446a591de04b443d467591ea06ac460466784da2ffa098c131025a23e410f88fa8c5b04bc09688e48c5721d410988768c53024c428822b04322322311c28915b5188610f89528bff01fc0d345f78856113a2dbc005000e069a2c0c2950889143640f850c8a5f0a0c402450d904a0d3c41841eb809607aa1f7c3ef05fe208a1f7c80b101d0bbe0fb8c5b16b5079656e8111189d072e1f186a48307124c18c808518b1042e1008c44819f01c437040c594be2d9429340ad8386031431580ad018a070c0c1810b019e1bd436d40ad8216072c0c180ad019d072e06281c30f62060c08583d90f92079429787bc8307070c062810b019e072c51981c90ce9033e59380c5818a070c2fb81c3018a0bbc1f78182818b0bbc062810b015a033a177c1c30d66070c30480cf03060bbc062810b0632143424a80f10e0a212c5928305082a10ac21e88e085df12b406240cf8386033c2fb82ef0306042c0888a88819f0bbc062810b01e201bc06780d50e623362177c1c30c12143424a884b03861c7c14f82ef08f60314085858107b203c4359849b00d22a322c0c50d03860f6424a871f10961e54297c47b05de1b8a286c183018a070c085862903cb26942c041838306143406281c30216079405685f6830714340e1810b0306079436b41838386) (ReplayFast.packedGroup 6 0x47c19645478a8e0fdc2d9863987ce176e18f84368b67041406145478a8e0e2c24a84030b6604d409c85628b670624082832c8ac700f403a81fd002d15264b989848a8f0e2c24a8403004e12b403085058f2e030c0808849093214b427d84bd94ee18620f3c1e71a3907c63c1876d0fb61d7a07fc5050a7e18e2033c75f0b661d6a000c84900c21ac424c8533096614b426b84fb0352158c2ed8a2714aa1d0c3a585490a8e07c4676829f06fe29dc29684bd01fe019c00047f3962211cc18789968e13212435887088837004c20d40f380762d2a076cae51546091c3f280ed01e51f96009849a81e703cc3c7815315611f8e133801301a9108e131841d084600d4586427d84fa1072379c03f0b36149c52f849b02a62de437940a7814e02a424d4789946e11b43c44151871205423eeca9d0a6612cc281852d09f611dc1bf83c7185e10b410983a88c0b091c138825e82a332140a8441f80da106a132c00304c9054620f841d02a218123c4c24915ce30cc05e80e31585176e2ed8a210e81158e3b28757148e1d1a25fc9c50ac612fa3c0c1050e9f00f469747038bea109c2168c6f0c311b8611f8a028d5300f40b64031849234245e7846d00611a763bc875f0c5f07dc3704531965a009c24a85308c231dfc187875a83f311dc0fa830b0459030e30880c3004e062c24a81f88c23030c0c5861683f325ec2f940c383f2030c4bd860c818707e44bd80c28613002c19940c381860c2430840c38186186c31789690c2a1404141830b0bb313d41b642a3869e0a8a1bbc47b0fb90c2630585f503f201840fa830906ee186c2ec860e8c5f2adc533860e8c531d0435487428bf7222c54e41f9892a07e4013853083f302b42fd84950bea30a4305869d0bb22c94307885d03f117ee30685fb0c5218ba371c1c30e3d13de617821315e90eae1bf84f709fa0eac53b46cf884e181a354c1f706ed18e65bf82c115e902064d2808088231e04208463183f61fd22fec91508150206587808083630f845ac4031806206c43f9424b8096092a1eec48107b9176e2ed874e85470a8c56745d982aa1e242ec8a4f0e0211bc5e38a2c8bb71e0c187875e8aab10b4554450f840a0b921bbc3051895062e0c5805b070a337c31c818b00b6068420a8bd3092a19e41c283a103de1aa41c8830510362a74042852d0a6a002426b84f5056601a4058831910222d8202dc63903160ddc02d81a1092a19e42fe85f50aea0e7603880f1063e217c15e4377831618e40d0849506ee016c33c43778c72062c02d81a1092a0e745b38bd317aa20941c2850f06ee0e82287c4770a1e1b1a1cec6390316016c4128bd503421aa467e837703de2f4c40d8a9d10e21b1c37186be80b72f541fa8801023e30340a4805b02e9062e1ce818b04021f8a0c5c5550342208c2aa818b0c7206843738831167915560c58cfd034212542aa867908e62e3c6038479003a1ddc2148af88aab062c1ce8639092a155401484af19fa2144078880a8aab062c67e81a10aea062c31c88310342212435484990342062c67e87e4831706840c5882303160e7431c81a106ef1b9c4388b3c83171c0c1ce81a10d521254434867908e62e3c0d78479093214cc259818b003a18c43bb418b834221a41ce8703092a19e40d784af0e060e1c2aa839d0a7207bc0d08869092a19e40d786a9171e11e424c852d09ae14cc25984cf002618e436783770316176a439c98d15fa1d8a434c495073a00a42578869073921c6078831900123272381c703092a0e7401483e68e070e740d08495095a21a45888473171e11e418287030d8d21a6078885e90c300e462e485f80da2e72428c63700723502405c039157205ac0b681d510151f9629589630d8b1b1461c86c28e0710b457c45db8e7a1f94381418b870e176c428818a8fcb2aa4156842718ad0e7642f839d0fca0684354847710c11f960d083110fc90e760d0885f073a299c4e1886890bf125443884af10e2217c0d0839d14ce1aa4424861b0c1a187414285f690e306841ce8639047212b43cb886990921aa4430c84f10bf17f41ce481f94b60ad21cec1a1103e0e7442486a90dce213e24c852b12c6213a1cec1a1073a182a411c30516210e7640f88250c7206843548495033e208c42f886116220e7459e4861834218e440f8495104a067c41186a9060a217e30d8b510c39208e5ed89070cf1207e0d08825194e182a1cec7eb07420e740098409103e208c0018d4090bb0c143074851801e0e82427c61b18721862424c47b08f21da2418c7eb074120960d085f49047021418c80b0886b072421a481f98fa0c6409c8cb290370e446258c0e902f11b450c48158742304c681480f841e094413f480b87420e8c0998d02900b02d467980aa90030fd46544217814e085a3fecba702991fe60428cb48fe32c141ce40e79656039c0da47eb810a0c6426c47e98ebe1d4c63487568fcf1e5c4d287e58616163a3f1c07b18551b8e29984b30a5a133c37147c98e822bf43a247c783de256a3d8c00902851e5e18587f08f13003c69747038fd226343f54639815a28240d084950c720fd43824639815a282431c83fd034230a2121c4cf048518e60d084950e0618e4182884a8e0706843548495153a14ac4b18b9915e62c92371c2431a5a08fc37141a1834211bc62a81a68dc7109c51446e1860a))))) (q (q (q (ReplayFast.packedGroup 6 0x1254000867903f20714121811f14ce04145888be702920c140fb8003126e351405d4243838a07e40008061171e12b43bb824316220c140fb8a0e848711e464581ef085a1f741e3880709f2086c2608bdc838b07e42498495000219e400d8061132e0c2c121811f038a1ddc1448105029200142288519157a2c4459c8b230486125400086790036265c030811f061607e424981c50eee0a24239829503ea0aec49a4243800212545c78997061626fc29684fb172611cc29984b30cf201841218b7b0eee062417cc10514bd090e00087da83f312540008679003601840fc811f1386090c588832903ee24dc15dc10517cd090e000801b092a19e40fc811f1672090c5f38149000a0aea121c0610002270c24a867903f2047c0808a9d08ee14ac37789630fe907e60fc84ad0002270c5c7837f00c21ddc5d2852d0a6613ec28184b309ee250a0fcc495000219e400d806112ce07e4248811f095e071624a86790312323c0a281c5003907e6000801b00c212544cb8b8f12ce2b341958533096619e45bd8777035e03dc46f4153800a0af2000c01b00c2090c0a9808500020c645338391060a07dc49b813d802632d2000c153048600040308a1f027a0d5c121849500c22d840a9830b143e0e4454f8abd1685054e0a984ad048607e20a9c243181e11ec03083e705f2126429684d706ee176c0a9437785f211ec24a875106ee22b41c88101019e030a1c6c4990a6a13d424a88110ea10bd63cb8a9d0a5a13ec30342438002047c00d818483e3047c0c2c105048500060008185063207c400d806114ce0e4418281f7126e004c3fc41f1800212b40008185063207c415fc0f10537008464e41f1800206140c18a670536186442e89bf0a5a13ec26b81f10d390a6e0fb860e830b00042568001030a03c420f8001030a033c373884900c2208c54e852d09f60f1c3a58a270eb506164248001003601840c28c0f05f2126429684d7051e081c0a9831f18e50a3e0e4865e830b16cc030813f0dce2a74296853309f6135c28184b3030a0a3c0f8876d140a1d7a147c38d03ee1d6c27b875e83e3250c30c4185830a07dc68541858ebe2c643ad400180c2125400081f1134a0a6c5b0813d072200fc180828f153a14b450a84fb09ae118c0fb839316da04040348184851f07c40308001134a0a6c09e803f0722023c00d828f06c6029c00a81f703922232147c6f30a4e0a3c60981d109710a6e41881f0848700840a441f18002018424a81f116c2090c11c8391060211dc54e8ce10a5a2d9c26b862f097e300a147cc131525090e030813d01860c5c1b141f180360f9c0c48105004205320a9cb5b072100060308001092a2d8460782f510920a6a033c0c3020212f2000c8490036018412186b1051e00040c4806714be04040a986ef0039054e0c48ab1007e1ac424a8c8102a61774192892a80cf090c358801b00c212541c583250406208c49b4001851e090c358884900c2126429685330966000401f81f100ce133452a40678a6612cc29684fb00cd0a3e12186b110920184427824300c212543848325051e00c4305428f80c21ac400d835b0d4e2552121c8310485096624c852d09f629dc456874a84870184282813f820a00842b1401b803604fc1c584ad092a102a09fc4ed0036125433c801b027e01841c5824304b20a3c15f8357892a0e4459e81f708ee2a74671852d16ce135c1c4843115ce18bc60142bf892a101a12cc085062e096403a8cb4851f006c030813c8487006c0fcc061092a303c5b08797071d013e24a8751181e2d841a6804e827f006c24a838b081504f624a875116c20c3c1c8401b803612b41c584950806006c147802700c234c45338b11060a1bb205dc027092a34c42398ab714ce2c4200dc01b07ce0624019c1050d51006e0138061092a006c3f9802700362cf409f828f00c204f41fb818908ee126429684d7048605b40b38033057e07e405d8ac506ae29ec1d68a9283f307e43e442bf804e2cf423b84990a5a13ec5c986108487009c59e8061093214b427d8101115a342c0fcc1f70e8104f600d838b040604fc0fc813d028221820fcc38b092a1d0c201401b827e0a3c0138061092a26944cb8473061607d43678027092a018414782bf0716100c3bb83a503ea013c141830b08ee2a741a58291099614b400d8242827f0a3c0138495018604d409f81f918fa2a4c50f80110a9220120fcc0c3020212544cb81f908e50a3e40586030a8e0a3c22b80271386202c301854700c21ddc54e8b510a660074259873b01d920c624a8825835e12ba301c457004e1254239802708ae07d44e180610c061b3e1fb8a0f171d180e013849508ae07d44e180610716100c3bb8491023e0a1423b829115f21b3c00e428f83120a3a22bc4950c06151c22b880181e2107a303ca970039115e257818908ae334a301c547004e0184400849107ee047c40580cf0dce2a7429684fb0c06208c5638825030e181c00e482580c2047c24884fb004e209408081430046181c4118ac7003920961ca882383ee07d43a0460380c2009c06786e7153a14cc25986030e7a114414286289017125440083f7095d0d4603883509003151c1c58495035e100a303cc850c0d1fd600e84770922181c21384a28a8f009c2a387db892a22222a3c547004e01843738a9d0a5a2aec3074743820a) (ReplayFast.packedGroup 6 0x1de460c8d2501f9022616580cb059a0afc27481df023e2fcc07283f91846009c00e8381010210ac04482d7020a019c1e18be7028a05245648a7504ee14a407d800304be0354649860c857f009c05c82bf022e1dfa15fc027010202e400e8117057e164a166c081004e1cf400e8735004e0afc2c240cb8596009c167819f01960b5430e86190e06045e1e685168197047c61183f9022e0e2416680ca85ab041401c8d2e859f009c39e8735059e047c61183f9022e0e2418a85cb15821cba167c6e5004e0b3c39e42cb804e1ad42ba86c7033e0b2c01386bf059f0f3416842cb8d86047c611811717e60e2416742bf87c20c34144851d09e60db2033c11f0022019a15dc0c902d10ae618a8d3c85630ae43b6411787f20e2419c40998856128c1f0870e8103020425680810956009c000861f01e20aec3c981170ec21e641e682bf010a0c641a980af01322b4c03482b1068e328215fc001004e0aec04084ab0f261e6408b876103621dba15dc001004e020425581170c3e03c46988761023e124439f819f0002187c3b782ed05961c2c3bd429f853e0bb45af42b983ee089213dc28907b9020600080270102085e254861f035e1b220e2ca510b8506165ab898c82c707dc35c409983ee1d82040c117010207bc04c81f7004e1ae43078c1515ca09ac14c8b9b133e00da09cc57b026b140c2a18af281ff04d416a40c3847e30ea040c117004e12bc0408c2501860afc07f8137057103fe013861d019a1cf2040c117095e02640138163030a04e415c837f079a250c28084fb09ba02043b280ff1319061608f83f9030a009c0e286b482c7009c3af876d02c609ec1e882171069058e01386c7091a308c1fc8162844b0bfc23f8207069a267210bc82b16ae085a09bcb71128500ce042831b19ce087424b813700650876042896517d632ec4bf827c838b0fe4611811f033e13a45f981df014633a40a4822508ca2d2a04cc117004e208c04c413598c60aba04cc099022e071409a838b0406087414a802705760c6c15f82b905ea1d1c142880685eb0a2436f42bf804e183c066872e85770f8401381390572250c0d884fb0a3202042aa87fa8573009c3bf82b785122af417f8afa82731d6c4a184f912c61fa209ac38b04060874013861d0ebe1cf406682b70ed9033618d8c7d19ce04dc09c813502da32cc0668c9c856f09ec1e88803106a0a761418c6c84f70bb44c684db09fe0f1c3c8421d891a0a540138c2307f2058c1f0893505120a143a34163823e009c30e873d033e2fcc4e9809d0146035467481630291085e415898f103107c61fc81f081330a541c581170406009c000809903aa085c08f821d18fa1cf43f78bf504870f8452a851908a1087619288271265085e20185bf126907160008117038a0e2c10b82950406123c6118099104e075449941c5822e071408f8217804e08720e2c243042e045c13d814b02920d6400681c5064a123414e819f0372274c04e80d4853b27740d9809d0142035213dc001022e009c36483f9043b1ba40614175843a05d20e2ca9318fa277208bc001022e07142558027019e187a0e2c001022e12ac0e241d58ffe14bc41b411780ea07542548117004e0946000861e83ab07540d684ae83ab094408b802700020a5413d81d5053a10f430f832114ae0d6c15e8105101e008400780b1016a05b44b989e6853b12bc1908a57154a11b437a8739004202d213dc4af04b30c846114251822e090e01385f483ab0c5c3fc82b8822f045c0ea81ad1049075608b8105022e0d4403889a503aa0c845878c230952123452b892d041e11b414a835b0e022ddc1288039087a05b40b5827f13c507e63b785090ef507564128116838b009c36441ad864210da08bc02700021b241908c17184612a40f780c38d7e1b1c36180818512201a027c3110fcd0006276804f00021c1a027cb13000231d400085f5009e0204049c319057d02060278001143e018459e8080809f00040278027137607242ef404f809e018400086e701032a7459a86b8809f000402785f480cf00140a4404f800231d402780670002018404984ad0f2e212424c853509ea14ac26f852d018612b43cb807103de0204527829d09ca06b408b833106921aea08bc765022e1dfa0d6c7630eea045e35389b68187126429684fb078e1b0a049c3f716722ca2033c639009f00040278067018626ec25686f10716024a061c04f00c200043148ab70d71019e000806100ce009c4dd8477086a12642da852c80cf000403086bf0d720c3c314404f809e0e7403380c281732c7c00e4067863e005403a82bc809f319c033804f10921e5c0008061093214b436184fb17261ada027c00100c20e2c248804f0202045c5e683f708320bd2027c0c3009e01c41fb811f0292085c15b40678002018424a80670f2e17d405c81ad16c2303c23d838c835b124408f8021028606b40e2885f014212140d941c580e2268c05a8485145506b60388081057a11c451589d3199627c205cc061000217d40388797092212541c58117179a047c1bd862b017213a45f9838903aa06b459c827b185a17f2033c49500020e2c030884908061e5c24c852d09f6019c12c8101038a0e345b041c580e200840c8c149029a046c0c8897119950006276800082af055c5cd40bb810a33d464e401b83ee1a42000c01b00c2)) (q (ReplayFast.packedGroup 6 0xf14216828507aa11244ca8519069e135c3bd8c3d02161d82076c15903f212ac02d8415020e0a7c64883d50622083c21681990b760ca4076843d128a081c3b78b51003903b6076841106f21f92188c1590956222214fcb8f0f2507e60ac800109561d720acc4af00b6047c0ac848d07fe330c24f81f9064d094e17983dc82b3056408f805b020e062c30f848d07fe2e2424f823984020c9a0eec35b101d056602d811f111212341ff8b89093e07ec193411f80021df43b382f300021d9c2408d190ef9016e000811f04a60c4402d8319010a0564158815b86c61fac11c4159823e016c188800104fa1b0202dc25318ea047c25681dd04a60564086805a82b3094c08f831103ba17d41ce86e7053e1ae40308a9d0a56258c0ad81590d89056e0308a9d0a5a135c363815b10e60a040f78c0a86231c1c12942cd859a195a185cb670ea209043bd42cb8596197a13ec7eb0632008451c8cb284970c4c68a4159870e0924683827d04962c540ac425384a6047a17ac3870dad0ac60e4865c823f0ac408f81dd005217d216cc481094232345fe42d788fe07b215ec4e10dfd0ac608f84ae81ff0f5407f429f87ea333a0adcab30d85047e2b886bf03ba047c0ad831b010a0d8c26c8239827a0e820adc23903ba056c0be8b1d05121aec14f83ed047b0d3456d423983ba047c2468321093e0fcc11c8bc104790a7e3248291869a09420adc6bf0952056c363425f88fe0d3412d895084a30d9c3f68b7e82b7047c0ee877107fe056c11e86b50bea28fc687423d851208f41ea86c2847b1b0c4f48cae847710b44f2419185fe2cc208fc191023d08961cb8816832312a42fa81dd07fe064210bc42d07aa18820c8c10d0746004c004819083f3080440b41dd80021b020bec3f315de005457b415b87e6043457740e587aa238a065c3d50b610206072812b025e216a00dc0cb11d21b6a000c4ed00360004040815b042e08ec12880f1019e12b43b081f70cca0fa41c5840b0f3205f410188d882fb00fc0be851909f60e5456381010de600720bec45105021f8a0adc01b010200040ad83e90cc9056e00d823b01022d8411282170002094412f819f03f2124c4d28c7d14622ddc3b0817d047a2d9c0ad875119ae13e426181dd0ef60d2c288415b90c62a8c572815b04ea141c20d41f98ede07e45b3829114e21d82148c071069a12040f6853b05d214fc15e84fb1a7507e651680b7017a07e212fc01b00021cfa128c01b04a108f60cf8d29120d077605e81dd0dc227aa11dc01b00021b22112c01b095d085e040801b0cf108265728aa303de08fc273401b8956006a0b1c1630cb1072e1488d0d081906560ca865283630b5c32a4195838e161a0b1c1c70b1903f612f85e08037065458984a9032a058c00d80fd0f06020418d848d093e0e2c202848d0636127c1e5808503961cd207ec38b010212340ca801b0636127c20283cb010a0b6407e875f05fe1cf455d8c7d09de0ee41b4834705c903f60ca801b0636123424f83cb010a06c407e41cb98fa072c1dc801d05ca147421583470a86129a07ec19505b2006c18d848d093e0e2c040840507960a24228872f0a42067c63e84f5076203f4565875483970e2463e83b5141506c617f81f7157a0cd414484c7068e143c11d401b85b2058c04081b100361e0c32d875707d21d94104829f1576007428c844b084e31bc39a401b80360fa40e582170eda2d5c5ad4217963a08f20e5c7530ebe0616179827a803702040e582ff056e006c0c286968397020432a41b185b2072c3c187570eca06c43bf41cb8716020420282d903960fa4246849f05d2085c11e82b10f21085e16c875f01020b640e582cf0eb5072e0e5868d0d421a4c0d886a28397195411281cb042d089600d8697044a1aaa16cc1950102058c03a832109520af400a800f001205b40b58bb1016906560ca8d2302c50b3e1f1847f085a0eac28d844a832b12a40ca8081057e221c16783e915da08f416bc1c70b110b3e44382bf056e19520cdc1f7157a066a11ec1f7157a0a240cdc4c7082608f20cac19502c6066c68242cb838e164a10bc6570cbe0d344e341958952020415f82cb01020afc443821705720fa40408887032a0afa166c1c70b15085e10b82cb85d234f460d421781020ae413d8656832b071c651862282c706545898195091a020435f8217059a127c25486c70596021416c84a9031e058c09e8908859b0c6c165c6bf0d7229c435d4217832a020419084a9031e0b2c50f821685970c8403a8a56842f1afc1ad89e912220bcc35d41958952085c0ca82cb059a071c2bc42cd838e15fc1f1828918f607dc2b942cb832a020432385590c960c341448cd50c8506560ca80810596325c0e3854c8597325c2ef42bf8cb6071c2c7425f838e153a0e5c38b0395085e080897b032b020408fc56d038e190208bc3550529032e474886a8113022406540e5919604b442c40cb8c5a219a044c12b025e21b2040c001004e085c04080270002022430f87990d92228c16a801d022e032c08f8bf309d203940ef842b07020f846498473007e06545314117811212ba065c7990f2610a408b408989560b2c06582cd033e020401380890c3a1e0c12f811f07f22fcc27480e5020a00e4033814501f6035212fc01d0c3a1e4405c847f150a27342078545047e053c27a81dd017a) (q (ReplayFast.packedGroup 6 0x97c5b0402f827e003402d8bd7005d0276607876e805f016c09f8023001a12a401e867916c200bc5748113005a2fbc04e402f827e0034254802300b600b401e8b61079600bc089809d8ea2062c3b7834d04660b642788b6709921f1c67e402f8cf2044c149400d827e003424880fd0046016c0178085019e30dc5b088d7052a287c3a8813d0139033e011802f01fa0c6c067813f001a016c07381130c6d039e073811d82262bba073c3990316187a067c13f001a028e1c28b4700b5027637c809387221d82040cc030ef500be011813f001a12440408c37007a033c011813f001a12440408c37005e016c0628b61001e0a2401e83cb012607bc31b809d16ce187c2208c0e813b07bc1d98a6506b62ccc4a08219000e2282049c81b0ede31b43b04081805e04fc006805b02160c9201ecb610f2e0bcc3b7402f80b604fc04980fc805b0a3c3c9400d81fa016c09f8023001a124c04281b71472005c20481130fe1005e483819f010a115418d80030ff2347c040400d801a12ba007cb430f310036246805b004604fc007800d093e005c0168b0903be00bc001823714c100be01e800f001a083c2c0402d80b604fc07e803d001a003c0178295005a000c003808199fa0cca016c02d016900be51c8011070e0c22016c73904d1005e5458133059100362468023001a067c01681b9001a1234011819f00b600b458481df027e083c07e800f007a0a54051809d0226005c01781930bf100b654589c903ad0036011848d001e016c09f800d036e2d12006c02d001a016c011813f01fa003c0408083091a0e8467e846f1a06039c4ee82c881032a2c0918171059100b607e809d0146003c02d813f0226005a007c48d00b6008c09f80fd0026003c24f8399001202d4016845a801f016c011813f01fa024c01e848d001e067c00a8c130012274c040400f804603f4009811b001e0024055400f804603f408d805b027e024c01e80a3001e016c09f8023023a02060f781130102179c2f485eb053a17ba08ec01513ad046e4b980a10246159a01ec05b004604fc0ff8113007a20540b6826702e62de2049c093095e01d4552410b82262bfa07ec02301f903b602d802305120b2c33c8251068e0d2c0b182a9067a25fc55a849d0189039615f8aed05120a4416640cf827e0a5402d8023022618dc0c5800903aa23ac44c812f0cc9033608983a2818b044c5fd40b98226080431b409388da337a033c31b010a0a8438a8067047e01a422a8cb51426000c1304067869626a454840238126019c02d8023027e041c0b0818a80cf019c049c023035e016a033c05b0046062460080230952000431f403381da2962011c0b900b6008c01980c500ce041c20a809303161ddc5c7824b0afa149c588801d029e1e6a033c067018b008c01980b90956024c648805b004612ac0668473018a105414f842d08fe0f54142844e819b008c255805b018a1054019829f085a041c2be8527003a053c1ea844b130e311a062c0230956033a019c02300b602e40198061018a041c20a818b04fa092c2be8b8f16220c1423c884e818b00cc033c0b9004600045dd878b1a621e1c50f8d1b0eb100ce01184ab0c3d008e1f380b9004600cc3b884ae8067016c0118067095e105408383ff1712211c64c80130ffa003c0c38d410066035422c8946806710f407b80330f061dfc21680e480670a5421e861d0c361864019842b18c9019e257805b0046041c1ff8bfa80670a2430e40238066033c02d80b900ce021418d8c250046033414d80eb01de031410e8cbb17d625fc13c804d0f1e0eec4f6811b01922a4c0e88168818b223c0f34023984a0c6c14d89730e722b4c47e80dd01f227fc011816d00221152033c0b90002016c3c5877d032e04fc15c875905fe019c062878680cf0fe403381050072034c06a816d01ae03ea062c251068e0d2c3b98a830e6d00ce257805b01720ae4062831b184a00cc085803f019a04146a0410b853625cc39c8b9b15a6037447e89ff166d0316000877d0eb20bfc30b803f021623145cd826704122a8c3b9811d04920054062411d80262922085c03f0fca320c5728037022d03b64d38a90817302e4256805b0172062460080ed00021d9c03087df0ef903b602d80b90312300405c84a9019f00043c640b980b6033c083841501da042c0c58293023a1b9c0308a9d0a56258c05c8b96823b016c0678107021615f40c5410b821612ac3cc8149021612ac08e805b019e1054083876f10860f140c283a107460df41e58793040e04d41d4418583de06141768760830b1e4c3b08159931a2d4c26a414980b6042c255861f05aa1cfa08ec0ed00b6042c0678107063e080440f410b895e016c0678415020e03b424683ff1712211c661820f197210f42368bfb052a008400781491a8205ac5bb83ad03ba343c30e8295087a085c30c40cf82b212ac067810b00021d9c3ac811d0f1a018454e84b50e91033e0ac80ed00b6033c09f415980021e2c3b381850ef9042e09f80ed1002042a09fc0010c2d0476404811c821700043c5810b027e209402d413f80021d9c000877d01da06b4000819104f5042e257800101da016c09f81f10216000431d8767069a0a240c882510c7904fe02d813f01d9042e41988291026097c41d40ed82b2016c0fc8107082a12ac076818b06220a7c64884730ede) (ReplayFast.packedGroup 6 0x1bea095c8ff025604ea09fc059016602be4c580af087e05e409f413b91da244c0b9813a80b302cc118805901b607a409fc1730006001c0b280ef81de1902059c09d028e02cc0bc81730d4a04fc25589730c82052601c8168827f02cc0a381730d4a262c0bc80b500220522059c1e9087e036c059813e8293059c320414793b2272c481413f90ca02e2089c0010f6e06fc3ab80270d1903be00081bf0d6501ce03981a281d70e0401f8a630502072a062c0011096009c3194083821a2fea014c0290226149a014c1130afa2e4452f816f0052321c2be80bd02b900a604180c500522cfa062c06f034900a60628001010603c4014828101de03ac01f81130a4e297c0cc816f0a6e273c08b81ef1082212c5fa836d09de135c4c78afd01fa27ec2894083810604fc01381110b3504fe09f84ab010104fe04184af018b020c062811307fe166a09ecc11059104c600082fd0262009c356413582aa0bd2099c635105904c60008600825f00042f941238aca00040e0867281c700042d081bf0ac1037e21e817f12c21b5a00bc0df01c6005a049c0270125047e000884a8047008c4a6411d80022d2208dc34d175a170a085c5a50b3a0a1c2d640fd80021b8c3b740ed85e20bac2c740e787c20f543c340e587aa1d7a071c23504462472068c32f06b5033e01d8262809f12540278bf480ef01dc4858aa4819b122461b40bb8f9a2e3205cc583037e156a051c00118510286088809d80021c12049c0011331021617182e50552260a036c3e500da00042188cad092a024c04e808502f6062422e826b05f212b4013829706a20202042c09d004e0e240498085195a08fc2188495095a02044d2897d153a0efc675852d08d207342728c4d12b2257c371409d871216e4049c3f7028e30a2042c389086232b463082e9010a0fdc0bb89b317820d741e484690451021617489b300f608a452b84690831020e2548028810300040c6406d800202b2033c00105f90106020878880b728b42378d08805b00b42b54041849228dc61980e308da0dc4211403d87c207d45548aab072900be1f68cc0805b009c0c6401b808e006a011cbc30d31006e0208192802f21fc10d8880801f29a40ec400d918a2e6a000c4ed001a005c01780f100020c6405d4001801a005c255802300b600bc000801b0052003c078809d090200b4033809305da20043a88c3d050a07cc26d84dd09a214d41568257173e00ac39f80d10a7202f4185402d8046003425580010036016c0178029001e00b420480b9019a00f4049402f80da00bc000800d002e12ac011801b01060fc40118017001a01b418c80010956006c01780850106287c09e80930796060c040861f15d60c142fd80691a3d020e0428319070a04f41cd406d80460034255802f0002006c02d811d001a12ac011809d005e019c04982ed079601b43a881f31036187a036c001001a12ac011801b014600ba033c001001a12ac011801b070a337c02d402f8002003400b84ab0046006c0178319010a056a017c02f095a0032017c023001a12ac0178093005a0274000801b00b6003c20480cd007b07bc1768158805f000400684ab0046006c02d84ad0171006e158878c802f008c33c84ab001b00bc006870d005e005c00d83851479006e01180170036124c24f831b057e003401784a9110e0a245db82e90596019c1ea8251085a0a5451f83470696254c44e816316fa14540988a1d0ca1005e00d802f00b6003401183f3007a01b400b403d805e0fcc00d8c310952008c01e82bf0362019c0ca8295093a1be2033c023057e006c0178c3115da12a40768886807b00bc1f9800d003630c4254805b00460e5c1cc8009057e221c0d88c13051200f40ca82950e522c6c0b182a9178a194201ec59b0fc9006e017801b00b6047401e802f00360fc4257403d805e006c085805a8037016c017800d00360334386803d004612a400680670106033a033c06700b600bc00d848d036a044c64c406780b6008c00a8c12803700bc006802300ce006c01e805b005e003401184a9093a0284067817303262de411b804504d1033e02d802f001a044c2e340a18732171c041c173032603bc42f401b805e0034011801b00cf00a4204401b80b600bc011801b0226205200dc02f0952123401e805b001a008c1cb8399041e304c0048a2b03662c240ff801b093a01b405a401b852a020c5878c1301de028403380cf011214940c98bb1009630440b5836107de032419f801b0a1a2074214819c819f2c743ab82ed0d25019e0778c130ca21a940c98bb1009605ac1b080c9067e1a9c00d403d805e008c33c848d007a2bdc11c8c36807b008c15f86790952221c24682cd005e0b2c01e849f05d20d34634854509ea2c2c0ca8631064d00f601182cb0cf212a4443805b005e0034072822519bd00be08f800d00460004158877d0ed61e344d2831b0eb212a401782030e920a5437c402f80021df4158878d0ed612a43c5828909260c6c24f8405134a1d6417f80670ee60aa465d83af178a1cda006c05b027e00345eb8023027e00342548679005e021424981b700b62d14011800d095200bc33c8a1f010a241c0cf813d0026046c0048804805f008c09f800d095202745b0803d005e024c0678491180a0fc41c281ef069a12040e285cf1339033e006802309520274017802d0126)))) (q (q (ReplayFast.packedGroup 6 0x42c0e381bf0b59060e25487d8827b0e1c09e82f482f7243c137891082f30164013817282570f840958af282ef0c34183811282e701642af854b105e1562085c6630be2042c2b489af0d0505be000895c82d700044c54169800218ca0a7c001174100b6000802c82330004289410b8382000433b403982161e0c0b587470072007421581690aa61df201cc6150d7e04643bf814f0d7e042c3c1816b0e8e0a141f081f5007231ec0808d2f016500e601c86be82d7042c3c181190efe1afc0b5816f0cb610541f0877c804b135c272802482df05ac08583ed0f05053e0a7877c82d7042c3c181190efe1afc30a873500521df4075801d18de1d3c21d8015002228d20b4c1190efe1afc0a7c41501d9046608c80b3029e1e142548b8a829f1afc1e983d907b60f3c3c181550cb62f7c3be4119820612a43c18af30a8612cc08c811309521e0c35f814f0efa15543a380290c29053e2a184b30a7e13ec35f89430dee07bc30a8c210e8d0466254878300021c8c57985430966150427e842d0d7e04ac2aa877d0e8e2b640fd87651712046432d412b86fe10b429f85410a8613ec27e84b312862bd4109844882172fc424a810380022102076c65b018700040df87228167000405940bb804e1a0400080ae816702cc05786808167009c39a40af837e1e82049c285172607d4269825680c310ac08d405980c202e2027c12b00b2122c0278315054a02cc2cb80930b0e0a1c0b78591019a164c23f823b068e0d2c5d982e10b1a25fc16d4093809e016418a80b30b2e34542c8828902dd016602c80b30b2e0a2409540598b1612040598597012616442558059194608ec2c9409380c2156c02780b30b2e02bc00e80930b260e7c40385cd194607bc18e40af8166165c030855b07c6162c240804f08560e04145840d068e0f042e64093812602cc2cb80610ab60f8c2c584810956163c6518c1b132a109c5b589fd01861632049c04f095602ea030c0b30b2e03b40b4858f051201842c9848907f2024c2c58ca300b212042c883e10216265400e842707122b541058220812703b403085930166165c0b4858f0512013c0b789930b210186059859702d2163c14480ed009e01840b7859107fe053a030c47f0166165c0b4858f0512328c11d404f809e024c576404f815e013c030858f0166165c2c2854f0206188a027c4ab009d02be05985970ada0fb4057855a809f16640b580b30b2e013c2a7416b81da16240b58591025602cc2cb8c79066a109c21583470696007453c858c82d7153c014856c81db04ec2cc406182d616242c580ed0b1e096c29a84a90b32018454e416b8b12162c07684811946163c2cb816b0b220a244c882510b3201642c9416b8b2e328c2c483350b1d040e1a3834b1506163205dc58f0b0e04ec2cc82830176165c0b7816a817704ec254859880b312ac02c81030b0e163c1418c1b0b16046c213842b01760072081c38507e6162c271839b0b1207bc255858f0952040c2cb416f82de1634255858f069632c42c98315184602e20b7c315178105ae2c58c1b07b905a609d84ab0b3104ae255858e815f0f541f080ae809f013c29984b302d1013e0958093009d05a62c3828507d611420b3c42b00390596000879482c706fc07f415d87f6027209fc1c7131503ae21580ea81ff000439680ff0b5e20843d4412394fa03c44cf40ff811e0202041c093000203fc0418723038e009c338408381fe020c0ae813f004e071c091415d810203fc000815d038e058424382e90952056414483e114ba0db20acc677004e1caa04bc001038e19aa048cc8518dd020e000815901fe024403c81c70106262a048c0ff012200040e3871b004e19a2048c159010203fc000815d038e025c0b0848705d202420b0c71f004e19b2048c811050613bc26b8090812f00040a780790e3d024604080ff01260004254829501221c74013866a812300040f982b300d2025c048805310a60024463415d81fe0bdc3fb415b89521caa0acc0ff0002071c0ac80270bc505660008608827f0004392413b892a020207fc0810276000404985a5029e16841a6848101fe169c09f85ab095216b414483e1196226542d4842707122dd44be89fc827f000407f85a70276053c2d08481012616941a6813f02170a241f0828a81ff000409d80930b4a053c2d0810b0b3a1f8454a84e30b520e1c03f85ab095203fc2cb410b800204ec08582e9012616940a785a1069a0a0c119811b09de109c26781590b5614f451481ef047e09520acc001085604fa085c0010276053c2d08481012616941a684a9093e0dac2d684690b520ad463481ef0a7e13ec4a185a714d6042c11d414f862a121a09fc4a90b5904ee000813b0b4e00042c18bab0add04ee000859f0126169404084a9056e16b2071c0e3004e162a05cc0010171024e255808181260202096c001164904ae5cf800108fa160a059c4a9010102be2c884150b2501860308b2080b312a42cb402585420cda002c025000a02bc04d809500b102be01288d480b3009402c8005110501660128059001600644544059800a00940a388f5025a220a003c0070d4900960f184eb013a12a4059800500b202cc09d80af016601640128147027e04aa012c713030210fc012413f8df610b421381e3037e1c9c63786b2827702cc1188147194a04fc095801d0856) (q (ReplayFast.packedGroup 6 0xb6020802c823b010409841198082073a08ac0410e7d04460208688821f0104364410580821932078c0410c3d03ae020866481d3010435740e382ce04b2070c10f022100de01f8a5f15ca00dc0c48116819b0a9c03c404180020102062c33d00f102b60aa8d09084205241c482d50a49016e0dd815500b628b40ed835d08e211ac0cf80e91752021c26240a3825e009c0c94099807e0414697407f800e05cc0e0867080cf16541368c40808302b40338041070e01fa033c0a301c6010604c804100ce14c4091813a8083125404080cd013203ac03483e50a6202b424a80c503860c1407085fb00f2010438c40eb80ce14c40788be10936125406280e1956e053a066c09900ce14c424a839d0101026624a811d004e04ba03cc0cd004e02640ad800700f21a6a066c11909521de40708763019a1dd42558c1d007103360758119013203343b940eb820603843b1811906460c8401c8a710ea9038608c80990ee6040c3b880ea813302640ae816f0133038404c80270229038635e809982fa009c399817902fa009c3bc8119090606a404c874502d612ac01c828701c211bc5058427089903860aa81d701c208c40c0824c82d705f401380990e8a05e43bc801d070210ac649409982d6056c0bc817d004e1de42418027020a0084430874f03de026400e417d800e03ac0ad882f0cfd05e6254811882d7001c0e081788233001c000816b0232009c388416b80021f540df877b004e1a7a063c3e1018d01c6213842d00e1057601380070329056e0038613004e17b208ac0070c8903ae0038658818f03ac063410f885e043a088c839085620ea087c42d107d00961a580248143013c01c409181222eac050407f821a01fa07fccf10949038e08a81a08173001c0b540af81b61b72050cbdb013902461fd83fd014202bc04880b8818725cc39c8b4101f2003c0f081d881730ff40ae40af83160ff41fd8007013a260434240918dd617fa041c083004e1da2041c0070d2901fe5fb818a805b02ac016407388de01ca038ccc90261013e1448556805f043c5444007837e001c255802e800f00bc0038001030600bc027807100ee001c094800100fe0c6c25487bf05fe020a03fc02f000e000403f84a90f9501fe017804f00e201dc003800109521efc3d2806900fd020e002807f93561e9a038c02f0252001c00084a90309013e01780070002056a003c007005f072407f4007809e0004003802f064201dc06680c30e4e307438f82a504020ad2017c1c7009e04a400080b900f21542003c04f0002001c041817d07e60a2401781c70b52094460e83470696038c088848b051900be0bb819a800f013c000807f000e00bc17f81e50da900be027800705d203341f6800102260b443dd400780fe0fb40008007005e044c3d5828900e100be22383ed000e0a540278129000200bc3d78289012207bc56e86cc812300040488c6d0f5900be22383ed000e0a54027812900020a140f9809100e200bc3e18a9b0a310246000831b0aee00144998399034d01fe1f6800101861c7414482ff000e1c6c038ca210bb21482027c129009e04bc03380fe809f0fb4000804f00fe01c400380910fae044c3d78abb0a3200ba048c07100fe013c0cb831b035901c603f804f07da111c09480010642069403b80390e3e1c945a78289059e0d34393817b051618240c7801b003a01c44968351012101fe0be81c705120fb409480010172169c0cc85d50b3e146427d86cb0aa1013e00080af031a05f4186804f01c601fc0cdc2ff0b3d01fe03f824e82fb00040e385a4815f02bc0be8077007105f6179800100ee067438f40af800202bc0be82ff0f3a26bc31240af800200e405789af0c4d001e0948001000e066c18d81a5035a00e400280bb935602ea0d6c44702520004144817d000a1f04492833b120506960008077033b2694304419b800e00040cd807700721c7c144823c833700040cb80390fae1f0c08982ef02022604057419782fa00040cb87c50f721e9454387a2832f0a24000819907ba1eca0bec0010e3a06643924007888e04a4000817d0636051c0cb874d000a063c00381a6832f1acc014860882fb05f400081970e3e1d343684197832e0004393874d0db1065e0008c1d00721d3436a4163895603b2088c1c902c612a40df800102221f4439081c902c6071c0cb87d3095601dc3e781990f6904460df80010e42066c08886d2833706fc000872113021e7a0ccc28907da0bfc0cd41978002168a0cac0010cdd05be000872080bf017c4f14135887a147c0c0813503d505a61eb8a22804b009410484ef142d04f60aa813c820704ac02c406d8eb6009c347406787ca000403680ad092a019c08f810306020c3c54e814f0a5a135c31784bf023101b6033802702d20c140008531092a020453e810100ce009c0b483e503ee2a7429684fb09ae294c1c94067800211dc24a8531010226940338027140e2e140b7810103de08b2033c0010a62125404089a5020603f43ef80010a6212541e783df00ce01b4096414d80220532095c1c1025504fe2558038825704fc000864f011e020c040840107f20ffc0ac872702561c9209fc1290002023c09f4075832a01d404041959a2602020c9c11d0f1901ee03d824f134a02020c8c043096d063617d85c4803f083c00f418790aa22841638890830b) (ReplayFast.packedGroup 6 0x2b605680e11126086c45040e1846a2b8a06ec0a30529034605b890080072bfc00140cb890e000a064c2590005031e6738002818b308c00140c195be000a05fc475000502ee18d80028167122c00140ab8912000a04ac3f9000501de1ff800280e7127c001405b8642000a00ec073003a020403b8095012e001402380e500b5025600180051846309425582e90ea60f740894073800601dc040800500ea096403980830956094c01c40738006001409f8003000a020403b84a900020964190807500e60f74492876d0462147c216894e80e701d4179807280ef000c0028163000a0074052807504a60186003865680b7000c00e8081000a16c43af8075064201f43b6820712720bcc09f401d800600740028061090602040008077091612ac2bb831b01da0bfc5f68661124a0d1c018805b018a078c16e81d3076d01de0018007000a018432b82ed07ba058a030c081000a011c03b809500c21e2c3c883d101561db417680a88157000c0008081008e001400e848300ee122c255831b00720bfc5f68661124a0d1c0188231041a0b72030c003012a0204023800500ee039c255803905fe01842d88786812b000c04080010556011c00280770ee212ac1ff8039163a0f743b68083085a0f544a98927026a1aea03bc003000a308c61284ab05d200e41ee876d00c21d9c20a86ba80c307dc121401d800612a4001800500020204003864f0e56007461287710e4a07dc03b401d8006001409f8001000e0584176864f00c2046c148801d084e025439340a98f161e443b681f7040e2eba052c0070ca9025e003806c812b000c1c489fd12fa0882049c003000a058a040c005020501fe07081f7045501f603a820e80ef1c9439588070e4d01ce3b680cb010501be3af875b02721d62035c03100c901a6095842480cb0d1c1a5809280ab11fc2408082809b001405c404385120a42019cc430529009e1448686803700f40ec40058002028c27580b3000a0bfc0038027003601d4275867a800b000c0038027003600cc0b9831b0952042c27581e30146001446a890b0006122c1448157124900ce01380a3011e01fc00d807500860c0c27581e30b6e013403480550f7a27d4019803100b60d1c1b481ed09de118445740558006023c04d80870952001c0858cf90512234a026c5b7011e13ac0f18443037a0b7a021c1c1012d006e0638043011a000c254801a808f12a4001401b80860364013801b119d010e0018007004e01f40b9804d008600b40908125009605fc039820b093a2dd2021c027000e01f40b9804d01460ba406e8043008e05c402a80f9119d01560378d1f14f901360138007009a26ac33e808100a9013602a804d1172009c003807d02e6028c03780a50e72001440688c3000601dc013834d05fe1a2a02ac003009a22e4013800700fa05cc03b80a30d26044c02a80a505da001202ac0a3017501360518027000e01ac032806b00aa009c003807d02e6028c33a81ab05ce02a443780a50e7213ac0d381a306de11c455380ab0182013400a897d11e2086445f406b80060154013800700fa05cc03b80a300d60b9c00180270146001c03e817300ee01ac39c880d154e0b0c34582ff0d2501ae336867105d619aa02ac027000e01f40b9806f14fa01541748d1e80ab028c013800700aa019605f867080ab028c013800700fa05cc037809500ca29cc238867503560b9c054886f00d6032402a80d1018223da035c06b114d02fe3fb866c812b000c03b80bf116901f62db80a3011e025416f87bd01ee01f419340dd804e0482066c2150432220a063c4eb03c50306013834f06961a4a02ac05500b609d440682d2815727e406080aa817f06ac0038001004e058433887a50cd502f624e8002816f234410a8902815b24ec4a582231135028e2558002810312041798d18805f033411440038006009c0038105005e020204ec2ff0265026617f8afc80cf019c14a4093807a016a03ac2b900e901c606e8070812302dc624803c80f700c406240798e2608c414c40038006043a038c32f06bd016e19f807880ab0d0c03c404d868a01e2020c24500f100f605e807880630aa403c4005804e0012016c001028d00ae003850a8053001c08c400b8256165a001c00301d204b2001c1150006059422380290016028a001c029014604540018071018e03c2005c00301c6002a014c091025a00a420a809c8053047408a8029088e04f4038802b01d610b40b4402b823a01c41c1842d02ca00ac07e82a300f200b426d854316fe0d1c0188c3d023d00c60838a1117de08fc142840c805b140c157402b80e204740b2802d005601e2016c11d055200b411f89d501e100b65dc8347143a03c2015c241139900a601480f08007000c091812c800703c4223802b000608fc056402b8a3214e405181550082277c16a80ea8007000c03c844702aa13945da80fd00f6047c5008b6f016e00e4516805b08de0264558874f155e03ca001c0310005002e1f082851926117c2274003807a34bc0018b0100aa002c0aa802b082e304402680bf179200b40ed402b822200ac66280a30712024c08e403d825e040466280a30222282c213803c825f040466280a307122e1c08e411182ca009c088402d92ea00b2088c0070221048e0748bd1010103a607881af013901c600380e9004e0072020c04100e1))) (q (ReplayFast.packedGroup 6 0x7bc0fe823f00261d7a00ac005052a013c00e401389ce004c01e80d28017003400540118d6a15d41c48ad506ea05445cd805d006a053406a400f8146001401c400b807e1f946418036800f028c00280ed000e002c02380ab014600240858289003a064402680bb001e019c09083c30a4610e41a0400f817a0022005c0a300120ba40028007017203b400580bb00c2011c021810a8017001c32f40098012001402380a3002e028c023800b00120014030809301c20d34179817a8017002400580a300ea0014076802d05fe0292005c01f00120014005800f01de008c00e80a3008e0024002801504da0a645cd805702da004405a80b8802b028c0238023003a000403c822e801f002402380a31426008400e400b808e028c00480050016284c007400b8012001400a801f008e028c044810b0016008c00e825d02da1902011c0a3008e0024010c00501c1007e05180470012001400bc33b001f038400e400b804e0a5400e40098002011c0048017003a028c03c4009802e007406280470012028c67c801f12da002c043800f002634ca00fc009008e005c00e80a30196003c062801f045e0504068401f84da25fc019400b816602144bb82e48013005c00e800b00ba011c00480a312ed002600b801d008e003c0628cab0012234448180b701ca007c01082c5058222f2010c00500e5007e0238017003a028c67c808c8017005c00e800f008e002c5b180a319f1002e004800b0116003c4818017003a031465588d1044602dc0728865003e0b14426401f8106201c2e44009802e007402380dd002e0074031801f018209ac0048264803f005c00e800f008e00140518cf916c6023443280588017028c00280470016005c00e800f01ca03140948cf9003e01d40108b62803f01e40ac80390f161d7c3c883d103ee0bfc0548133120602cc01886671a2e0b7200bc01f018a008c10680168047028c140800f000a005c13c83650071005e14080170012038a00fc01f000a040c0008281018a08c4668820d0dfa1b7401180210889008e00a87b0803f003c0628047000a028c01c80c305121db410382f3069a236c2f288dc801f000400781ef003e028c39c804700460a54022803b022d008e007801f004603940628047003a00a4229897f048e01fa014c0a3008e0014050400f803e028c39c88c5008e08c402580c5000a00a40078281014200ac1398aa3123625c400a8127065900ae00f80a30e720014023800f018a0394011803901420a040148231005610f413b88450c0900ae0158275019d00ae13f891b04060024020834b0159003e014801f0146008c023800f01ca0314002801d06e609c4135826d079600e41b684ef09ae00ac039898d00dd00ae03d8ba30696026420e822b12ad00a600f80a30046011c0728005001e0f2c062805f00e602bc01c801d05fe0dcc135809701fe01ea011c02300d200ba011c0010052007c118802b018a01f403a80e5008e001410f8219003a01cc1b98022805f0004014802b00ea03940628047000a00bc42a821b042a007403983730582215a017c0010052007c118802b018a01f403a80e5008e0014017801d06e60124066807280930b140c3402f8002007c11880c500fa0a0400b402b818a01d40728047000a00ac0178227017e01ca017c01f003a09c40238373018a01f403a8005000208c401480231246020c216876c8057031403e801f000208c448f401f8146031400f807d00ea01240728047000a2e6c406801d00562504017834f107900ae03a80d7018500a603a83bc803f01240008053018a011c0948005003e028c5cd801d0052081410f821300e2027c01c80c305121d7c0ac802b110500a60618b9b005207bc1068071013e1112014c029041a00e4144875f123e00ae04e82d703c61c4c0358432805308340478071013e026c44888b700a200ac25d84b1005101c605982e305ca01c4018401f808e007c0028047018a03940078001018e007406b805300920ef410880b10282243206bc213040e01ca063c0c5008e00140518b9b003a030e01c82890f2102c605880130889012607280c5008e0014024801d015e02fe05182f3007102be113807300ea028c01c828905fe1d7a039c0830eda04dc3b3405f85da01ba029c001008e017c0518b9b003a2d7407b80c500ea0394057812700e6026c02940af844e05dc05785d70ba604dc2e840af85120bfc2e0407380e6001433a812b0aba002a02fc0c5008e0014108804900be028c5ae85bd015e036c06c8001024e19d409585a10b5216b402185a4815f2d7406280fb12de11140008127002a050a034c00902a5017e024804700be028c03440738e2627ca034c01d000a26cc034405f814603da024c047003f028c5cd400f808e028c00788c51736028c00788c50196031400f8211001203d2007c073017e028c063807308d6012400780c503b2075c06b896102be00844b7400f83c61c4c1188abf015e003c15d80c2809301cc23380c70146037c02481e30e2608c455f89e108650126040807308d6031c06580c5008e039c0eb81d912c21cc406b8d21028a012402f40df810201cc23380c7018a011c0ba80df0042052a073c0050d69039603b807308ce28f2070c00701c101fe21e8213044e01fc4a240e3874e038c48e82151231038e113821b122d0386085828901d9) (q (ReplayFast.packedGroup 3 0x44c0058009010202ec002800702520ba43a9806d00861d7a006c00900b60202005c00f000e011c0518005002a004c144800b0bea182c30486170f02120c1f085f70c35002e0038095008e028c00780130512007467c80ab002a00140088007012a011c051800f00260a2400e8079002a04a40048005007e002c39b83e1115604ac00c8059014e2212005c009008e005400e800d05d2001401e80910016032405d80250ea5002e023800a801b00fc38b800d190d004e0518047001e0054003812900120ba4002861d02b21cf42418013050201e43308bed003611c40324013800a1b1c30e803f0e7a002417482671546) (ReplayFast.packedGroup 2 0x1000e001408680050006001c03b8ba702110016004800b010202ec0068047001e00143b3800503ee01ca007c0a3008e00340058009010202ec02a800500720024174834d001e081c15e8c52801f0024174800f04f620ea007c00905d200140fb80c314490036023800d0146))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21507 : (runProg 6 (evenMask 217) (s21507,get4 s21507 0) p21507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h46 h54 h63 h64 h66 h94 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u31 := (R u32 (R u30 (R u28 Z1607 28) 30) 32)
  have u24 := (R u32 (R u30 (R u28 Z1617 28) 30) 32)
  have u16 := (R u32 (R u30 (R u28 Z1618 28) 30) 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s21507 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z5741,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u66 Z1758 66),Z2710,(R (R Z4931 u14 14) u22 22)⟩,⟨⟨Z493,(R Z6851 u31 31),Z493,Z493⟩,Z2030,(R u63 (R u57 Z3030 57) 63),(R Z5108 u29 29)⟩,⟨⟨Z864,(R (R Z7697 u24 24) u31 31),Z864,Z864⟩,Z2254,Z3782,(R Z5281 u22 22)⟩,⟨(R u71 Z1175 71),(R u57 Z2512 57),(R Z4782 u22 22),(R Z5399 u26 26)⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5797,(R u66 Z181 66),(R u66 Z181 66)⟩,(R u36 Z1826 36),(R (R Z2769 u118 118) u125 125),(R (R Z4952 u14 14) u29 29)⟩,⟨⟨Z579,Z6878,Z579,Z579⟩,(R u57 Z2089 57),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5173⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R Z7779 u31 31),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,Z2284,Z3831,(R Z5319 u26 26)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z2611 u118 118) u122 122),Z4804,(R Z5424 u29 29)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5860,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1879,(R Z2875 u127 127),(R (R Z5057 u22 22) u26 26)⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z7261 u31 31),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z2194,Z3559,(R (R Z5202 u22 22) u26 26)⟩,⟨⟨Z1015,Z7827,Z1015,Z1015⟩,(R (R Z2345 u110 110) u125 125),Z3883,(R Z5363 u26 26)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z2661,Z4865,Z5471⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z6786 u16 16),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1973 u118 118),(R u57 Z2940 57),(R Z5084 u26 26)⟩,⟨⟨(R u71 Z745 71),(R Z7485 u16 16),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2238,Z3722,(R (R Z5225 u22 22) u29 29)⟩,⟨Z1105,(R Z2452 u127 127),Z4759,(R Z5380 u26 26)⟩,⟨Z1591,(R u36 Z2678 36),(R (R Z4905 u14 14) u26 26),Z5497⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5755,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1791,(R Z2717 u100 100),(R (R Z4937 u14 14) u26 26)⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z6858,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R u36 Z2047 36),(R u121 Z3046 121),Z5146⟩,⟨⟨(R u66 Z904 66),(R Z7708 u24 24),(R u66 Z904 66),(R u66 Z904 66)⟩,Z2258,Z3789,(R Z5289 u22 22)⟩,⟨Z1221,(R u121 Z2544 121),(R Z4789 u26 26),(R Z5404 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5804,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u36 Z1830 36),Z2826,(R Z4960 u14 14)⟩,⟨⟨Z590,(R Z7005 u31 31),Z590,Z590⟩,(R u121 Z2121 121),(R u128 (R u126 Z3301 126) 128),Z5181⟩,⟨⟨Z970,(R Z7791 u31 31),Z970,Z970⟩,(R Z2292 u100 100),Z3854,(R Z5323 u26 26)⟩,⟨Z1341,Z2634,Z4808,(R Z5429 u29 29)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6739 u31 31),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1905,(R (R Z2899 u54 54) u64 64),(R Z5068 u22 22)⟩,⟨⟨Z680,Z7273,Z680,Z680⟩,Z2210,Z3654,(R (R Z5206 u22 22) u26 26)⟩,⟨⟨(R Z1020 u92 92),Z7832,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2402,(R Z4271 u26 26),(R Z5367 u26 26)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z2665,Z4870,Z5477⟩⟩,⟨⟨⟨Z440,Z6801,Z440,Z440⟩,(R u7 Z1990 7),(R u121 Z2956 121),Z5091⟩,⟨⟨(R u71 Z751 71),Z7498,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2242,Z3738,(R Z5258 u22 22)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z2477 u16 16) u46 46) u64 64),Z4765,(R Z5385 u26 26)⟩,⟨(R (R Z1604 u96 96) u127 127),(R u36 Z2682 36),(R Z4911 u14 14),(R Z5532 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5772,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R (R Z1816 u67 67) u100 100),(R (R Z2743 u54 54) u61 61),(R (R Z4943 u14 14) u26 26)⟩,⟨⟨(R u28 Z549 28),Z6865,(R u28 Z549 28),(R u28 Z549 28)⟩,Z2071,(R u121 Z3059 121),Z5154⟩,⟨⟨Z908,(R Z7727 u24 24),Z908,Z908⟩,(R u36 Z2262 36),Z3806,(R Z5299 u22 22)⟩,⟨(R Z1232 u96 96),(R (R Z2582 u54 54) u58 58),(R Z4793 u26 26),(R Z5409 u26 26)⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5820,(R u66 Z286 66),(R u66 Z286 66)⟩,(R u36 Z1834 36),Z2852,(R (R Z4969 u14 14) u29 29)⟩,⟨⟨(R Z596 u92 92),(R Z7044 u31 31),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z2161 u46 46) u58 58),Z3323,Z5190⟩,⟨⟨(R u28 Z990 28),Z7801,(R u28 Z990 28),(R u28 Z990 28)⟩,(R (R Z2316 u46 46) u61 61),Z3861,(R (R Z5331 u26 26) u29 29)⟩,⟨Z1386,Z2643,(R Z4821 u29 29),Z5460⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6756,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1922 u69 69) u97 97),(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R Z5074 u26 26) u29 29)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z7454 u16 16) u31 31),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z2220,Z3675,(R Z5213 u22 22)⟩,⟨⟨Z1051,Z7847,Z1051,Z1051⟩,Z2428,(R Z4736 u14 14),(R Z5371 u26 26)⟩,⟨Z1484,(R u36 Z2669 36),Z4883,Z5482⟩⟩,⟨⟨⟨Z479,Z6813,Z479,Z479⟩,(R u71 Z2013 71),(R u121 Z2963 121),Z5095⟩,⟨⟨Z797,(R Z7597 u31 31),Z797,Z797⟩,Z2246,Z3760,(R Z5268 u22 22)⟩,⟨(R u71 Z1161 71),(R u128 Z2488 128),(R Z4773 u22 22),(R Z5390 u26 26)⟩,⟨Z1720,Z2693,(R Z4918 u14 14),(R Z5554 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u36 Z1822 36),Z2761,(R (R Z4947 u14 14) u26 26)⟩,⟨⟨(R u28 Z566 28),Z6874,(R u28 Z566 28),(R u28 Z566 28)⟩,(R Z2081 u100 100),(R (R Z3092 u58 58) u64 64),Z5163⟩,⟨⟨Z926,(R Z7771 u31 31),Z926,Z926⟩,Z2275,Z3827,(R (R Z5313 u26 26) u29 29)⟩,⟨(R (R Z1256 u26 26) u29 29),Z2602,(R Z4797 u26 26),(R Z5415 u26 26)⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5853,(R u66 Z290 66),(R u66 Z290 66)⟩,(R u36 Z1838 36),Z2863,(R Z5019 u14 14)⟩,⟨⟨Z628,(R (R Z7193 u16 16) u31 31),Z628,Z628⟩,(R Z2186 u122 122),Z3353,(R (R Z5198 u22 22) u26 26)⟩,⟨⟨Z1006,Z7823,Z1006,Z1006⟩,Z2336,Z3875,(R (R Z5335 u26 26) u29 29)⟩,⟨(R Z1391 u92 92),Z2649,Z4856,Z5467⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z6779 u16 16),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1954,(R u128 Z2922 128),(R Z5080 u26 26)⟩,⟨⟨(R u71 Z736 71),(R Z7466 u16 16),(R u71 Z736 71),(R u71 Z736 71)⟩,Z2225,Z3710,(R Z5217 u22 22)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z7851,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,Z2440,(R Z4751 u22 22),(R Z5376 u26 26)⟩,⟨(R (R Z1496 u94 94) u125 125),(R u36 Z2674 36),Z4887,Z5491⟩⟩,⟨⟨⟨(R u66 Z483 66),(R Z6834 u24 24),(R u66 Z483 66),(R u66 Z483 66)⟩,(R u71 Z2021 71),(R u57 Z3020 57),Z5100⟩,⟨⟨(R Z808 u96 96),Z7616,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u36 Z2250 36),Z3775,(R Z5273 u22 22)⟩,⟨(R u71 Z1169 71),(R u128 Z2500 128),(R Z4777 u22 22),(R Z5394 u26 26)⟩,⟨Z1729,Z2701,(R (R (R Z4923 u14 14) u22 22) u29 29),Z5715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5744,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,(R (R Z1759 u97 97) u100 100),(R Z2713 u100 100),(R (R Z4932 u14 14) u22 22)⟩,⟨⟨Z525,(R Z6852 u31 31),Z525,Z525⟩,(R u36 Z2041 36),(R u63 (R u57 Z3031 57) 63),(R Z5112 u29 29)⟩,⟨⟨Z901,(R (R Z7701 u24 24) u31 31),Z901,Z901⟩,Z2255,Z3784,(R Z5282 u22 22)⟩,⟨Z1209,(R u57 Z2518 57),(R Z4784 u26 26),(R Z5400 u26 26)⟩⟩,⟨⟨⟨Z184,Z5798,Z184,Z184⟩,(R u36 Z1827 36),(R (R Z2770 u118 118) u125 125),(R Z4955 u14 14)⟩,⟨⟨Z581,Z6879,Z581,Z581⟩,(R u57 Z2095 57),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z5175⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R Z7781 u31 31),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,Z2287,Z3833,(R Z5320 u26 26)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2612 u118 118) u122 122),Z4805,(R Z5425 u29 29)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5864,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1897,(R Z2876 u127 127),(R Z5063 u22 22)⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z7262 u31 31),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z2196,Z3585,(R (R Z5203 u22 22) u26 26)⟩,⟨⟨(R Z1017 u92 92),Z7828,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R (R Z2346 u110 110) u125 125),Z3884,(R Z5364 u26 26)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z2662,Z4866,Z5474⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z6788 u16 16),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1974 u110 110) u118 118),(R u57 Z2945 57),(R Z5085 u26 26)⟩,⟨⟨(R u71 Z746 71),(R Z7488 u16 16),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2239,Z3733,(R (R Z5229 u22 22) u29 29)⟩,⟨Z1114,Z2454,Z4761,(R Z5382 u26 26)⟩,⟨(R (R Z1601 u96 96) u127 127),Z2679,(R Z4906 u14 14),Z5499⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5757,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),(R Z2718 u100 100),(R (R (R Z4938 u14 14) u26 26) u29 29)⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z6859,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,Z2058,(R u121 Z3047 121),Z5148⟩,⟨⟨Z905,(R Z7713 u24 24),Z905,Z905⟩,(R u36 Z2259 36),Z3801,(R Z5290 u22 22)⟩,⟨Z1224,Z2560,(R Z4790 u26 26),(R Z5405 u26 26)⟩⟩,⟨⟨⟨Z247,Z5808,Z247,Z247⟩,(R u36 Z1831 36),(R u63 Z2827 63),(R Z4962 u14 14)⟩,⟨⟨(R Z593 u92 92),(R Z7007 u31 31),(R Z593 u92 92),(R Z593 u92 92)⟩,Z2136,(R u128 (R u126 Z3302 126) 128),Z5184⟩,⟨⟨(R u28 Z972 28),(R Z7792 u31 31),(R u28 Z972 28),(R u28 Z972 28)⟩,(R Z2293 u100 100),Z3858,(R Z5324 u26 26)⟩,⟨(R u28 Z1349 28),Z2635,Z4809,Z5454⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6744,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1911,(R (R (R Z2900 u24 24) u54 54) u64 64),(R Z5070 u22 22)⟩,⟨⟨Z683,(R Z7398 u16 16),Z683,Z683⟩,Z2212,Z3658,(R (R Z5208 u22 22) u29 29)⟩,⟨⟨(R Z1021 u92 92),Z7843,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u63 Z2404 63),(R Z4733 u14 14),(R Z5368 u26 26)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z2666,Z4874,Z5478⟩⟩,⟨⟨⟨(R (R (R Z461 u2 2) u14 14) u26 26),Z6803,(R (R (R Z461 u2 2) u14 14) u26 26),(R (R (R Z461 u2 2) u14 14) u26 26)⟩,(R u71 Z2007 71),(R u121 Z2957 121),Z5092⟩,⟨⟨Z785,Z7557,Z785,Z785⟩,Z2243,Z3739,(R Z5259 u22 22)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z2478 u16 16) u46 46) u64 64),Z4766,(R Z5386 u26 26)⟩,⟨(R Z1605 u127 127),(R u36 Z2683 36),(R Z4912 u14 14),(R Z5533 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5776,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u36 Z1819 36),(R (R Z2744 u54 54) u61 61),(R (R Z4944 u14 14) u26 26)⟩,⟨⟨(R u28 Z554 28),Z6866,(R u28 Z554 28),(R u28 Z554 28)⟩,Z2072,(R u121 Z3060 121),Z5158⟩,⟨⟨(R u66 Z909 66),(R Z7729 u24 24),(R u66 Z909 66),(R u66 Z909 66)⟩,Z2269,Z3808,(R Z5301 u22 22)⟩,⟨(R Z1233 u96 96),(R Z2584 u58 58),(R Z4794 u26 26),(R Z5410 u26 26)⟩⟩,⟨⟨⟨Z287,Z5840,Z287,Z287⟩,(R u36 Z1835 36),Z2854,(R (R Z4973 u14 14) u29 29)⟩,⟨⟨(R Z597 u92 92),(R (R Z7073 u16 16) u31 31),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z2162 u46 46) u58 58),Z3335,(R (R Z5193 u22 22) u26 26)⟩,⟨⟨Z997,Z7808,Z997,Z997⟩,(R (R Z2318 u46 46) u61 61),Z3862,(R (R Z5332 u26 26) u29 29)⟩,⟨(R Z1388 u92 92),Z2645,Z4849,Z5464⟩⟩,⟨⟨⟨(R u71 Z362 71),Z6759,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1923 u69 69) u97 97),(R u128 Z2909 128),(R Z5077 u26 26)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z7456 u16 16) u31 31),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z2222,Z3677,(R Z5214 u22 22)⟩,⟨⟨Z1053,Z7848,Z1053,Z1053⟩,Z2432,(R (R Z4737 u14 14) u29 29),(R Z5373 u26 26)⟩,⟨Z1485,Z2671,Z4884,Z5485⟩⟩,⟨⟨⟨(R u66 Z480 66),Z6815,(R u66 Z480 66),(R u66 Z480 66)⟩,(R u71 Z2016 71),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5096⟩,⟨⟨Z799,(R Z7598 u31 31),Z799,Z799⟩,(R u36 Z2247 36),Z3761,(R Z5269 u22 22)⟩,⟨(R u71 Z1163 71),Z2489,(R Z4774 u22 22),(R Z5391 u26 26)⟩,⟨(R u36 Z1723 36),Z2694,(R Z4919 u14 14),(R Z5567 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u36 Z1823 36),Z2764,(R (R Z4948 u14 14) u26 26)⟩,⟨⟨Z573,Z6875,Z573,Z573⟩,(R Z2082 u100 100),(R u128 Z3103 128),Z5166⟩,⟨⟨Z948,(R Z7772 u31 31),Z948,Z948⟩,Z2278,Z3828,(R Z5316 u26 26)⟩,⟨(R u121 Z1265 121),(R (R Z2607 u118 118) u122 122),(R Z4799 u29 29),(R Z5420 u29 29)⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5854,(R u66 Z291 66),(R u66 Z291 66)⟩,(R u36 Z1839 36),Z2864,(R Z5036 u14 14)⟩,⟨⟨Z629,(R Z7198 u16 16),Z629,Z629⟩,(R (R Z2187 u110 110) u122 122),Z3355,(R (R Z5199 u22 22) u26 26)⟩,⟨⟨Z1008,Z7824,Z1008,Z1008⟩,Z2339,Z3880,(R (R Z5336 u26 26) u29 29)⟩,⟨(R Z1392 u92 92),Z2655,Z4859,Z5468⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z6780 u16 16),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1957,(R u128 Z2924 128),(R Z5081 u26 26)⟩,⟨⟨(R u71 Z739 71),(R Z7470 u16 16),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2233,Z3712,(R Z5218 u22 22)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2448 u127 127),(R Z4752 u26 26),(R Z5377 u26 26)⟩,⟨(R (R Z1497 u94 94) u125 125),Z2675,Z4891,Z5494⟩⟩,⟨⟨⟨(R u66 Z484 66),(R Z6835 u24 24),(R u66 Z484 66),(R u66 Z484 66)⟩,(R u71 Z2022 71),(R u57 Z3021 57),(R Z5105 u29 29)⟩,⟨⟨(R Z809 u96 96),Z7625,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u36 Z2251 36),Z3776,(R Z5274 u22 22)⟩,⟨(R u71 Z1171 71),(R Z2502 u110 110),(R Z4778 u22 22),(R Z5395 u26 26)⟩,⟨Z1755,Z2703,(R (R Z4926 u14 14) u22 22),Z5718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5750,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1765,(R Z2715 u100 100),(R (R Z4933 u14 14) u22 22)⟩,⟨⟨Z529,(R Z6854 u31 31),Z529,Z529⟩,(R u36 Z2042 36),(R u57 Z3032 57),(R Z5113 u29 29)⟩,⟨⟨(R u66 Z902 66),(R Z7705 u24 24),(R u66 Z902 66),(R u66 Z902 66)⟩,(R u36 Z2256 36),Z3786,(R Z5286 u22 22)⟩,⟨Z1212,(R u121 Z2535 121),(R (R Z4785 u26 26) u29 29),(R Z5401 u26 26)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z5799,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,(R u36 Z1828 36),(R Z2771 u125 125),(R Z4956 u14 14)⟩,⟨⟨Z585,Z6883,Z585,Z585⟩,(R u121 Z2112 121),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z5178⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R Z7787 u31 31),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,(R Z2289 u100 100),Z3835,(R Z5321 u26 26)⟩,⟨(R (R Z1339 u94 94) u122 122),Z2613,Z4806,(R Z5426 u29 29)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5866,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1899,(R Z2877 u127 127),(R Z5065 u22 22)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z7265,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z2198,Z3644,(R (R Z5204 u22 22) u26 26)⟩,⟨⟨(R Z1018 u92 92),Z7829,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R Z2347 u125 125),Z3885,(R Z5365 u26 26)⟩,⟨(R u28 Z1404 28),Z2663,Z4868,Z5475⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z6789 u16 16),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1975 u110 110) u118 118),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5086 u26 26)⟩,⟨⟨(R u71 Z748 71),(R Z7490 u24 24),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2240,Z3735,(R (R Z5230 u22 22) u29 29)⟩,⟨(R Z1123 u94 94),Z2459,Z4762,(R Z5383 u26 26)⟩,⟨(R (R Z1602 u96 96) u127 127),(R u36 Z2680 36),(R (R Z4907 u14 14) u29 29),Z5501⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5759,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R Z2740 u54 54) u61 61),(R (R Z4941 u14 14) u26 26)⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z6861,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,Z2059,(R u121 Z3048 121),Z5150⟩,⟨⟨(R u66 Z906 66),(R Z7714 u24 24),(R u66 Z906 66),(R u66 Z906 66)⟩,(R u36 Z2260 36),Z3803,(R Z5292 u22 22)⟩,⟨Z1227,Z2570,(R Z4791 u26 26),(R Z5406 u26 26)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u14 14) u22 22),Z5809,(R (R (R Z268 u2 2) u14 14) u22 22),(R (R (R Z268 u2 2) u14 14) u22 22)⟩,(R u36 Z1832 36),(R u63 Z2830 63),(R Z4964 u14 14)⟩,⟨⟨Z594,Z7014,Z594,Z594⟩,(R (R Z2157 u46 46) u58 58),(R u128 (R u126 Z3304 126) 128),Z5185⟩,⟨⟨(R u28 Z978 28),Z7798,(R u28 Z978 28),(R u28 Z978 28)⟩,(R Z2294 u100 100),Z3859,(R Z5325 u26 26)⟩,⟨Z1379,Z2638,Z4810,Z5455⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6749 u16 16),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R Z1919 u69 69) u97 97),(R (R (R Z2902 u24 24) u54 54) u64 64),(R Z5071 u22 22)⟩,⟨⟨Z689,(R (R Z7414 u16 16) u31 31),Z689,Z689⟩,Z2217,Z3663,(R Z5211 u22 22)⟩,⟨⟨(R Z1022 u92 92),Z7844,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u63 Z2407 63),(R (R Z4734 u14 14) u22 22),(R Z5369 u26 26)⟩,⟨(R u28 Z1414 28),Z2667,Z4876,Z5479⟩⟩,⟨⟨⟨(R u66 Z477 66),(R Z6807 u24 24),(R u66 Z477 66),(R u66 Z477 66)⟩,(R u71 Z2010 71),(R u121 Z2961 121),Z5093⟩,⟨⟨Z788,Z7563,Z788,Z788⟩,(R u36 Z2244 36),Z3758,(R Z5262 u22 22)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z4768 u22 22) u26 26),(R Z5387 u26 26)⟩,⟨(R u1 Z1672 1),(R u36 Z2685 36),(R Z4913 u14 14),(R Z5546 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5777,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u36 Z1820 36),(R Z2745 u61 61),(R (R Z4945 u14 14) u26 26)⟩,⟨⟨(R u28 Z556 28),Z6867,(R u28 Z556 28),(R u28 Z556 28)⟩,(R Z2077 u100 100),Z3071,Z5160⟩,⟨⟨(R u66 Z910 66),(R Z7730 u24 24),(R u66 Z910 66),(R u66 Z910 66)⟩,Z2271,Z3823,(R Z5308 u22 22)⟩,⟨(R Z1234 u96 96),(R (R Z2586 u54 54) u58 58),(R Z4795 u26 26),(R Z5412 u26 26)⟩⟩,⟨⟨⟨Z288,Z5844,Z288,Z288⟩,(R u36 Z1836 36),Z2855,(R (R Z4974 u14 14) u29 29)⟩,⟨⟨(R Z598 u92 92),(R Z7098 u31 31),(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z2183 u110 110) u122 122),Z3337,(R (R (R Z5194 u22 22) u26 26) u29 29)⟩,⟨⟨Z1000,Z7810,Z1000,Z1000⟩,(R (R Z2319 u46 46) u61 61),Z3863,(R (R Z5333 u26 26) u29 29)⟩,⟨(R Z1389 u92 92),Z2646,Z4852,Z5465⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6760,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1945 u46 46) u54 54),Z2914,(R Z5078 u26 26)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z7457 u16 16) u31 31),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z2223,Z3707,(R Z5215 u22 22)⟩,⟨⟨Z1058,Z7849,Z1058,Z1058⟩,Z2434,(R Z4741 u14 14),(R Z5374 u26 26)⟩,⟨Z1487,(R u36 Z2672 36),Z4885,Z5486⟩⟩,⟨⟨⟨(R u66 Z481 66),(R Z6831 u24 24),(R u66 Z481 66),(R u66 Z481 66)⟩,(R u71 Z2018 71),Z3018,Z5098⟩,⟨⟨(R Z805 u96 96),(R Z7601 u31 31),(R Z805 u96 96),(R Z805 u96 96)⟩,Z2248,Z3762,(R Z5271 u22 22)⟩,⟨(R u71 Z1165 71),(R u128 Z2497 128),(R Z4775 u22 22),(R Z5392 u26 26)⟩,⟨(R u36 Z1724 36),Z2696,(R (R (R Z4921 u14 14) u22 22) u26 26),(R Z5572 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z5791,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u36 Z1824 36),(R (R Z2766 u118 118) u125 125),(R (R Z4949 u14 14) u26 26)⟩,⟨⟨Z576,Z6876,Z576,Z576⟩,Z2083,(R u128 Z3114 128),Z5169⟩,⟨⟨Z950,(R Z7777 u31 31),Z950,Z950⟩,Z2280,Z3829,(R Z5317 u26 26)⟩,⟨(R u121 Z1268 121),(R (R Z2608 u118 118) u122 122),Z4802,(R Z5421 u29 29)⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5855,(R u66 Z292 66),(R u66 Z292 66)⟩,(R u36 Z1844 36),(R Z2872 u127 127),(R Z5042 u14 14)⟩,⟨⟨Z635,(R Z7199 u16 16),Z635,Z635⟩,(R (R Z2188 u110 110) u122 122),Z3375,(R (R Z5200 u22 22) u26 26)⟩,⟨⟨Z1009,Z7825,Z1009,Z1009⟩,(R (R Z2342 u110 110) u125 125),Z3881,(R (R Z5337 u26 26) u29 29)⟩,⟨Z1393,Z2658,Z4861,Z5469⟩⟩,⟨⟨⟨(R u71 Z367 71),(R (R Z6784 u16 16) u31 31),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1963,(R Z2927 u118 118),(R Z5082 u26 26)⟩,⟨⟨(R u71 Z740 71),(R Z7483 u16 16),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2236,Z3713,(R Z5219 u22 22)⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z2450 u127 127),Z4753,(R Z5378 u26 26)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u36 Z2676 36),Z4892,Z5495⟩⟩,⟨⟨⟨Z485,(R Z6848 u31 31),Z485,Z485⟩,(R u71 Z2023 71),(R u57 Z3022 57),(R Z5106 u29 29)⟩,⟨⟨(R Z810 u96 96),Z7628,(R Z810 u96 96),(R Z810 u96 96)⟩,Z2252,Z3778,(R Z5275 u22 22)⟩,⟨(R u71 Z1172 71),Z2507,(R Z4780 u22 22),(R Z5397 u26 26)⟩,⟨(R u66 Z1756 66),Z2705,(R (R Z4927 u14 14) u22 22),Z5732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5754,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u36 Z1773 36),(R Z2716 u100 100),(R (R Z4934 u14 14) u22 22)⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z6856,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,Z2044,(R u57 Z3034 57),Z5141⟩,⟨⟨Z903,(R Z7707 u24 24),Z903,Z903⟩,(R u36 Z2257 36),Z3787,(R Z5288 u22 22)⟩,⟨Z1220,(R u121 Z2538 121),(R Z4788 u26 26),(R Z5403 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5800,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u36 Z1829 36),Z2825,(R Z4959 u14 14)⟩,⟨⟨Z587,(R Z6962 u31 31),Z587,Z587⟩,(R u121 Z2115 121),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z5180⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R Z7789 u31 31),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R Z2290 u100 100),Z3837,(R Z5322 u26 26)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z2632,Z4807,(R Z5428 u29 29)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5869,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1900,Z2878,(R Z5066 u22 22)⟩,⟨⟨Z679,Z7267,Z679,Z679⟩,Z2207,Z3653,(R (R Z5205 u22 22) u26 26)⟩,⟨⟨Z1019,Z7831,Z1019,Z1019⟩,Z2401,(R Z4269 u26 26),(R Z5366 u26 26)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z2664,Z4869,Z5476⟩⟩,⟨⟨⟨(R u1 Z395 1),(R Z6795 u24 24),(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1976 u110 110) u118 118),(R u121 Z2955 121),(R Z5088 u29 29)⟩,⟨⟨(R u71 Z749 71),Z7496,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2241,Z3737,(R (R Z5231 u22 22) u29 29)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z2475 u46 46) u64 64),Z4763,(R Z5384 u26 26)⟩,⟨(R (R Z1603 u96 96) u127 127),Z2681,(R Z4910 u14 14),Z5503⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5770,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R Z2741 u54 54) u61 61),(R (R Z4942 u14 14) u26 26)⟩,⟨⟨Z546,Z6864,Z546,Z546⟩,Z2070,(R u121 Z3058 121),Z5152⟩,⟨⟨(R u66 Z907 66),(R Z7723 u24 24),(R u66 Z907 66),(R u66 Z907 66)⟩,Z2261,Z3805,(R Z5296 u22 22)⟩,⟨(R Z1230 u96 96),(R (R Z2581 u54 54) u58 58),(R Z4792 u26 26),(R Z5408 u26 26)⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5818,(R u66 Z285 66),(R u66 Z285 66)⟩,(R u36 Z1833 36),(R u63 Z2836 63),(R (R Z4968 u14 14) u29 29)⟩,⟨⟨(R Z595 u92 92),(R Z7038 u16 16),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z2159 u46 46) u58 58),(R u128 (R (R Z3315 u96 96) u127 127) 128),Z5188⟩,⟨⟨(R u28 Z984 28),Z7799,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2295,Z3860,(R (R Z5330 u26 26) u29 29)⟩,⟨Z1384,Z2642,Z4811,Z5457⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6755 u31 31),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1920 u69 69) u97 97),(R (R Z2903 u24 24) u64 64),(R Z5073 u26 26)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z7435 u16 16) u24 24) u31 31),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z2219,Z3672,(R Z5212 u22 22)⟩,⟨⟨Z1023,Z7845,Z1023,Z1023⟩,(R u63 Z2413 63),(R (R Z4735 u14 14) u26 26),(R Z5370 u26 26)⟩,⟨(R u28 (R Z1418 u26 26) 28),Z2668,Z4880,Z5481⟩⟩,⟨⟨⟨Z478,(R Z6809 u31 31),Z478,Z478⟩,(R u71 Z2012 71),(R u121 Z2962 121),Z5094⟩,⟨⟨Z795,(R Z7584 u24 24),Z795,Z795⟩,Z2245,Z3759,(R Z5264 u22 22)⟩,⟨(R u71 Z1158 71),Z2487,(R Z4769 u22 22),(R Z5388 u26 26)⟩,⟨Z1712,(R u36 Z2686 36),(R Z4914 u14 14),(R Z5549 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z5779,(R u66 Z87 66),(R u66 Z87 66)⟩,(R u36 Z1821 36),Z2757,(R (R Z4946 u14 14) u26 26)⟩,⟨⟨(R u28 Z560 28),Z6868,(R u28 Z560 28),(R u28 Z560 28)⟩,(R Z2078 u100 100),(R u28 Z3091 28),Z5162⟩,⟨⟨(R Z912 u81 81),(R Z7769 u31 31),(R Z912 u81 81),(R Z912 u81 81)⟩,Z2272,Z3826,(R Z5310 u22 22)⟩,⟨Z1235,Z2589,(R Z4796 u26 26),(R Z5413 u26 26)⟩⟩,⟨⟨⟨Z289,Z5850,Z289,Z289⟩,(R u36 Z1837 36),Z2858,(R (R Z4975 u14 14) u29 29)⟩,⟨⟨Z599,Z7154,Z599,Z599⟩,(R (R Z2185 u110 110) u122 122),Z3352,(R (R Z5197 u22 22) u26 26)⟩,⟨⟨Z1003,Z7813,Z1003,Z1003⟩,(R (R Z2320 u46 46) u61 61),Z3868,(R (R Z5334 u26 26) u29 29)⟩,⟨(R Z1390 u92 92),Z2647,Z4855,Z5466⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6761,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1950 u46 46) u54 54),(R u128 Z2921 128),(R Z5079 u26 26)⟩,⟨⟨(R u71 Z733 71),(R (R Z7458 u16 16) u31 31),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2224,Z3708,(R Z5216 u22 22)⟩,⟨⟨Z1064,Z7850,Z1064,Z1064⟩,Z2438,(R Z4749 u14 14),(R Z5375 u26 26)⟩,⟨(R (R Z1495 u94 94) u125 125),Z2673,Z4886,Z5488⟩⟩,⟨⟨⟨Z482,(R Z6832 u24 24),Z482,Z482⟩,(R u71 Z2019 71),(R u63 (R u57 Z3019 57) 63),Z5099⟩,⟨⟨(R Z807 u96 96),(R Z7602 u31 31),(R Z807 u96 96),(R Z807 u96 96)⟩,Z2249,Z3763,(R Z5272 u22 22)⟩,⟨(R u71 Z1167 71),(R u128 Z2499 128),(R Z4776 u22 22),(R Z5393 u26 26)⟩,⟨(R u36 Z1726 36),Z2699,(R (R Z4922 u14 14) u22 22),(R Z5579 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),Z5793,(R Z162 u2 2),(R Z162 u2 2)⟩,(R u36 Z1825 36),(R (R Z2767 u118 118) u125 125),(R (R Z4950 u14 14) u26 26)⟩,⟨⟨Z577,Z6877,Z577,Z577⟩,(R u57 Z2086 57),(R (R Z3121 u92 92) u122 122),Z5170⟩,⟨⟨Z952,(R Z7778 u31 31),Z952,Z952⟩,Z2281,Z3830,(R Z5318 u26 26)⟩,⟨(R u121 Z1274 121),(R Z2610 u122 122),Z4803,(R Z5423 u29 29)⟩⟩,⟨⟨⟨Z293,Z5857,Z293,Z293⟩,Z1871,(R Z2873 u127 127),(R Z5045 u14 14)⟩,⟨⟨Z641,(R Z7258 u31 31),Z641,Z641⟩,Z2189,Z3413,(R (R Z5201 u22 22) u26 26)⟩,⟨⟨Z1012,Z7826,Z1012,Z1012⟩,(R (R Z2344 u110 110) u125 125),Z3882,(R (R Z5338 u26 26) u29 29)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z2660,Z4864,Z5470⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z6785 u16 16),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1971 u110 110) u118 118),(R u57 Z2939 57),(R Z5083 u26 26)⟩,⟨⟨(R u71 Z742 71),(R Z7484 u16 16),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2237,Z3716,(R Z5220 u22 22)⟩,⟨Z1103,(R Z2451 u127 127),(R Z4754 u29 29),(R Z5379 u26 26)⟩,⟨Z1590,Z2677,(R (R Z4904 u14 14) u22 22),Z5496⟩⟩,⟨⟨⟨(R u66 Z486 66),(R Z6849 u31 31),(R u66 Z486 66),(R u66 Z486 66)⟩,Z2024,(R u63 (R u57 Z3029 57) 63),(R Z5107 u29 29)⟩,⟨⟨(R u1 Z819 1),Z7629,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u36 Z2253 36),Z3780,(R Z5277 u22 22)⟩,⟨(R u71 Z1174 71),(R u57 Z2509 57),(R Z4781 u22 22),(R Z5398 u26 26)⟩,⟨(R u66 Z1757 66),Z2707,(R (R Z4928 u14 14) u22 22),Z5736⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21507 ok21507)
