import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s39113 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260747) (lf 7453277321781414592534) (lf 90117)) (node (lf 55528894341157) (lf 1117021359777448042) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 1035926877187407924) (lf 15235326147) (lf 15235326147)) (node (lf 15369789605) (lf 8634085152666482901082) (lf 15369789605) (lf 15369789605))) (node (node (lf 11342585993) (lf 3416479) (lf 7453232291282698944544) (lf 11342585993)) (node (lf 97318121808009) (lf 1035930175722176540) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410282221763) (lf 1144014369366540342) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929895) (lf 7010510420318724866056) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940557) (lf 963864887586111532) (lf 6494019617145101828134) (lf 14026940557)) (node (lf 1450033) (lf 6715389554328785485864) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1116994970223018042) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 8781325796003048243212) (lf 17114800375) (lf 17114800375))) (node (node (lf 32437673631771) (lf 9060384840) (lf 8781541988576371720240) (lf 32437673631771)) (node (lf 450613) (lf 9150611973642008690728) (lf 450613) (lf 450613)) (node (lf 120410684874907) (lf 1117004865827668044) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 7305604288900155785236) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3244383) (lf 8781532967083465801750) (lf 1204359)) (node (lf 125906229502117) (lf 1026913080728420380) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311491) (lf 8043744285419708792884) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577847527) (lf 8855491120846208843872) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787525) (lf 102258473926667) (lf 7305793446681575456800) (lf 112709673787525)) (node (lf 129205167038635) (lf 981896874993221660) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 8412679167994082541622) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 8781442887394336833544) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013707411) (lf 98965375320116) (lf 7674728331454972461094) (lf 12013707411)) (node (lf 797232803100295312) (lf 8855247895680004816936) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 9372026955618059157562) (lf 1761367) (lf 1761367)) (node (lf 69826975227999) (lf 7674566187574735667212) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 18143888236565) (lf 1008918476045942860) (lf 7969885257028256448574) (lf 18143888236565)) (node (lf 1414164371814629402) (lf 837764094328520748) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 1035945568885194836) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 7231916391796985692180) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3359083) (lf 6272613645666841002010) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1116987273641295900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 9150593965840568942644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504023721) (lf 5682227753418909384712) (lf 15504023721) (lf 15504023721))) (node (node (lf 647199) (lf 128649974218763) (lf 936836689732173856) (lf 647199)) (node (lf 11879686315) (lf 139646433132572) (lf 11879686315) (lf 11879686315)) (node (lf 7449731143) (lf 8486529194683838267446) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 7674755336560062316552) (lf 1974385) (lf 1974385))) (node (node (lf 98966046916740) (lf 1116991672963498036) (lf 7305703380186586021930) (lf 98966046916740)) (node (lf 12282388627) (lf 9371783751342576058408) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 1008923970718318664) (lf 118211661586583) (lf 118211661586583)) (node (lf 3252619) (lf 7010555458514021908492) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 136348502523988) (lf 7674755369545411149892) (lf 6375858207)) (node (lf 8523341883) (lf 1080958476085788716) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018385) (lf 1144037459110920276) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 8781541973183208931348) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3539313) (lf 7231979445490303877146) (lf 73735)) (node (lf 26940786663461) (lf 100060390408220) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852101) (lf 8264979114614571089974) (lf 48933703852101) (lf 48933703852101)) (node (lf 58830516477995) (lf 5903651732698609958920) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695919) (lf 1008898684568207400) (lf 7453340379872779288612) (lf 1695919)) (node (lf 4228243499) (lf 1144037459110920220) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 102260219117626) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 7231790286609372577804) (lf 2023603) (lf 2023603))) (node (node (lf 10805764245) (lf 1080963973643681803) (lf 972870984309342250) (lf 10805764245)) (node (lf 3691307031) (lf 1026913080728780840) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769429) (lf 1080990361923141704) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 7969885229540465754124) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 1117012563415990362) (lf 1071971067906211920) (lf 1335331)) (node (lf 9371806279240076607646) (lf 819754093865517108) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15504023779) (lf 8265123247394833252438) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 6272631657866327261206) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 7231979443291280621590) (lf 155659)) (node (lf 88255274414894044227608580) (lf 1144050653854679160) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161633475) (lf 918833285667848244) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 9150612001129799385178) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 3441023) (lf 7231916398394055458848) (lf 352267)) (node (lf 792726454291169416) (lf 112155286896668) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129207314768067) (lf 8633995060882726027318) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897071) (lf 7674593206973476683784) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879587985) (lf 1144008872412823596) (lf 7453277330577507614758) (lf 11879587985)) (node (lf 62125695672361) (lf 8486276985408123666472) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 9371909862027747311674) (lf 14430134467) (lf 14430134467)) (node (lf 17114783975) (lf 7010456379322219577356) (lf 17114783975) (lf 17114783975))) (node (node (lf 85231410240267290920763402) (lf 123151745351691) (lf 8781560002974881234992) (lf 85231410240267290920763402)) (node (lf 991287) (lf 9372062974519473537064) (lf 991287) (lf 991287)) (node (lf 120410617757850) (lf 8855419052257054507084) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277083) (lf 6272613642368306118676) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3514795) (lf 891795195900248086) (lf 1335435)) (node (lf 8412526040113757855906) (lf 1144006672784883740) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026932878448541828) (lf 9150548929844295155764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 9372063005305799114848) (lf 16577781927) (lf 16577781927))) (node (node (lf 918813498284261508) (lf 112159514787868) (lf 882793494203629600) (lf 918813498284261508)) (node (lf 8633913991695816810634) (lf 1053954470104891420) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114362968260748) (lf 9150548930943806783542) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411994831) (lf 7674701293364533772296) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161207443) (lf 981883683873701940) (lf 7674737338654227218470) (lf 14161207443)) (node (lf 1080961229026295952) (lf 819747495990444072) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106488855) (lf 1080976068271767624) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563509310) (lf 6493992581253686394892) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1946378253) (lf 119855827861588) (lf 7969903271426765963326) (lf 1946378253)) (node (lf 12819325083) (lf 9371783753541599313964) (lf 12819325083) (lf 12819325083)) (node (lf 53332690001951) (lf 1144031961552699476) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 7969786154746709934100) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3539307) (lf 7453205266386399789082) (lf 4630814725)) (node (lf 100617059377319) (lf 918833285130780700) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044291) (lf 8634112153373526245428) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712081637) (lf 6493884492663606050824) (lf 16712081637) (lf 16712081637))) (node (node (lf 1187975) (lf 136348770959388) (lf 7305658340891777351716) (lf 1187975)) (node (lf 11611234445) (lf 1117010363385823260) (lf 11611234445) (lf 11611234445)) (node (lf 16040730831) (lf 9371972910223507357750) (lf 16040730831) (lf 16040730831)) (node (lf 202317723467824) (lf 7969930263337716285448) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10256777044238822162438) (lf 100064618414134) (lf 8781442906086034505770) (lf 10256777044238822162438)) (node (lf 3557187621) (lf 1008898681950765096) (lf 3557187621) (lf 3557187621)) (node (lf 1108004270019068054) (lf 1080981565829988424) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3482023) (lf 7674638245168773726220) (lf 3482023) (lf 3482023))) (node (node (lf 12819112095) (lf 981902375571374166) (lf 8781623064364780814404) (lf 12819112095)) (node (lf 105015911309487) (lf 9150548925446248644652) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709622460577) (lf 1117018059967332436) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309881) (lf 972858889681436692) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1122439) (lf 3473779) (lf 8781505947684724785178) (lf 1122439)) (node (lf 26940786663433) (lf 981884780365135900) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101460473106039095364) (lf 8855274924974350483510) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1630361895557480490) (lf 7231844327605877866504) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731789) (lf 1035920282600914984) (lf 7305793448880598712356) (lf 2214731789)) (node (lf 7449600047) (lf 1144039658134208540) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 1053944574500208698) (lf 132506252353741) (lf 132506252353741)) (node (lf 135255098540210) (lf 7969660049559096819724) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14563942551) (lf 102263910105146) (lf 7453340386469849055280) (lf 14563942551)) (node (lf 105015642841239) (lf 1116985074618368040) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900403601495457864) (lf 1117021358502264904) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293455) (lf 909804096851623948) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 1035951068658057312) (lf 11208532131) (lf 11208532131)) (node (lf 401441) (lf 8412535051706494795828) (lf 401441) (lf 401441)) (node (lf 15772475619) (lf 9371927891819419615318) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 7969732112650693017622) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 7969849206241004863510) (lf 548883)) (node (lf 125905692565667) (lf 819747494782369820) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530236715075) (lf 981883680853753908) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400242012121219142) (lf 9150639022727563657306) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1400971) (lf 9060286475) (lf 8781442900588476366880) (lf 1400971)) (node (lf 58827831877675) (lf 123151745351708) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 1008906378532257846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110620845065368920025317422) (lf 6494019600652427411464) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1204243) (lf 837768490630152203) (lf 7231979452087373643814) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 7527082322370501181480) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 981902380672499858) (lf 9150611983537613340730) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 6051252709085342334988) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407194820755) (lf 128651921014856) (lf 8781623053369664536624) (lf 120407194820755)) (node (lf 8120606761) (lf 6863008545114027376684) (lf 8120606761) (lf 8120606761)) (node (lf 745549) (lf 9150611993433217990732) (lf 745549) (lf 745549)) (node (lf 3178785) (lf 7453205263087864905748) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3457381) (lf 909809594409762838) (lf 1597603)) (node (lf 8412526040113757855876) (lf 94562832187420) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 8486484157588052852788) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 9150639029324633423974) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 139275) (lf 119852807454731) (lf 7969885240535582031904) (lf 139275)) (node (lf 26941055131685) (lf 117653516222492) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 8486484158687564480566) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452495) (lf 7305793433487435923464) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220629) (lf 1026919680147488820) (lf 7969903258232626429990) (lf 1220629)) (node (lf 3959857203) (lf 8412535045109425029160) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 123151745450056) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114775742) (lf 7969732107153134878732) (lf 17114775742) (lf 17114775742))) (node (node (lf 2214846487) (lf 123154631229524) (lf 936853182406590526) (lf 2214846487)) (node (lf 105015911211163) (lf 918828887621337132) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364418639) (lf 1080983764853276756) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 7969849205141493235732) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 7453232287984164061210) (lf 13221568645)) (node (lf 127005875298467) (lf 1008905279020367900) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575865442438) (lf 8855491096656953032756) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136355549855972) (lf 5903624711100845686792) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1302667) (lf 819747500218302504) (lf 7453250307880231714852) (lf 1302667)) (node (lf 11611185293) (lf 1080983764853276700) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 9371981917422762115126) (lf 1712209) (lf 1712209)) (node (lf 16174948529) (lf 5534689831825006821388) (lf 16174948529) (lf 16174948529))) (node (node (lf 12282159251) (lf 963870384875814966) (lf 8781505956480817807402) (lf 12282159251)) (node (lf 12148170917) (lf 1144006672785145896) (lf 12148170917) (lf 12148170917)) (node (lf 1777753) (lf 1053962166686400584) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 7453340366678639755276) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 1008923973604081750) (lf 8781587036667273412678) (lf 1318945)) (node (lf 140200551866527) (lf 8855446056262632734764) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709555343520) (lf 1117019159478976596) (lf 123709555343520) (lf 123709555343520)) (node (lf 3473723) (lf 7969687076654419230742) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122313) (lf 3375481) (lf 7969885237237047148570) (lf 1122313)) (node (lf 2751766537) (lf 1053942375476805660) (lf 2751766537) (lf 2751766537)) (node (lf 58829979623499) (lf 963870381587365942) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411765419) (lf 7969714090555602108424) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 1080956278606266408) (lf 7453376408669798318116) (lf 3288473609)) (node (lf 16040468655) (lf 1144040757645852700) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670284) (lf 8855355991966666555450) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147479) (lf 6051207673089068548108) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563844233) (lf 1053944576715079738) (lf 7305793455477668479024) (lf 14563844233)) (node (lf 135802505322647) (lf 9150548923247225389096) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272279) (lf 1144050653250650184) (lf 15101272279) (lf 15101272279)) (node (lf 3195157) (lf 6493929535256949604372) (lf 3195157) (lf 3195157))) (node (node (lf 15235080355) (lf 1035953267681312868) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 9150404814656219037748) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 9150611998930776129622) (lf 15772442787) (lf 15772442787)) (node (lf 3293511) (lf 747680007824130070) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 7453367393773962166294) (lf 1138821)) (node (lf 125905692598437) (lf 92364614205468) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530505183301) (lf 1053941275965423668) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563297027211302) (lf 8634112177562782056544) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 80999653353768227677749252) (lf 98959536390155) (lf 7674701306558673305632) (lf 80999653353768227677749252)) (node (lf 90068884532266470469812234) (lf 131948912115740) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 1080963973643927606) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090855) (lf 7305703361494888349704) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5570256915) (lf 918833289090400308) (lf 855775194974240806) (lf 5570256915)) (node (lf 97318390276241) (lf 8264952085320225423400) (lf 97318390276241) (lf 97318390276241)) (node (lf 5973385237) (lf 9371981919621785370682) (lf 5973385237) (lf 5973385237)) (node (lf 206716307161176) (lf 7010483400919983849484) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 981871590588432522) (lf 139647037456456) (lf 7969876249829001691198) (lf 981871590588432522)) (node (lf 34638576115755) (lf 8633895976193365557292) (lf 34638576115755) (lf 34638576115755)) (node (lf 794653) (lf 9372062994310682837068) (lf 794653) (lf 794653)) (node (lf 3178789) (lf 6494019607249497178132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3408231) (lf 972859989193064470) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 1008900880973791260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151012419) (lf 9371927873127721943092) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805189808295) (lf 9372026982006338224234) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253963) (lf 123154631229468) (lf 7969903254934091546656) (lf 253963)) (node (lf 1351106279510458404) (lf 126450682986524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 9371927874227233570870) (lf 5302214727) (lf 5302214727)) (node (lf 8855513644349823500462) (lf 7453376393276635529224) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046450943836164) (lf 1035926879670681652) (lf 936839988267057190) (lf 10182981046450943836164)) (node (lf 12148170915) (lf 9150404808059149271080) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 131948912214088) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 7305676342096147333132) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 128649974677515) (lf 1071961172301561918) (lf 4228112411)) (node (lf 1482925) (lf 981879282807242796) (lf 1482925) (lf 1482925)) (node (lf 105785658228184424395685918) (lf 1035951066443415636) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522861) (lf 7969876226739257507860) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 7010555466210603302938) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 1080962874132037660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 837769591081353270) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549855912) (lf 7305586267904576503816) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 1433735) (lf 92368037019688) (lf 7453277329477995986980) (lf 1433735)) (node (lf 3288719399) (lf 1035951066443415580) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 9150666024534118629430) (lf 62128917192777) (lf 62128917192777)) (node (lf 811059) (lf 6124985642184786214924) (lf 811059) (lf 811059))) (node (node (lf 14429905047) (lf 1035927978913873974) (lf 7674755355251759988778) (lf 14429905047)) (node (lf 1499191) (lf 9150503887250951602216) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 1117015860944044104) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178765) (lf 7453367388276404027404) (lf 3178765) (lf 3178765))) (node (node (lf 10625756950164884652048) (lf 1144031961552699403) (lf 8781587038866296668234) (lf 10625756950164884652048)) (node (lf 1144019321196298414) (lf 9372062976718496792620) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 7181475939) (lf 1144042956669141076) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 7231844335302459260950) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605864921497911300) (lf 3473785) (lf 972862188216320026) (lf 79791760605864921497911300)) (node (lf 11342766245) (lf 102260219002908) (lf 11342766245) (lf 11342766245)) (node (lf 99740291233317385855918090) (lf 1035927976699035702) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857655943338) (lf 7453223270889304653832) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5436219409) (lf 1144006672784883723) (lf 7969903257133114802212) (lf 5436219409)) (node (lf 12819226791) (lf 1117024657037197340) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670224) (lf 1008908577555513402) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523800631) (lf 7305586270103599759372) (lf 8523800631) (lf 8523800631))) (node (node (lf 118757323341960) (lf 1116994971498381370) (lf 8781532981377116962864) (lf 118757323341960)) (node (lf 1107989974220161174) (lf 9150566937645734903848) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1794139) (lf 1026932871938080844) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 6125012668180596998164) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 1144039658738401380) (lf 1351717) (lf 1351717)) (node (lf 97322144410151951708749891) (lf 98961684234292) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 195719848542276) (lf 9371999949413457674326) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490121) (lf 8781415873493153955862) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 7674638250666331865110) (lf 155653)) (node (lf 88253503491431971867082756) (lf 1117024657037197323) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 1080962874132201524) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 8855446081551400173658) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 756683911430455428) (lf 3359103) (lf 6494019613846566944800) (lf 756683911430455428)) (node (lf 11879653541) (lf 1080966172666970140) (lf 11879653541) (lf 11879653541)) (node (lf 129206375243971) (lf 918834385179476022) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574827) (lf 7231871349203642138632) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805715081) (lf 981879286095626284) (lf 7453250308979743342630) (lf 10805715081)) (node (lf 3288719405) (lf 774711499716657192) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 1144016568389894202) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 6051225687487578062860) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738724379) (lf 117656804573256) (lf 7674755358550294872112) (lf 50031738724379)) (node (lf 3691421737) (lf 9150620980841263448104) (lf 3691421737) (lf 3691421737)) (node (lf 14698561738) (lf 1144026463994544204) (lf 14698561738) (lf 14698561738)) (node (lf 3162395) (lf 7453178241490100633620) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3277151) (lf 7453376400973216923670) (lf 1335431)) (node (lf 125905692565637) (lf 1053934678895296540) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 8412679166894570913844) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 9371999954911015813216) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552868493) (lf 4832067595) (lf 7453367399271520305184) (lf 112711552868493)) (node (lf 129204361715875) (lf 1008918473160097820) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724033677) (lf 8486466144289054965814) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735759) (lf 7231979435594699227144) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161191059) (lf 963869285364187188) (lf 7969876236634862157862) (lf 14161191059)) (node (lf 1080961229026328744) (lf 9150395800859894513704) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232775721043) (lf 9372062984415078187066) (lf 52232775721043) (lf 52232775721043)) (node (lf 69826438225983) (lf 7969714092754625363980) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236557) (lf 1026932874287022156) (lf 891817186132803646) (lf 18143888236557)) (node (lf 1414164371814563866) (lf 7896044227642150830124) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034767) (lf 1053959967663112276) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211559) (lf 7305703368091958116372) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3391851) (lf 7010483408616565243930) (lf 4630618117)) (node (lf 96218610196643) (lf 1144008871808172060) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217821735768226848774) (lf 8486529193584326639668) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712081639) (lf 5903588682303826657288) (lf 16712081639) (lf 16712081639))) (node (node (lf 647215) (lf 128652189450268) (lf 8781587015776552484896) (lf 647215)) (node (lf 97318390292621) (lf 981902372551442460) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 8634103147273783115830) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 7969903241739952013320) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 1144013270459334708) (lf 7453277332776530870314) (lf 1237015)) (node (lf 12550824099) (lf 918826688061177896) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 1026938369496236104) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 7231916387398939181068) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550798358) (lf 136347495596043) (lf 7969930296323065118788) (lf 86441664369572614550798358)) (node (lf 8523341879) (lf 1116987273641623596) (lf 8523341879) (lf 8523341879)) (node (lf 53332690018337) (lf 1035953265466703956) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473717) (lf 7674755343157132083220) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3359091) (lf 7453340374375221149722) (lf 188423)) (node (lf 2751782949) (lf 918834384642424860) (lf 2751782949) (lf 2751782949)) (node (lf 44535120437257) (lf 8412553067204515938358) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098570) (lf 7453178234893030866952) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7600842271574581133446) (lf 1026913083077722152) (lf 7969849213937586257956) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 1035953265466703900) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 1008908577555415098) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 7305577262904345001996) (lf 1859795) (lf 1859795))) (node (node (lf 10134659209) (lf 1116992772206690358) (lf 8781623050071129653290) (lf 10134659209)) (node (lf 30239992635415) (lf 1035920280117739560) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 1117019159478976584) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 8781541968785162420236) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 1117012563684425818) (lf 1071975465952723032) (lf 2617548835)) (node (lf 516145) (lf 7896026217641687826484) (lf 516145) (lf 516145)) (node (lf 15772459235) (lf 8634058128869695373398) (lf 15772459235) (lf 15772459235)) (node (lf 3457347) (lf 6493992586751244533782) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 7305766419586253045782) (lf 286731)) (node (lf 95119098552483) (lf 1144050654123114616) (lf 95119098552483) (lf 95119098552483)) (node (lf 15235375299) (lf 8412634130898297126964) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 8634112174264247173210) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 614411) (lf 3473791) (lf 7305703374689027883040) (lf 614411)) (node (lf 1400875) (lf 5637734428) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 9371864823832450269238) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574767) (lf 7969741112153366380552) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14027071633) (lf 819754097288069172) (lf 7969786164642314584102) (lf 14027071633)) (node (lf 7583703085) (lf 9150359772062875484200) (lf 7583703085) (lf 7583703085)) (node (lf 14430134419) (lf 8265123232001670463546) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 7231817308207136849932) (lf 17114783959) (lf 17114783959))) (node (node (lf 85232590831888008332066826) (lf 125353386082376) (lf 7969930285327948841008) (lf 85232590831888008332066826)) (node (lf 8120623145) (lf 6715425585324827770924) (lf 8120623145) (lf 8120623145)) (node (lf 120410617757850) (lf 9150566957436944203852) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293467) (lf 7010483405318030360596) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597579) (lf 3375461) (lf 8781541974282720559126) (lf 1597579)) (node (lf 8412490009117514285188) (lf 810742494416699420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125357547602052) (lf 9371909858729212428340) (lf 125357547602052) (lf 125357547602052)) (node (lf 15503777959) (lf 9150621013826612281444) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 5637373963) (lf 8781532972581023940640) (lf 7527046280383705464964)) (node (lf 8633913990596238000266) (lf 1080976068271767580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713499443340) (lf 9371909859828724056118) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411994799) (lf 7969849198544423469064) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013756563) (lf 981883684142137396) (lf 7969885243834116915238) (lf 12013756563)) (node (lf 1080961228892078224) (lf 819747496795750440) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232641470535) (lf 1117004865827602504) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204310388927) (lf 7010501415318493364236) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888187405) (lf 119852807913483) (lf 909831584642318398) (lf 18143888187405)) (node (lf 12550824091) (lf 94563637723180) (lf 12550824091) (lf 12550824091)) (node (lf 52232909938767) (lf 1008926169741606996) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326247) (lf 8781442893991406600212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 7969714100451206758426) (lf 9463472261)) (node (lf 127005338443943) (lf 98961684070428) (lf 127005338443943) (lf 127005338443943)) (node (lf 963883583311200390) (lf 8855473082258443518004) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175112361) (lf 7453115184498247565320) (lf 16175112361) (lf 16175112361))) (node (node (lf 1302673) (lf 774711497837576203) (lf 7453232293481722200100) (lf 1302673)) (node (lf 11879686309) (lf 1008926169741606940) (lf 11879686309) (lf 11879686309)) (node (lf 13893198023) (lf 8634112154473037873206) (lf 13893198023) (lf 13893198023)) (node (lf 16175194321) (lf 936823495592640520) (lf 16175194321) (lf 16175194321))) (node (node (lf 10256777044239291965446) (lf 918834384642424843) (lf 7231979454286396899370) (lf 10256777044239291965446)) (node (lf 3557187605) (lf 1026913080728682536) (lf 3557187605) (lf 3557187605)) (node (lf 9076770979996205891734) (lf 1117010363385823304) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 7969786150348663422988) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 981902375839809622) (lf 7674755370644922777670) (lf 10671579287)) (node (lf 105015911309471) (lf 8265123224305089069100) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101264080) (lf 1144039658134208596) (lf 15101264080) (lf 15101264080)) (node (lf 3359035) (lf 5903651740395191353366) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3506547) (lf 7453367395972985421850) (lf 1237127)) (node (lf 2751782921) (lf 1008906378532012060) (lf 2751782921) (lf 2751782921)) (node (lf 12101460469257547055112) (lf 9150422830154240180278) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13355938164155175485482) (lf 7305631303900850290696) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288473613) (lf 1053934680841994280) (lf 7453367401470543560740) (lf 3288473613)) (node (lf 11879702699) (lf 1053968763756265500) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 1080966172667084858) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 666609716973174796) (lf 2023543) (lf 2023543))) (node (node (lf 14563860617) (lf 102260219002891) (lf 7969849220534656024624) (lf 14563860617)) (node (lf 100617327796375) (lf 8043744278822639026216) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987498056) (lf 1144042956669141064) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326223) (lf 8781559983183671934988) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 1080987064931844192) (lf 11476967587) (lf 11476967587)) (node (lf 175926021586976) (lf 8486322028001467220020) (lf 175926021586976) (lf 175926021586976)) (node (lf 15504007363) (lf 8486511197877514797142) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 7010510428015306260502) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3408215) (lf 855766398881218582) (lf 548899)) (node (lf 125906229436579) (lf 837761893560287260) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412128323) (lf 1008905279020630068) (lf 46734412128323) (lf 46734412128323)) (node (lf 13208400242012121219110) (lf 9150666044325327929434) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1663115) (lf 92361661317131) (lf 7231979448788838760480) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 125351037042716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1026920777310175286) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332567638062) (lf 7453250292487068925960) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1543675923) (lf 98960878764039) (lf 7305766428382346068006) (lf 1543675923)) (node (lf 97318524526761) (lf 810740297540993064) (lf 97318524526761) (lf 97318524526761)) (node (lf 5704933445) (lf 9371972912422530613306) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 6125039685380314759180) (lf 16577650871) (lf 16577650871))) (node (node (lf 120409073901723) (lf 128652189450312) (lf 7305793463174249873470) (lf 120409073901723)) (node (lf 991273) (lf 819749695013699628) (lf 991273) (lf 991273)) (node (lf 745501) (lf 9371972922318135263308) (lf 745501) (lf 745501)) (node (lf 3211553) (lf 7674566191972782178324) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 8781559988681230073878) (lf 7158066364012550996100)) (node (lf 1368103) (lf 918828887084204060) (lf 1368103) (lf 1368103)) (node (lf 56629748359235) (lf 8634058110177997701172) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941383) (lf 9150666050922397696102) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253969) (lf 119856096296988) (lf 891800693458386976) (lf 253969)) (node (lf 26941055131661) (lf 119852807913500) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 8634058111277509328950) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 7453367386077380771848) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 1026919677798285323) (lf 909818390502785062) (lf 46732801187861)) (node (lf 3959873587) (lf 8486322021404397453352) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 125351037141064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114710206) (lf 7453232280287582666764) (lf 17114710206) (lf 17114710206))) (node (node (lf 4228128799) (lf 125353386082388) (lf 8781587032269226901566) (lf 4228128799)) (node (lf 855786745484361882) (lf 8043699245025388494892) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364418591) (lf 1117012562409111636) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260715) (lf 8781505944386189901844) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 6494019610548032061466) (lf 10000375941)) (node (lf 127005875364007) (lf 1026919677798285340) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 9150639001836842729524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664420122792) (lf 7453151213295266594824) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1433739) (lf 819747494782369803) (lf 7969759141945038684196) (lf 1433739)) (node (lf 792728653582860428) (lf 1117012562409111580) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412365) (lf 8855491097756464660534) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124760752) (lf 5682263784414951669772) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14429642899) (lf 981884783653765174) (lf 7453367404769078444074) (lf 14429642899)) (node (lf 12148170901) (lf 918826688598081576) (lf 12148170901) (lf 12148170901)) (node (lf 53332287348821) (lf 1117012562409111624) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 7969849200743446724620) (lf 3260681) (lf 3260681))) (node (node (lf 2214830097) (lf 1080981567373705302) (lf 972886377472131142) (lf 2214830097)) (node (lf 140200551833775) (lf 9150611975841031946284) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709555343520) (lf 1144040757645852756) (lf 123709555343520) (lf 123709555343520)) (node (lf 3522875) (lf 693636812295585814) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40134926016521) (lf 3408249) (lf 7674755346455666966554) (lf 40134926016521)) (node (lf 3288670217) (lf 1080963973643681820) (lf 3288670217) (lf 3288670217)) (node (lf 58829979639883) (lf 981884780365283382) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207851638955) (lf 6272631650169745866760) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957257) (lf 1080956277062172683) (lf 7969885242734605287460) (lf 5435957257)) (node (lf 11745452199) (lf 1080992560946429980) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 9150503897146556252218) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147447) (lf 6272568601973985820684) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942537) (lf 1080966174210916410) (lf 7453367408067613327408) (lf 14563942537)) (node (lf 135801968320663) (lf 9371909852132142661672) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885015) (lf 963882476215369804) (lf 16711885015) (lf 16711885015)) (node (lf 3227925) (lf 7453160227091591118868) (lf 3227925) (lf 3227925))) (node (node (lf 12013887651) (lf 1080989263955099748) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 9371765743541136310324) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 9150621006130030886998) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342663) (lf 6494019608349008805910) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 7674728322658879438870) (lf 1204357)) (node (lf 99517145063557) (lf 963862685005709340) (lf 99517145063557) (lf 99517145063557)) (node (lf 55531042054213) (lf 1080962874132299828) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911075) (lf 8855473106447699329120) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000833945388945089052676) (lf 100064618266652) (lf 7969849211738563002400) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 136347495497756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 1116992771199762486) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 7453277314084833198088) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 82814444134824463330082835) (lf 918833285130780683) (lf 8781505954281794551846) (lf 82814444134824463330082835)) (node (lf 132503030833321) (lf 8412526037910170271784) (lf 132503030833321) (lf 132503030833321)) (node (lf 48933972254741) (lf 8855491099955487916090) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130777) (lf 7231844329804901122060) (lf 16712130777) (lf 16712130777))) (node (node (lf 981886983952621706) (lf 112159246417996) (lf 8781532989073698357310) (lf 981886983952621706)) (node (lf 34638576050203) (lf 9150404810258172526636) (lf 34638576050203) (lf 34638576050203)) (node (lf 696397) (lf 981902372551442516) (lf 696397) (lf 696397)) (node (lf 3195173) (lf 7305676346494193844244) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3424615) (lf 1071939182069006358) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 1026915279751708700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 8412724202890844700724) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 9372063010803357253738) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385035) (lf 125351036682251) (lf 909815091967901728) (lf 385035)) (node (lf 1351106279510458380) (lf 128649974677532) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989323) (lf 8855446061760190873654) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762365821102) (lf 7674737322161552801800) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10182981059645083369476) (lf 1080962875676033076) (lf 972868785286086694) (lf 10182981059645083369476)) (node (lf 12148170899) (lf 9371765736944066543656) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 136347495596104) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 7453250294686092181516) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 131950455947348) (lf 7674737355146901635140) (lf 6375596059)) (node (lf 12483723436) (lf 1008900880974118956) (lf 12483723436) (lf 12483723436)) (node (lf 105785658223678075989245982) (lf 1053965465221333076) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178801) (lf 7453376399873705295892) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 7305703371390492999706) (lf 13221666949)) (node (lf 8486322024707362447494) (lf 1116991671687872540) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 48933703852103) (lf 837769591886659638) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355549839528) (lf 7453160220494521352200) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 1695879) (lf 92368037117992) (lf 7969786163542802956324) (lf 1695879)) (node (lf 4228259887) (lf 1053965465221333020) (lf 4228259887) (lf 4228259887)) (node (lf 62127843385361) (lf 9372026953419035902006) (lf 62127843385361) (lf 62127843385361)) (node (lf 1666396739890462770) (lf 6272559594774731063308) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 100615985488019) (lf 1053942377423388726) (lf 7969903260431649685546) (lf 100615985488019)) (node (lf 3691405351) (lf 963862685006069800) (lf 3691405351) (lf 3691405351)) (node (lf 66526963769431) (lf 1144037459110920264) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 7969876222341210996748) (lf 3195149) (lf 3195149))) (node (node (lf 15100813471) (lf 1008926172627337306) (lf 972888576495386698) (lf 15100813471)) (node (lf 1144019321196298398) (lf 6863008549512073887796) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6778806307) (lf 1117024657037197396) (lf 6778806307) (lf 6778806307)) (node (lf 3440961) (lf 7305631311597431685142) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152082650513412) (lf 3539321) (lf 6493992592248802672672) (lf 9740205152082650513412)) (node (lf 97318121824393) (lf 981886979388424220) (lf 97318121824393) (lf 97318121824393)) (node (lf 99740291233317385788735498) (lf 1053942375476953142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207784521898) (lf 7674584199774221926408) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 9731940489) (lf 810742494416699403) (lf 909817290991157284) (lf 9731940489)) (node (lf 16040452263) (lf 1144046255204073500) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898653840) (lf 1026922976333430842) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7986798679) (lf 7453160222693544607756) (lf 7986798679) (lf 7986798679))) (node (node (lf 118757994446984) (lf 1144016568994218042) (lf 7453376415266868084784) (lf 118757994446984)) (node (lf 1107986125593821334) (lf 9371927866530652176424) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376087627) (lf 1035940071327039564) (lf 6376087627) (lf 6376087627)) (node (lf 3227927) (lf 6272586620770541846548) (lf 3227927) (lf 3227927))) (node (node (lf 29140078370853) (lf 1080990363466727526) (lf 29140078370853) (lf 29140078370853)) (node (lf 13356277955) (lf 963869282075738164) (lf 13356277955) (lf 13356277955)) (node (lf 195719848542244) (lf 9150666042126304673878) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162443) (lf 7010555464011580047382) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 7969786155846221561878) (lf 286725)) (node (lf 88255274378863047984037892) (lf 1117024658312331376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 1116991671688036404) (lf 14161600707) (lf 14161600707)) (node (lf 15369543845) (lf 9150593986731289870426) (lf 15369543845) (lf 15369543845))) (node (node (lf 106507) (lf 3383707) (lf 7453250305681208459296) (lf 106507)) (node (lf 11342749833) (lf 1116994970222805020) (lf 11342749833) (lf 11342749833)) (node (lf 129207314784459) (lf 8043699250522946633782) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574823) (lf 7305658325498614562824) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456905) (lf 1035922481355735084) (lf 7010555472807673069606) (lf 11879456905)) (node (lf 7583703087) (lf 774711500521963560) (lf 7583703087) (lf 7583703087)) (node (lf 6107586627) (lf 8043744288718243676218) (lf 6107586627) (lf 6107586627)) (node (lf 16712130775) (lf 6125012663782550487052) (lf 16712130775) (lf 16712130775))) (node (node (lf 32437673615379) (lf 119856096297032) (lf 7969903263730184568880) (lf 32437673615379)) (node (lf 8120623157) (lf 9150638995239772962856) (lf 8120623157) (lf 8120623157)) (node (lf 14698561690) (lf 8043744298613848326220) (lf 14698561690) (lf 14698561690)) (node (lf 3195163) (lf 6051252713483388846100) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3318163) (lf 7674737329858134196246) (lf 1597575)) (node (lf 125906229436549) (lf 1080956277062172700) (lf 125906229436549) (lf 125906229436549)) (node (lf 125358017388738) (lf 8486466143189543338036) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040911015) (lf 9150666047623862812768) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 9328721948) (lf 7674728328156437577760) (lf 112711552835717)) (node (lf 6862972516324592599178) (lf 1026932871938015260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114362968260804) (lf 8634040096878999814198) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735727) (lf 7305766411889671651336) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10403111059) (lf 963869282075574283) (lf 882796792738512934) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 9371756729744811786280) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232775721031) (lf 112155823800392) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563640414) (lf 720652912501719052) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214830107) (lf 117656804573268) (lf 8781541996272953114686) (lf 2214830107)) (node (lf 1414162721943142426) (lf 8486340038001930223660) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690001999) (lf 1080981565829988436) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 7453277320681902964756) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3441003) (lf 7231844337501482516506) (lf 2483200005)) (node (lf 100616656707747) (lf 819754091852234780) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217821735768159698950) (lf 9150611980239078457396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175128745) (lf 6051162634893771505672) (lf 16175128745) (lf 16175128745))) (node (node (lf 81605370723245044590002182) (lf 136348502523932) (lf 972865486751203360) (lf 81605370723245044590002182)) (node (lf 11611234469) (lf 1008923970718318620) (lf 11611234469) (lf 11611234469)) (node (lf 14027448523) (lf 8855464076158700388406) (lf 14027448523) (lf 14027448523)) (node (lf 202317723713616) (lf 909801897828368392) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10256632915856606773254) (lf 1144013269854748683) (lf 7674638261661448142890) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 92364614467624) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068102) (lf 1035945568885194824) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3318163) (lf 7305703363693911605260) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 136348770959444) (lf 936856480941473860) (lf 10805829787)) (node (lf 69823216705591) (lf 1144008871808499756) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 1053967664244621396) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 7969903248337021779988) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3391859) (lf 7969849208440028119066) (lf 319495)) (node (lf 22542605918217) (lf 100061195714588) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 8486340043499488362550) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098538) (lf 7969687068957837836296) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187857) (lf 1026913083346157608) (lf 855774095462613028) (lf 1187857)) (node (lf 4228243495) (lf 1080989262411497500) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595533) (lf 1026922976333332538) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859763) (lf 7453151215494289850380) (lf 1859763) (lf 1859763))) (node (node (lf 14563860629) (lf 1144014369970962486) (lf 7231979457584931782704) (lf 14563860629)) (node (lf 34638307581975) (lf 1053934678895657000) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 1144040757645852744) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 7674755338759085572108) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 1026943869403299936) (lf 2885984291) (lf 2885984291)) (node (lf 516129) (lf 8043600170231632674868) (lf 516129) (lf 516129)) (node (lf 15369789635) (lf 8855419057754612645974) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 7010501420816051503126) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 7453340372176197894166) (lf 548875)) (node (lf 99517145063587) (lf 774711497837576220) (lf 99517145063587) (lf 99517145063587)) (node (lf 8338874188302428700867) (lf 9150503893848021368884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 9150621008329054142554) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 3506559) (lf 7453277327278972731424) (lf 1155211)) (node (lf 32438747504683) (lf 117653516124188) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634004080183119200394) (lf 963870381587464246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324327) (lf 747672311242735624) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027202705) (lf 819754091852234763) (lf 792724800190939174) (lf 14027202705)) (node (lf 7583703081) (lf 6715425583125804515368) (lf 7583703081) (lf 7583703081)) (node (lf 14698569923) (lf 9150566947541339553850) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 7305604284502109274124) (lf 17114783927) (lf 17114783927))) (node (node (lf 85232590957989897477251082) (lf 125353654517832) (lf 8781587024572645507120) (lf 85232590957989897477251082)) (node (lf 434217) (lf 810742496564248620) (lf 434217) (lf 434217)) (node (lf 794715) (lf 9371927886321861476428) (lf 794715) (lf 794715)) (node (lf 3326235) (lf 7231844334202947633172) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335443) (lf 3391845) (lf 7674755344256643710998) (lf 1335443)) (node (lf 8412526037914533249156) (lf 819749693805658140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 8265123228703135580212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526599) (lf 9150639028225121796196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918828891648401546) (lf 9328820252) (lf 7453376406470775062560) (lf 918828891648401546)) (node (lf 8633913991695749628042) (lf 1117004865827602460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114362968211596) (lf 8265123229802647207990) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773485263) (lf 855758702299824136) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14161240211) (lf 1008905281637974068) (lf 891803991993270310) (lf 14161240211)) (node (lf 1466419) (lf 7896026211044618059816) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 117653516222536) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114775790) (lf 7305649320498383061004) (lf 17114775790) (lf 17114775790))) (node (node (lf 1302559) (lf 119856096297044) (lf 8781560010671462629438) (lf 1302559)) (node (lf 12550758555) (lf 1008900880974020652) (lf 12550758555) (lf 12550758555)) (node (lf 69825364451415) (lf 1026940568519524436) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 7231979442191768993812) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 6493992588950267789338) (lf 10000343173)) (node (lf 127005875314855) (lf 963869282075574300) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035941177349128326) (lf 9150620987438333214772) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16711983273) (lf 7969624018563054534664) (lf 16711983273) (lf 16711983273))) (node (node (lf 1433745) (lf 774711504212951080) (lf 7969741127546529169444) (lf 1433745)) (node (lf 97318390243469) (lf 1026940568519524380) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 8855473083357955145782) (lf 16040714443) (lf 16040714443)) (node (lf 16175194289) (lf 972852292611670024) (lf 16175194289) (lf 16175194289))) (node (node (lf 84023517546408279781031942) (lf 100064618512438) (lf 7453340383171314171946) (lf 84023517546408279781031942)) (node (lf 3557072917) (lf 1035920280117641256) (lf 3557072917) (lf 3557072917)) (node (lf 1108004270018969750) (lf 1144031961552699464) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3178761) (lf 8781442889593360089100) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 1008923973335646294) (lf 7969930297422576746566) (lf 12819095707)) (node (lf 140200551866551) (lf 9150566939844758159404) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101264032) (lf 1053968763756265556) (lf 15101264032) (lf 15101264032)) (node (lf 3391803) (lf 7010456384819777716246) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 3539315) (lf 7453376403172240179226) (lf 1368199)) (node (lf 3288670245) (lf 1026920777309929500) (lf 3288670245) (lf 3288670245)) (node (lf 12101460473106039078920) (lf 9371783759039157452854) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407411962059) (lf 7453205256490795139080) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957261) (lf 1053934678895296523) (lf 7969876235535350530084) (lf 5435957261)) (node (lf 11879702695) (lf 1080990361923141660) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579089) (lf 1116994970222919738) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523817079) (lf 8781316788803793485836) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805747849) (lf 981886982408585274) (lf 855780692532379696) (lf 10805747849)) (node (lf 105015642742935) (lf 8486466136592473571368) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987481672) (lf 1117024657037197384) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3522835) (lf 936825694615896076) (lf 3522835) (lf 3522835))) (node (node (lf 11476983971) (lf 1080987063388209163) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 8633895980591412068404) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 8855446079352376918102) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 7453232285785140805654) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 8781505945485701529622) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 92363808899100) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042021443) (lf 1026919677798547508) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400238163494748198) (lf 9372063002007264231514) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1155085) (lf 92368305192988) (lf 7305766425083811184672) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 126450682888220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 1035927976699134006) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332299202606) (lf 7969759126551875895304) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812111379) (lf 98960878764043) (lf 7453340380972290916390) (lf 1812111379)) (node (lf 132503030849709) (lf 7896017203845363302440) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933397) (lf 8855473085556978401338) (lf 5704933397) (lf 5704933397)) (node (lf 9372063017957162926262) (lf 6272613637970259607564) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 120409073868947) (lf 131948912115719) (lf 7453367415764194721854) (lf 120409073868947)) (node (lf 1405189058061565992) (lf 819749695819005996) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 794709) (lf 9150621000632472748108) (lf 794709) (lf 794709)) (node (lf 3244321) (lf 7453223277486374420500) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3539301) (lf 936831192174034966) (lf 1089541)) (node (lf 56628003282983) (lf 94563637493788) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630151028807) (lf 8855419039062914973748) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941351) (lf 9372063008604333998182) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385041) (lf 123154362794012) (lf 8781541979780278698016) (lf 385041)) (node (lf 24741897609229) (lf 123151745450012) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 8855419040162426601526) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017742) (lf 7674728314962298044424) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801122309) (lf 1026919680415924276) (lf 8781559997477323096102) (lf 46732801122309)) (node (lf 12282405043) (lf 8633895973994342301736) (lf 12282405043) (lf 12282405043)) (node (lf 103367511405016791359471638) (lf 126450682986568) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204243271870) (lf 6494019602851450667020) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375612447) (lf 126452897726548) (lf 972881979425620030) (lf 6375612447)) (node (lf 1532085) (lf 9150503889449974857772) (lf 1532085) (lf 1532085)) (node (lf 105784551419033653416149022) (lf 1144034160575987796) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 7305793440084505690132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 7305676349792728727578) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 1035926877187244060) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 9150666023434607001652) (lf 44535120453701) (lf 44535120453701)) (node (lf 131956832239784) (lf 6493929528659879837704) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1695883) (lf 837761893560287243) (lf 7010555471708161441828) (lf 1695883)) (node (lf 1433647) (lf 1144034160575987740) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 9150639002936354357302) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 5903624713299868942348) (lf 974947) (lf 974947))) (node (node (lf 12282224791) (lf 1008906381149601846) (lf 7674737340853250474026) (lf 12282224791)) (node (lf 12148056213) (lf 7896125290236420390952) (lf 12148056213) (lf 12148056213)) (node (lf 48934106603593) (lf 1035951066443415624) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293449) (lf 8781505939988143390732) (lf 3293449) (lf 3293449))) (node (node (lf 53328528777233) (lf 1117010364392734806) (lf 8781623065464292442182) (lf 53328528777233)) (node (lf 140200551833759) (lf 9150620983040286703660) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859683) (lf 1080992560946430036) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 6493974572352735019030) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740061023700435124228) (lf 3424633) (lf 7969903251635556663322) (lf 9740061023700435124228)) (node (lf 97318121824421) (lf 1116992771199516700) (lf 97318121824421) (lf 97318121824421)) (node (lf 99739700883462732043010058) (lf 1008906378532159542) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139978) (lf 6493992579054663139336) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 3288604689) (lf 1116985075893731368) (lf 8781541981979301953572) (lf 3288604689)) (node (lf 12819226795) (lf 1117021358502264860) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360118928) (lf 9371864826031473524794) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523800679) (lf 6493929530858903093260) (lf 8523800679) (lf 8523800679))) (node (node (lf 87970997764232) (lf 1080966172666970123) (lf 7674728336952530599984) (lf 87970997764232)) (node (lf 855784546461073558) (lf 8265123222106065813544) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711950553) (lf 981896874993287244) (lf 16711950553) (lf 16711950553)) (node (lf 3293461) (lf 7969669061156398088212) (lf 3293461) (lf 3293461))) (node (node (lf 15235113123) (lf 1080989262411497483) (lf 15235113123) (lf 15235113123)) (node (lf 5570617411) (lf 837768491569725492) (lf 5570617411) (lf 5570617411)) (node (lf 1876069) (lf 9371981935014948159574) (lf 1876069) (lf 1876069)) (node (lf 3408201) (lf 7453250300183650320406) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 7969876227838769135638) (lf 1335429)) (node (lf 125906229469349) (lf 981877083783626780) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042086981) (lf 1116991671688134708) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007367) (lf 9150621011627589025888) (lf 15504007367) (lf 15504007367))) (node (node (lf 81000834017446539126980612) (lf 100059182235659) (lf 855771896439357472) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 112155823800348) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082885) (lf 1144014369366638646) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090831) (lf 7674638242969750470664) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10134659219) (lf 918833289358835764) (lf 7305793449980110340134) (lf 10134659219)) (node (lf 132503030833297) (lf 8486313014205142695976) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704818709) (lf 9150639005135377612858) (lf 5704818709) (lf 5704818709)) (node (lf 16712122584) (lf 7305631306099873546252) (lf 16712122584) (lf 16712122584))) (node (node (lf 981886983751221386) (lf 112159514853452) (lf 7453376422963449479230) (lf 981886983751221386)) (node (lf 32439015923739) (lf 9371765739143089799212) (lf 32439015923739) (lf 32439015923739)) (node (lf 696349) (lf 1008923970718318676) (lf 696349) (lf 696349)) (node (lf 3227941) (lf 7453250299084138692628) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 6051252716781923729434) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 1035922479140667420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 8486511179185817124916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175128805) (lf 9372063014101892137072) (lf 16175128805) (lf 16175128805))) (node (node (lf 385031) (lf 125353654517788) (lf 8781559994178788212768) (lf 385031)) (node (lf 1351106279510409228) (lf 131948912214044) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 9150593966940080570422) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762097385646) (lf 7969885227341442498568) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12147925139) (lf 1080962874132037643) (lf 7010555475006696325162) (lf 12147925139)) (node (lf 12550856883) (lf 8264979106917989695528) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 139646433132616) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 7969759128750899150860) (lf 3219847) (lf 3219847))) (node (node (lf 4228112407) (lf 131950724382804) (lf 7969885260326791331908) (lf 4228112407)) (node (lf 1564735) (lf 1026915279752036396) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1080987063388209236) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 7674737328758622568468) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 7453277323980437848090) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 1144013269854748700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 7896044233139708969014) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 7969669054559328321544) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 92364614205451) (lf 7231979450987862016036) (lf 1433759)) (node (lf 7449485359) (lf 1080987063388209180) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 9372062982216054931510) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 6493920523659648335884) (lf 2023651) (lf 2023651))) (node (node (lf 118209782145171) (lf 1053942377691824182) (lf 909820589526040618) (lf 118209782145171)) (node (lf 4228309031) (lf 981877083783987240) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882121) (lf 1117018059967332424) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 7453376395475658784780) (lf 3244301) (lf 3244301))) (node (node (lf 15100813457) (lf 1053962168632688730) (lf 8781623067663315697738) (lf 15100813457)) (node (lf 1144019321196232862) (lf 819754093060210740) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7181492323) (lf 1144046255204073556) (lf 7181492323) (lf 7181492323)) (node (lf 3473729) (lf 7453205264187376533526) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205152083120300038) (lf 3187075) (lf 7453223284083444187168) (lf 9740205152083120300038)) (node (lf 11879653543) (lf 1008908577555300380) (lf 11879653543) (lf 11879653543)) (node (lf 120410416455883) (lf 1080963973643829302) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071985919098699946) (lf 7969732104954111623176) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10805715085) (lf 819749693805658123) (lf 8781559996377811468324) (lf 10805715085)) (node (lf 16040583343) (lf 1144050653250650140) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1035930175722389562) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7674521151578461880332) (lf 7986798647) (lf 7986798647))) (node (node (lf 118757994430600) (lf 112159246352456) (lf 7674737344151785357360) (lf 118757994430600)) (node (lf 1107989974220062870) (lf 9150593959243499175976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376087579) (lf 1053954470104957004) (lf 6376087579) (lf 6376087579)) (node (lf 3277079) (lf 7010456383720266088468) (lf 3277079) (lf 3277079))) (node (node (lf 55528357437477) (lf 1144040758250029158) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713411) (lf 1008905279020531764) (lf 13624713411) (lf 13624713411)) (node (lf 195719848296484) (lf 9372026971011221946454) (lf 195719848296484) (lf 195719848296484)) (node (lf 3195211) (lf 7231916392896497319958) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 8781442895090918227990) (lf 548869)) (node (lf 88255274414891845003001860) (lf 1144046255808168048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15235342531) (lf 1144013269854912564) (lf 15235342531) (lf 15235342531)) (node (lf 125909249589412) (lf 9371954915616207143002) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 221195) (lf 3408255) (lf 8781415878990712094752) (lf 221195)) (node (lf 11879653513) (lf 1144016568389681180) (lf 11879653513) (lf 11879653513)) (node (lf 129207314800843) (lf 8412634131997808754742) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856897103) (lf 7453232278088559411208) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14026940553) (lf 1116987274916986924) (lf 7305703377987562766374) (lf 14026940553)) (node (lf 3288703017) (lf 7895981175048344272936) (lf 3288703017) (lf 3288703017)) (node (lf 14698602707) (lf 9150548933142830039098) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 6272586616372495335436) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738740763) (lf 123154362794056) (lf 909823888060923952) (lf 50031738740763)) (node (lf 450601) (lf 9150666016837537234984) (lf 450601) (lf 450601)) (node (lf 14698496154) (lf 8486484170782192386124) (lf 14698496154) (lf 14698496154)) (node (lf 3244315) (lf 6125039689778361270292) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3342687) (lf 7969885235038023893014) (lf 1204363)) (node (lf 6641602578041397330052) (lf 1116985074618007580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112163408068740) (lf 8855401024664405458996) (lf 112163408068740) (lf 112163408068740)) (node (lf 16577781959) (lf 9372026976508780085344) (lf 16577781959) (lf 16577781959))) (node (node (lf 774698310208405636) (lf 112155286536203) (lf 7969876233336327274528) (lf 774698310208405636)) (node (lf 8633859947400709554314) (lf 1035940071326973980) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936861435992506508) (lf 8855401025763917086774) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773485287) (lf 7453340364479616499720) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12013723795) (lf 963869285632622644) (lf 7453376409769309945894) (lf 12013723795)) (node (lf 1080961229026328720) (lf 6863008542915004121128) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775720983) (lf 981896874993221704) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563640382) (lf 8781370831999322030092) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15944730714125) (lf 117657073008724) (lf 7674755366246876266558) (lf 15944730714125)) (node (lf 12819325099) (lf 9150422824656682041388) (lf 12819325099) (lf 12819325099)) (node (lf 69825498701911) (lf 1117010363385823316) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 7674638249566820237332) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3457387) (lf 7305631313796454940698) (lf 4630683653)) (node (lf 127004935774371) (lf 98960878764060) (lf 127004935774371) (lf 127004935774371)) (node (lf 118211393151171) (lf 9371972909123995729972) (lf 118211393151171) (lf 118211393151171)) (node (lf 16711999657) (lf 6272523563778688778248) (lf 16711999657) (lf 16711999657))) (node (node (lf 1187979) (lf 136347495137291) (lf 8781623044573571514400) (lf 1187979)) (node (lf 95119232770189) (lf 1080981565829988380) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 9150611981338590085174) (lf 14027448519) (lf 14027448519)) (node (lf 202317723713584) (lf 8781559980984648679432) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10256777031044682629126) (lf 837769590141796363) (lf 7969786166841337839658) (lf 10256777031044682629126)) (node (lf 1482805) (lf 963862685005971496) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 1053959967663112264) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3350935) (lf 7453277316283856453644) (lf 3350935) (lf 3350935))) (node (node (lf 10805829783) (lf 139647037456468) (lf 972885277960503364) (lf 10805829783)) (node (lf 96114251522628260181950494) (lf 8855401020266358947884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332287299617) (lf 1080989262411497556) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277113) (lf 8781559987581718446100) (lf 3277113) (lf 3277113)))) (node (node (node (lf 581639) (lf 3424627) (lf 855768597904474138) (lf 581639)) (node (lf 3288670247) (lf 963870381587218460) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852041) (lf 8633913996089433210934) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545428901930) (lf 6051252706886319079432) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1140957193) (lf 1035920282332479528) (lf 8781505953182282924068) (lf 1140957193)) (node (lf 7449468967) (lf 1117018059967332380) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 1035930175722291258) (lf 132506252353743) (lf 132506252353743)) (node (lf 1728691) (lf 7674512144379207122956) (lf 1728691) (lf 1728691))) (node (node (lf 10805764233) (lf 1144014369366392843) (lf 7305766433879904206896) (lf 10805764233)) (node (lf 105015642841255) (lf 1080956277062533160) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691792317210438565960) (lf 1080992560946430024) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260687) (lf 7969903243938975268876) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 1026943869671735392) (lf 2886000675) (lf 2886000675)) (node (lf 4228259873) (lf 8264961099116549947444) (lf 4228259873) (lf 4228259873)) (node (lf 15369789603) (lf 9150566962934502342742) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 7453223278585886048278) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 7674701301061115166742) (lf 286739)) (node (lf 125905424130211) (lf 810740295393411100) (lf 125905424130211) (lf 125905424130211)) (node (lf 1613893) (lf 963869282075836468) (lf 1613893) (lf 1613893)) (node (lf 65427854647335) (lf 9371981937213971415130) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1269899) (lf 3539327) (lf 7969786161343779700768) (lf 1269899)) (node (lf 58826892337187) (lf 119852807815196) (lf 58826892337187) (lf 58826892337187)) (node (lf 8634058124478226456714) (lf 981884780365381686) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438324303) (lf 8781397851398063046664) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674638256168252833928) (lf 837768495797583924) (lf 8781442903887011250214) (lf 7674638256168252833928)) (node (lf 7583703057) (lf 810740296735686696) (lf 7583703057) (lf 7583703057)) (node (lf 14698569875) (lf 9371954898024021098554) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 7453178237092054122508) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957989897410068490) (lf 126452897726536) (lf 972874282844225584) (lf 85232590957989897410068490)) (node (lf 991285) (lf 9150395803058917769260) (lf 991285) (lf 991285)) (node (lf 745557) (lf 8855464088253328293964) (lf 745557) (lf 745557)) (node (lf 3522847) (lf 7305631310497920057364) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3424613) (lf 7969903249436533407766) (lf 1597587)) (node (lf 8412526040113556504708) (lf 837764092583575580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125358017388676) (lf 8412697181293080428596) (lf 125358017388676) (lf 125358017388676)) (node (lf 131407143526567) (lf 9372063007504822370404) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 918828891447050372) (lf 117653515763723) (lf 7674737335355692335136) (lf 918828891447050372)) (node (lf 1417261) (lf 1144026463994478620) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 8412697182392592056374) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 8781505937789120135176) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7748434236364146507923) (lf 1008905281906409524) (lf 7674755353052736733222) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 8043600163634562908200) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 119852807913544) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243271870) (lf 7453223273088327909388) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214846491) (lf 123154362794068) (lf 7969930293024530235454) (lf 2214846491)) (node (lf 105015911276699) (lf 1116987273641525292) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451359) (lf 1035947767908483156) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195179) (lf 7453340371076686266388) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3260783) (lf 7453223280784909303834) (lf 11074084997)) (node (lf 100617059360931) (lf 981883680853491740) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035945575395639430) (lf 9371981916323250487348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712081577) (lf 5682263782215928414216) (lf 16712081577) (lf 16712081577))) (node (node (lf 1695889) (lf 810740301231980584) (lf 7010528450110397169700) (lf 1695889)) (node (lf 11879686285) (lf 1035947767908483100) (lf 11879686285) (lf 11879686285)) (node (lf 16040714439) (lf 9150620988537844842550) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 8781623031379431981064) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546515) (lf 100061195714571) (lf 7969849217236121141290) (lf 10671546515)) (node (lf 1387137825643986964) (lf 1116985074618269736) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108003719927611542) (lf 1035947767908483144) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211529) (lf 7231979437793722482700) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 1008923970718318603) (lf 936857580453101638) (lf 12819095703)) (node (lf 140200551866543) (lf 8486511174787770613804) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101198496) (lf 1080990361923141716) (lf 15101198496) (lf 15101198496)) (node (lf 3440955) (lf 7453178242589612261398) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1630343) (lf 3252619) (lf 7674737332057157451802) (lf 1630343)) (node (lf 26940786647049) (lf 1035927976698888220) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 100061195862070) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 7674566185375712411656) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731785) (lf 1053934681110429736) (lf 882795693226885156) (lf 2214731785)) (node (lf 12819243183) (lf 1117019159478976540) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353681) (lf 1144016568389795898) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 5903633720499123699724) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563942549) (lf 981886982677020730) (lf 8781505959779352690736) (lf 14563942549)) (node (lf 135802505322663) (lf 8855401018067335692328) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930391) (lf 1144046255204073544) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178773) (lf 972854491634925580) (lf 3178773) (lf 3178773))) (node (node (lf 12013854883) (lf 1117015862219309152) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 8855256909476329340980) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 9150593984532266614870) (lf 15772442819) (lf 15772442819)) (node (lf 3260743) (lf 7969741119849947774998) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 7305793441184017317910) (lf 1106053)) (node (lf 95119098552453) (lf 918826688060915740) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412161093) (lf 1035926877187506228) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012120989734) (lf 9150612004428334268512) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 42334217805837) (lf 98965106622492) (lf 7453340377673756033056) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 128649974579228) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 1053942375477051446) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361574202983892762670) (lf 7231916385199915925512) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1812127763) (lf 98965375221812) (lf 7969849215037097885734) (lf 1812127763)) (node (lf 132503030849705) (lf 8043591156435308150824) (lf 132503030849705) (lf 132503030849705)) (node (lf 5973385285) (lf 9150620990736868098106) (lf 5973385285) (lf 5973385285)) (node (lf 2039929) (lf 6493974566855176880140) (lf 2039929) (lf 2039929))) (node (node (lf 837756402512576650) (lf 131950455947336) (lf 7674728344649111994430) (lf 837756402512576650)) (node (lf 1531963) (lf 8043600165833586163756) (lf 1531963) (lf 1531963)) (node (lf 794701) (lf 9150666036628746534988) (lf 794701) (lf 794701)) (node (lf 3277089) (lf 7453232284685629177876) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3359079) (lf 8781587010278994346006) (lf 872488965)) (node (lf 56628540203047) (lf 981879282806915100) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 9150566944242804670516) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 9150666053121420951658) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 123151744991243) (lf 7674755349754201849888) (lf 647185)) (node (lf 26941055082509) (lf 125351037141020) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 9150566945342316298294) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017710) (lf 7969876220142187741192) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182836931262867980292) (lf 1035926879402246196) (lf 7969930279830390702118) (lf 10182836931262867980292)) (node (lf 12550840499) (lf 8855256902879259574312) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 128649974677576) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162371) (lf 7010528436916257636364) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 126450682986507) (lf 8781623061066245931070) (lf 2080595991)) (node (lf 1532077) (lf 963864884029325356) (lf 1532077) (lf 1532077)) (node (lf 105785658228184424664121374) (lf 1026943867054456916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391789) (lf 7453367392674450538516) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 7453250302382673575962) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 1053941275965161500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964805) (lf 9372062981116543303732) (lf 48933166964805) (lf 48933166964805)) (node (lf 136354878750888) (lf 7010438362724686807048) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1302663) (lf 837761898996252712) (lf 7305703376888051138596) (lf 1302663)) (node (lf 3288719403) (lf 1026943867054456860) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 9371999931821271629878) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899))) (node (node (lf 14429708439) (lf 1026920779659116598) (lf 8781541985277836836906) (lf 14429708439)) (node (lf 99517749035156) (lf 8412634124301227360296) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526426882133) (lf 1080987063388209224) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326217) (lf 7305793435686459179020) (lf 3326217) (lf 3326217))) (node (node (lf 6509830173) (lf 1117010364661170262) (lf 1071965570348073030) (lf 6509830173)) (node (lf 860289795624386718) (lf 9150666019036560490540) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913040483) (lf 1117021358502264916) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 7010483406417541988374) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 909811793433018394) (lf 9740205138888510980100)) (node (lf 92919941079177) (lf 1144014369366392860) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291179273090748661770) (lf 1026920777310076982) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857656139946) (lf 7305649318299359805448) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5436088337) (lf 1144006673389568040) (lf 7674755351953225105444) (lf 5436088337)) (node (lf 16040452267) (lf 1144042956669141020) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906966672) (lf 981886979388637242) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523800663) (lf 7231799293808627335180) (lf 8523800663) (lf 8523800663))) (node (node (lf 118757994446996) (lf 1080966174479351866) (lf 7969876242132420296752) (lf 118757994446996)) (node (lf 1107989974220161190) (lf 8486484150990983086120) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136354476007638) (lf 1008918473160163404) (lf 136354476007638) (lf 136354476007638)) (node (lf 3162391) (lf 6051225691885624573972) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 1117018061242564708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6644359235) (lf 9150422829054728552500) (lf 6644359235) (lf 6644359235)) (node (lf 55531981545509) (lf 9150639020528540401750) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457353) (lf 7969759134248457289750) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 882787996645490710) (lf 1597573)) (node (lf 125905424130181) (lf 1008898681950502940) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681079912863791333380) (lf 1144013269855010868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007335) (lf 9371981940512506298464) (lf 15504007335) (lf 15504007335))) (node (node (lf 81000834017453136196747268) (lf 100064886702108) (lf 8781505950983259668512) (lf 81000834017453136196747268)) (node (lf 129204227498147) (lf 963882476215304220) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082829) (lf 8043744286519220420662) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090799) (lf 7969786148149640167432) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403094675) (lf 98965106884660) (lf 7453367402570055188518) (lf 10403094675)) (node (lf 132503030800529) (lf 8633886966795087544360) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544182333624451366932) (lf 9150666026733141884986) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2089087) (lf 7453205258689818394636) (lf 2089087) (lf 2089087))) (node (node (lf 8043618172539877081226) (lf 981896878281670732) (lf 7674737351848366751806) (lf 8043618172539877081226)) (node (lf 1414164371814629418) (lf 837764093523214380) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 630813) (lf 1026938369496236116) (lf 630813) (lf 630813)) (node (lf 3309861) (lf 8781415872393642328084) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3506535) (lf 6125039693076896153626) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 1080958476085461020) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217785703672605851654) (lf 8855446060660679245876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711999717) (lf 5460866824533992112136) (lf 16711999717) (lf 16711999717))) (node (node (lf 385055) (lf 126450682527755) (lf 7969930276531855818784) (lf 385055)) (node (lf 97318390292645) (lf 136347495596060) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 9371954895824997842998) (lf 6375989319) (lf 6375989319)) (node (lf 9372022478413690945710) (lf 891787499318853640) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12147925125) (lf 1116991672695062580) (lf 7231916403891613597738) (lf 12147925125)) (node (lf 12282388643) (lf 9150422822457658785832) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 981902372551442504) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227907) (lf 8781415867995595816972) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 136347495596039) (lf 8781541999571487998020) (lf 6375596055)) (node (lf 4228341815) (lf 1035922479140995116) (lf 4228341815) (lf 4228341815)) (node (lf 6510338129) (lf 1117015860944044116) (lf 6510338129) (lf 6510338129)) (node (lf 3309873) (lf 7969885233938512265236) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7969786158045244817434) (lf 7231862348606289805445)) (node (lf 1384489) (lf 837769590141796380) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 8043618185729653817398) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 675614717204676616) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 963862688294420520) (lf 7305766427282834440228) (lf 1695903)) (node (lf 3154468903) (lf 1117015860944044060) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 918836583665827898) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 7010429357724455305228) (lf 2023635) (lf 2023635))) (node (node (lf 7896026205551422750854) (lf 1080963975187660854) (lf 8781559999676346351658) (lf 7896026205551422750854)) (node (lf 4228309015) (lf 1008898681950863400) (lf 4228309015) (lf 4228309015)) (node (lf 53332287332425) (lf 1053968763756265544) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293453) (lf 7674737324360576057356) (lf 3293453) (lf 3293453))) (node (node (lf 123156108132496) (lf 1053962168901124186) (lf 972891875030270032) (lf 123156108132496)) (node (lf 1144019320927797406) (lf 7527091336166825705524) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6913024067) (lf 1144050653250650196) (lf 6913024067) (lf 6913024067)) (node (lf 3522881) (lf 7674566193072293806102) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11342520453) (lf 3219847) (lf 7010510433512864399392) (lf 11342520453)) (node (lf 11342766217) (lf 1026922976333217820) (lf 11342766217) (lf 11342766217)) (node (lf 129206509478091) (lf 1116992771199664182) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 6272640657369000624136) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 94567328710700) (lf 972867685774458916) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 6641602578033813061672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 1080966172667183162) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 7969669056758351577100) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 112159514787912) (lf 7969885249331675054128) (lf 1269787)) (node (lf 9076653868811560468630) (lf 8486529186987256873000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 1080976068271833164) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 7231817312605183361044) (lf 3293463) (lf 3293463))) (node (node (lf 55528894308389) (lf 1080992560946429963) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 1026919677798449204) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 9372062999808240975958) (lf 15369789637) (lf 15369789637)) (node (lf 3244363) (lf 7305703369191469744150) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p39113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5129b8c6c309bd4dbe12f835904a94db63f4874ca6d74a2c3f5536987e64cea9b3c00500e94a7e94f80c4a6cb0b7c9365363821a4d823fec87f0ff94d8604882eb01c5123e049848ea6bf0d74120535d84d64d6e03080c50ec221f43a68079000a49ba18ec31d01c54d6639185baa543031495081468fdb03143b0876510fa21bc3a687ed00ee001c21e44918126124290bd21709c14d5e03682ed01c54d460dc808726a14d561ae926ca6a70d949405351822e0d9496c534f8536003c0c4534d8d0235aa9a5c0cf06514d2601b809ca68f16f42dc5343896201841f99342a68b01849a1c45d087d4cfe99f80c4a683201426f533f8eca4b6c03c52f980c200ec0f292f905351dae3b580c4a67b01840a3533b8cbe11ea90ac5c524294ce696d88088e8301843a053378ec20312937d26f04754cb699680c490cb220443286da964f0f0459353358da20ca2999c06104ca00ec03a5331819603743918695265f1b04194528180c24ac441287a90472003c0029280a56301843aa877f25614a7e94f823ea65b1d9c3eac8510fa94cae16693298da20c92993c2af06414c9608b81b701120e6c1b2818926224c8e9518786a64320943da531f839e0dda3f3c86f0fcd1fce3eb87f2a63b1b341944ae395c6031298dc1eb044d1d8e3b180c4a42b031427092150ec11dc63b88136a63307a4113531580c2039c98a531781960c8298ac09900ee4c4e96d875ca623045c0a2429387360a4a932c06d24c94c3e17783dca61b0224149530b910e1f3644087cca6134a8c3ca530790a21eca982c069009a04140415303852a4c0604c92ff8f6a20943af52fd81fe0b3419052fb811a03fc16692ce8e8b1d1440552f98f6a00544128742a5ef0bb412a526585da499297ad2a30f6121d643b88748ed31da4062488d903220a4446480d91022032979c24906ed4bc61268376a5df1bdc2d38728a5db07341f052eb86660f141d0525781fa4a5a441c8851106495a3b8c77110fe1d3a974c4c901c54b9e1a68202a5cb03ec3d05269819603449345287852a1ebe06292870f5d4b8e43e87aca5c3079c3068240a5bf21bc3d252dd8f2a4b6e4378750a5ab019413492d4a5b3018c06292a102991f2e44287caa5af037c1f052ab8f5e4aac18852d5807201d23adc87f0eb51eee3dd83108e971d2c4418728a5a747cc41552d18bf649e636d927910554b3e02a80a6a57b022403281e7257a0a543d192cd90fe1eba94fd29f0f494b2e03292bca53306bc0d180c501362b8e3b0887d0eb128f607582b706211e86046804b014d1d1e51e8a5504022b8a3a2c0c50e8e1daa39cc7a10f521ce43a2874d0fe24a62964c76501891d0606287610eca1ce43a0874d0fda4a6694c8078a58f0fbc962c0c5087e1d94961c86f0fd94b063d488250fe14afe3df8310a57b079c11d52bb87e614bc22252b980c64ade01b80e724d54ad608b929ca567018c0788273018a1d843b287390e821d343bd92b180ea000c0a252af809e486a956c75b255721fc3de52a981264a9e26280e2a54b4a84062529da53a0312951c86f0ef54a863bd929f90de1d9294ec767253748c40a247bf8e8a1efa94cc007087d4a5e0469268a52b21f43bb473d80c61cf2949c063007603bc935c075018a49ac3a6529190a21e2293ed27d0f414a3e0db8144a51b21f43d0528b90fe1e123f4c87d0fd14a260628785250f21fc3b152858f2207620cdc08f03351cf608b80c50ec21d8c3b287390e7a1d043c887850ef607640c585a1028d4a0e3be88510f4d4a060a2807524ff1ddc93ec87d0e9949ee43f8770a4f322144314231812208c293bc1e524eb0d340228202a4e71d143d45271910e210e4408842a4df1ea406287450ed108c617a82a8845308a400e8230a4db079c11c47bb818a1eec935c87d0ec149a602980a6a4cf01b417c926583d2095242ec06d05f207a412b47498e922172931c6ed0e4e47d438c5261803e00c4113525f80a2482a1edc4d10949067e047819e87b30f6c06e83d8a4bb07bc0f886e8a4b705641bd52598dde1c6292bc6ed0e511f0644087c0a4ab121425452538216077a928c64f064114c637d84370a61493e383871ca49b0154115486790ce1b6a925c4ed0da54926380872ea48f04241904811910a2042922c6e9248700b401785f2a4830bd4152523f85e60a9a91ec485094913ee39286c51106221442b44f189e2033c27d523b803600bc2134f5b9eb60adc8bb523983d60b1415252378126132c2018490a46b01bc226870f089548ce3f7923190a21df2917c44d0c3a189c374522d81aa036c01945478e1e151c03784cb089948ae03784cb089548a60918510a44f1b743718548903b21f440e52258192035c0ef52238e021c72910c0dd03bd487e381871ca43b01a408282810105486e0348285010548660848326a42f1fa490ac87d1009484e17886bc8a9b153436f8546a40f024c1fe9206a423131c907c06f07f61132906c4c709f1482e03481070105482603484c70899481e24e84c509154816263844aa40708941098032a4030bdc15451ff83da0a928fec873105b220441651fb8dce1b7c126837aa3f31b9c36f81cb039a0de28fbc63723d147d643891f3910a220a8f8c5750e3947be0968198a3db0c2c36451eb86660efc1cf51e983da0bcc12e51e786160ae28f2c43708d1) (ReplayFast.packedGroup 6 0x22c23c409b810a026a14dc089053511ee045847a852f022414b484790ee219a41dc8771075205643b8814905f21dc41747b791021eda39fc86f0e7d1e76437879c8ee721bc3b9482990fa4cda39bc87d0e6d1fee43e884a8fc321f43fd41c38fc2070a08dc7e102351f7e3f087de8fa71f843e947c58fc21f123dcc7e10f7120664148818901f20a440747f990521fe21fcc85f07f1210642f8846907b217c41e47f790be1fda418c85f10611d0e4428742906f22144204827910a20da3ebc7d710a920963eb882690171f5c4054823904a214a3e4c8250f911e7e412879e9037214441147e390a2206a3e3c8510f8d1e5e42887968e7721fc39d479b90fe1e6a36dc86d0db51e3e43586da8edb21a436d474390c61b6a1fcc7e307f1070e3c781c282371db408d40158e86005239fc73f00291cee39d80148e6f1cdc00a52d580ca4d92947c11700c64a3a967c1af272d49b603692f6a47f024491f52418122490291cc091247148ae02e921aa40b01bc902520d820e4832245c093091502be04680ae8157023405551f780da47da12ac06d04a91236049848c84bb01b412e425980da096212bc06d04ad096e036825a855b024415642a581220a92153c091054d0aa604882a8a3ff02448ff42ab81220aaa226c06f0899057e035815e8153023405440a7811a029a056c08d015947be04791ee8333023c0cc4197811e065a0cec08f0339113e037844e88a301bc228444b80de112a8f4c40324551ed608392ae8f5b01b48f447a1a0a203ec88187ad055e1e823d6c117036e442407d82d701121e843d6829503ca0b4486547ad82e644c43bdc0630f6221bc3bd81470f4b149c899477d85fa4ba23bbc7770efa44548b487a507d2425a3d2d14d03ce418c043916905b205847d787a51ea203ac159803f034e4c0a3d2d06302c23ebc8a681e7010e45a416c808d01fa059c75380f125aa1d3443e87ad052a0abc15892cf21c1146628c81388efb1ddc9c1926d0f4a4e249cc877d270e021c16d839b03ce0a6c3da826926a91ed616d8e6d0f6a392a3bec08705b6440c74390811e660e6c07881a3006e0acc3be5389a712058416d8089273a3e0c8288e631e1e079c15982950ea31ec4437875127354e76044816105b606e41cd939f03ce0a6c3d8886f27394e8672981a71c954e7e0448f331f2e0acc08a81a7052e1e240c4526da70649b43d2d05d2212450c043839b05ca079c3d25397810e04540d08188a4db49b49c453018bde00ca936d38324da4c049cc81e701120b6c1cd87a585361ec443787a4a4db022416d93830eee4e5c0f38161273a21bc3d8829b0736398c7c1939b24fa49b29cec2db0f4b1e94936c06506ba4e14936539b81e24b529cbc0fd05b64e0c3bb8e8720a20184078839b02c23e5c139803900ea1d3443e87ad25614e3e07e808d05a2029a9c1c77702ce4e0a3dac0eb0566068c3da537da6fa068c0d08ee4a6fb3c7c0d38f908f6b02241cd829b0f6a20943af934f000602629aac7b110de1e9403282db26a94d3e04481b907364e5c0c4530187ce420294dc5c522651e1604487970f26214443f87b30f0a4d3a3bed301052d1dde3bb877d222a45a48a6900d20c6045c0db82d900ca0d84133926d25361e9a3d4c2af24ad1df63be905d2212450c800808707360b940f3829b0f6221bc3bd93108efb1ea49c7937d20ae3fd43be938787ce42123bec10306ca1df29bec2db0112079c9be93871f9d4df60f3808900ca0b6c1b2939b06ca079c044806505b60e6c9be829aa7373c3c159829526fb4df43d8538f85b6440c8288fed1e6602240dc839b022e0acc14b87b5104a1e2c0c481a3034e42049b3c16d1f2d1ea69b387a920ae3fd41b280fb0efb4c443be88510f4e019416d82670472078c95790d08f534e3c7e78365037a0b6c3d4539987ce41229bec86f0f4a4df23d4c1e70112019407d826724da1ea43d2882510de1dfc3d88145052a044c15792971f054e3e0f3808905b64e1e1cd829b0f6221bc3d2806505b64e049bec26724d94c460dc806506ca4c429b3d0511fda018c0dc9103073603ec16d92b10f6221bc3bd938126211dde3bb938f20c54cb6010802f08991dde9be910922063a1c8288fed27021dda958c089011a0a6c14b81e5055e4b3c8654777837203c4030839b01120b6c98887770efa21f4428874d25621ecc1838296a563018404492b1104a1ed49b3829a8b5716b42d5932d078d4df69c082e5270e398c82e8fcf01e209a49be538785ca019404393990736079c14d87b110de1e949c3926ca7334e648a1445380de114a9ccc2e503723fd4749939184d24e429cbc78905354e562838588a60f1a6c3994789a60e1e229c9c10b09e94e460789280a70b099c9c2538fa22a45a4753900d05b203c4134938d836e4e2e1b09280a7130f8c8a1538787c64e161358e9aa7070f8c1f2908ca6ff4e049bf858719720f0462f83b30dca19ea9c0c35d06be3fb29bfc58719654df60de928090071f5c401478390fa1e0a9bdc11302894de6017842ca6ef00bc00d842a810701a4041521d809e48729bac1c701c54d7e0f4822a8f5f1ebc14d5201812248023b3c06526bd03163b380c4a64b01949925373821a4dbe26380e295c72b8c04e4a5f8786297a3b2c28701051d8603080c500c21d843b2887d10de1d343bd807526de)) (q (ReplayFast.packedGroup 6 0x4cee00a8f0f209206a4133933b1cc64d449fe533b82da3e0c133933b27fb4b0482752dd88ce171c03e92dd03b14fee8ee84c323b54fe695193f786c24a3a9c4c2b527114fd630086e88d0f1b0432a443b83ce019403a874d252a4a34414873710aa4b2c25783ed0a4210ec34353f38936026a0d4d0510352440a9f8c10105be079c0328035007a45cc25180ab055e0a5442587b1259a182496d8763242201f421a917aa7df00e40d7808701e60b7c03280750e9a4fb69f38828a7d7119c9e7807ca7d3119c03e53098b86149c0ec9309028d4f9e25a9186a7cb14bc0a653e381c60bf48c453e1896a45729a0c82926814f7e17e86bc802b0fa400a53238b4a168c0a3932303154f7625a8ec4a7b70d641eb53a9a7520f5a00ac1a904ce00523a8c3fb08a515a63da8f2e8a330abc05540158352079c16b801501e215a428c87511e3d4f660b093bea79f1d349a7c1e727b142e6078939b00ea00dc77245198ad2005407881a903ce0b5c28c8161277e1d461598037269d14662b4801501e206a40f3806505ae02249d7875105663b949df811500724e6c0b4874d0e9e4b6c7b3928d25c61cdc93d92cb0536146430483ed095e10e42268f5c8a334b240c085188ea3079c16b884b052a18243d892db0ea11a1e30484531eb915a62b4801501e206a40f382d70eee4f3c9d78fdd039e1a1c0668101216e059485c846700fa1d349ecd28d25c64f5e11c93a305351a1e9d78fdd26a241f402a808d0d0e4aae15780a68d0f073c03580f103ce019416b808910960a5495593210d0e1da49eac1bb21751e260c4878905354f3e2b4801526a241f402a80f10352079c03282d701123e4408a939b00721d343a7928d25c649ec11c829505360abc9e793d3870204da9e7c181014e20a408090b7096a42ea2b4c015035215a43bb4fc5a5b601e22b4d2c10ad11d469cd875102d23dca3a8c0f1273601f49e78fc508ce117c7e192111f7515a69a881c903ce0b5c9d78fe702d2058487c87511f2a0abc08a939b00721d343a78753251a49ec3f1823906b24f4400d805702be43ac290851b08ca04ec1c28568a7a303f405353cf81e24e6c03a803d1f6d1d4607881e705ae4dec14a87511f294f3697b87b0a7970f641eb870b27530bf439640158352005407593a91e3e392c9e4c167277d4f1e1f7843ea78b058477253c38f6a41f29dec6931d8d4ee69d7902c802b06a40f382d72752005478f8e6d05660a54990875f27723c7c9be93b71f2100560f3806505ae02249de8e4b0566212c14a86090f624c84951875f2782058472d81b7022e051c3b48521087612bc75c845307da0fec00a80431d654f0672593a1276e394a9dec16d02ce4efc15993bca77f4ebc77d53bd83ce0b5c14a93210ebe4ebc7b98efb277700fc0d38098a76f00fc04c53a983524ea49db8e6d2773058c9d953b782da4ed60b093af1cb54ea69d493b51cd94aae16b92ab05294ed69728f9126760b4483e4687895e1a1c07182fd21794ece9d78fdca7534ea4729933b258239e29d4c7a127514ec67b993af86c24eb696a9283251d4ea69d481a8a757059c7b953a983ce0b5c14a87b125be08e4972816706c23dcc99d82d11fcd1e3e40c878ea74f03ec04153a5822e06bc3ae875925461e0c0a2818927470d649cfc39707ad4e7696d807ca733128c055539788ba449c9c7c60507f610aa9bdc1e500764d3a0d4c1a926f54e2602081e501324bfc14a537b87d242023d0c2af25c906a63d08f33056603ac0d4937b02da3e5c0d38115007e02643ae87732546059c7f69387a51e0e0c09b41a99e6603ac15981a91f2e069c01f80990eba4b6c9c380751d0d4e1e7998f97007e03ac0d380990eba4a8c3b9811502ce04dc9c1cfed07024a3a0d4cf3301d60acc0b68e87006e01d43a7875b03514dee1398e86a6e710041ff86e8a6d30d640e4806902ce3fb403181b7251e48c406284af01c60bf49b2d13526b3130c899535580ea49fc94747a18f423a1c13987a11d0e4d4496090caa6a303c416b803b056207949a7c2950f624d2696d8074a68b1c2c39647a182ce1e847f6533d8e3e1a4c89a533b85ae0ac499bc045266307941a6829504061e743d85315834e0df2981d2730eaa01d20d4c1a901314be62c8809aa5ef4b7c96a52e1a1a24b0602a938ea57b0abc113437d822a21fa1bac3750dc20df295dd2c1087d1d860368760a573130c99845ab838216aa39ec1bb0e792b8e0428ae2a4df0194937529f80ca4a7a94cc0e9253148be037922ea527022497c473980ce1ce2442c1b12525220604292b88a8f151c2a4487f85c24d3a149c089052521f6045933a90ef022c9b4486f89864d62436c2e526a121ae03392e090d312ec95d4867810a4c52431c1b126f51d96037876490bf01bc9b9485583624cf2429c4b326892146042934890970b7c95e407980c201e203ac06100e901ee030807a80ef018403b407d80c201f20c4c087031108e60328238813b021404e409f810a027a14cc08905310a5604482948317021c0c5418f810e063a220c067088110fe033843e8133021404c4477811611da21ec0670879111603384448887019c221418d810e063211ec0650479090603282408477019411d423f80ca08fa0a6c0630299051e03181468293018c0a4414b80c6052a0a2c063028911d6045847488f3) (q (ReplayFast.packedGroup 6 0x1d743c3884d0132062405a80b701da0e5c89783dd0d9e4cf282ec1150ee64a8c9c347938da244ba3c5c1a7007e0454170839b03724c540c481e103ca1e1c3c590cb0ee64c840278137052e0d1c95e47778532097c00a8775820a012c0414299a0a2440c3bb908105323ccc00a908d01d2068c0f28041056a4e2404c87750eba3e5c951879d02c64e0c1014299802a4144881877721020f9488a81af0ef6432c0f28299016a03dc89791330f26058c0b88fed2262045c29381470ef24b343d0c7a105291e4e3bd90cb05de04147cb804526620abc368832685331dec14c90ca8eeb079408a8045069a4cec3b787750f061e7c967828d04051dee177905c85330a640d7877b1f2e058c0b88fed2262045c98491328ef706bc08a933b0ede49ec3c18793031616340ec4299835e068497292fb1f2e0abc865816302e207947f69131022e1dec0619133022e06bc29385c3028e1de43c092cd104a0a640c185b48ef71dec14a47a58f4a051a800c5e90cf51dde00a910320a21ddc8008f3302ce05b47f68f9721b202d48469143807e502a86cc1a7022e0bbc08290d905c644d48a190cb05024c728b9c69d01c5450e01f82b527fd43669c4908da43a432a800c2ef020a05b47cb9001016a0fdc865905d85024bf2800d05102ce3fb408b81b702e644c403481c9011a038c257804b20020b8c89a84c9099e44cc89791270a4e170422d81470f021fcc405843d09ba0fb41f78493084e447a800d05102ce3fb40db806300d2072404680e3095e021c9b4876907ae4c841cb92b08eef440c8288015222a1ddc799900121960a040b681671f2e0dd49c081a7142140060f2931526cd1dde88a9103002a05b47cb87771f4b4bec8654f479f2e3a6e16792568eef0b841fbc0450f424cc200ac01520ba021c8a1910905be01943bb921b1d364e149d79001039e0fdc84681af01de3e947a38037034601d43a6874f0ea620a43ad8797269e12bc04d81d9019a124c2de84d309e6460a7d2c0ef039e0b7c86c80cd0202460c9f793eb1f4a05948c250d9811a03bc0d781cf00d6021c16f806521b245eca0988290e9a01d403e93f108ba460a86cc08d01de06bc04382df00ca43648c193f10efa01d48c4874d282a20a286cc0ef035e073c04382df00ca4fbc9f38fa50ed220a408e92730e9a4b5403e835908ce057c29e91848e4304740af43f7a2864ebc80081e7010e0b7c03290d901ca02dc07980e723063d1c046877d231245cc8bd860d10964b2c15787a30f56495c96687d71f4a0a6c3488697022a00e41ce873b07ee0fd48c386c90e421d243b65173811a1df48c4914303ce021c16f806522e6182442592cb055e1e8c3d59257259a1f5c7d2829b0d2e045401c83970e3e1cec1f6920502b20f628b9c4c7242211342289173080e14f433e918508ca05847d293e38a3634da86cc1e7010e0b7c03293e31e8e00dc03a874d0e9e4b8c3ad927b052a0ad40b090d91f4a04540d387370272026c1f68493082645cc9f6c05d084d4f8e0e7806b03ce0b7c032918701fa023404381bb27da12bc26193e2a7db1d8c41492cd0e9a0a5403a82af0072495c7d2477d839e01ac3be521b802a44248a182df20ba5034846921b04be098c86c804f0f6a460c04180fb1e8e068c9f380f7035e021c032882925921e4495181d927ee171c800816b2309486e00a940d211a44248a181e720ba021c16f80650eee4ebc800921b01ca03a407b8f472306012c0b18fa5022a06849f6917b282e0114998933b055e1dbc055873709460fbc8b953eda0ba42347d281a1022a450c04384c727da505e3da90d8a7db079c16f8065008a4cec3b7928d0e6e4b2c1f693518c12113290dd10920ba4ebc800908d035e021c16f806502c605ac7d291850342505c7a3938921b24fb49a8921aa7db05ac8c281072306171c0ec93ed0f21505e03482df00ca023407d941710521e440ec85c3230d505e0e784af01c60bf48c494158986461aa09c4af09824f8aa08c1d901361d6c3c9540d802a4424081940d04be098c86c940f809e020aa06c0152286442482e93af02ce4002a05c2b526614d46026804f1f4a43640d39388a67701141a6813683534dcc2154015802a06a41f490848a33128c28c51538136166c09c41a983520054133905705b2454c07c80f122b23a4c99d90b9251e1dfc939823903c645763da90d0a2a706a400a826720ae0b649a88e93271a3fd48ae8f3b006e01d43a6874f251a1d6c93d816902c2456c7ce8115034e04dc09c8099068e0d3428d82af21a2454c02e838104720784302822ea8070fec225515d802a06a482b93511d261ddca0181bb22b90fe61fc876ca813178c33d5407810e019401a805300aa015c03a8f9d21a2454c3a7811503c60d3493d879b0e7604eca02c415040d500e07e808d05b2099c9c68ff500d60724043806502c23e749cd874d105212bc07182fd22be5006261915ca7ff0d349fec099026e1dcc3ae53e1a50608fa9a8c1a9002a099c82b82d926764d440db90b8a6a305b47ce8115010e01949fe823903c643449f092c925464d429f0d3e10f6a45629fec7a724624d460a290b8a6770d8485cc1671fe900560d481e705b24cec15982950f624b7c96d8095002a099c96a83e906c241247e781612172059c731533b87d24cea99cd33909b94bde3d8836125ed) (ReplayFast.packedGroup 6 0x44cc7538e6d073621fc3d2878500061d6482e513385be4e24899921d21c144ce0f39315264a44ca88fc09505be079c0d1937d1cda425c1cd829b0f624a8c98881631fb9168e0f391830b463a9c98a9325223d168e16f93890b46438402781672269168e0f39315264a168a8c1c09505be079c0d38f471d4e4e841cd829b0f624a8c98881611cb53d1e7a3816d1f5d3d1e16f81e707360a6c3d892a32622168e0b3816d1ee510469c092d4831b0a6416f81e7011201942088f470f52460c7538e6d07361e1414d81d90f664b349488763031a168c7625183a3063d441f28f1ea30700540259153850e020a89ad103201944ce8938163225f0f947c8512787ca3f727a3c4110532079c7a38ea710fe4c9408a911f9cb605847295103a75e432e12f8082a1034a8c0b385aa90cf079c43f9325022a4eaa208c2990822219c7cbcea707ca39b2433c2df03ce219c16f81e725ca0abc14a87b125463e5c84b81a11f5e41460b185aa9f2f4b94157804b0106079c16f82950f624b7c12f8f6b86ba4b52208c41105320b7c0f3808900ca3d1c7538e4b073606e4046829b0f624b349518763262212bc72d8f6980d64dd27a3c29905be079c00a8f471ea20e6c14d87b125464c440b38efa9e8f0b7c0f392fb25ca0abc14a87b125464b7c0b385ab26224e047f3826325a916ae9fb900c88230a6400a85ab0822392c799c2cf0f15104616f81e70822219e7a8937d07360a6c3d892a32622058c77d47a9837206bc84b478ba5ca029c73680530342394a2d5c01505e20b7c0f3808900ca16ac7538ec71d8a0e6c0dc84c30f5d16ae00a82f10e660b7c044806502ce0dd42088f511ed63da477d839b27024dfc26185ab10d91046972804b0626020a14cc01520a2440c14c8e8708223ccc01b80e70f520bbc3c58f47210206bc7cb82e3226a432c067810d225e447c03b88670e9a1d3c14687830eb64be40c6511f88c6117488f912707f6188c22650cb85c644d40d780e7006e454c3a787530eb61e5c82ec09b1fdb165c0ec4f97802a414488182991d0e104479987a91e8e42040d7878b01ce00dc03080872712432c7cb810d225e3fb403b874d0e9e1d4c414875b0f2e026c26981d89fdb039c01b806108c6117488f912700ba18141fd913308521d64249809a9f2f005482882991d0e104479987a90f16039c7a39081035e00dc03080871f2e1d343a7875310521d6c3cb84af0136076424985bd09a613cc8974f97835e1e2c17780e7006e0184043807522a6097c89a8321055e02643ac935910513d1e00a905122060a6474384111e661ea43c582ef01ce00dc0848f471f2e02fc171913522a61d343a787830eb602641468189022e05847f64f97802a440c14c84111e661ea4828905d1d0d3d1e08490511d0e1e2c17780e7006e3e5c08a8f47017e0b8c89a918322a701d412f931c9e8f41447438f97022a1e2c07380371e8e1d3c3ad927b22a544ce0438829096a44ca7a3c78b01ce4e2486582ef006e3d1a8c1c74d0e9e1e0c3ad8189051a026282ec1090f160bbc07380372712432c7a3874f0eb602641578fa49e8f042403a879384be45ea3c5c2ef01ce00dc0d181a721023e5c084816f02c244c47f681b7022e1e2c03a807704be119c3c983288f530a6474384111e66039c01b910320a2005488a82e1073606e482e93890f4a1ea43c290cb0eb21d3412f8099013601dc157849323063e5c8c3912f1e8e043484081d90b7a0c8407084f2a30f01642319397223d3d1e00a810920a2440c2088f3305323a1c01b911520ba0b84073938921961ea412f87a50eb2026c3a6807701320abc8c18f971e8e0c828c1c7a50ede045498a8137027207841a38417044e017488f505da0a2440c14c8e8708223ccc0738037002a068c0d390811f2e042482e807504be09c48658f4722f70b2c1904f47a22a06e41cd82e100c20bc489a8f4702c24e041e3872322653d1e88a81b905c2021c3ea8f47018942362bc818ea0bb068c8408109222a06e41cd82e101ce0184043874d25c620a414d829703ca0abc8658f471f4b0a0c1904f4785e24d923bbc6d109f1104614c8e870822005497d82712195104600a80ff011a0a6474390512206104484080ef0eee1ea488a82ef1e8e00ec7d24f4781de06bc030808700ea1d343a992db252a1e0c3cb81d91e8e3fb408b8855031616848994f4780d6073c07184af25920b8c89a877d253644ba3d4c7a50e9a01d4001800510fd1e961cd82e10f064b8c3d2800f05351dde07f81a11f2e014c20ac2cf014d104600a80ff011a0a64743910320a2104488a82ef03924b048658777016a03cc897885f224e00ec0f2806103be1724898845f00f61d3420a92e31f2e1ea414a47a5873606e40c44777807607940308075082a3e5c0b7816122621e947f644158e9e1e6c93d874d010e04541a687370406081c09d82af082a1dda3d2c117036e01d43c5c74d252a1e92208ce8725f6432c01d80ff05c20e6c95887b125b601ec7a392b10f621e7401d81e5022a0d349989293040e0abc2088777814e015c88f4299802a440c08282990eee3ccc828878b2102068c1f2911505de417484650d98eba1dcc1c68136a0bb03a412f938905c64c7489a478b9e66097c082910302da3e5c08a803f034e1e2c88a82ef03920c8419482af0d82059c7f681b720ba)))) (q (q (ReplayFast.packedGroup 6 0xa5403a82af0072495c7c1439d8e161cc20c0c18d053200540c080ff021204343d4839d1ea2425c8d381a304d64ebc2ef92dd201a3ebc0b291a8873b1ea416f81e707360a6c13585048303063414c826b03010b363ab880b09c1061677d93151ee506060c6829905be079c0448065002a16941ce81b90f520b347a8803700ea1d343a792e30eb649ec14d82950302061415a816101361cdc8708faf09260fb409c841327da4652166c1b90f520b7c0f382cd24ae3ebc08a803900ea1d343a792e324f60a6c0c0933b258243821cec015053206342d282df03ce022403284390a0a0a6c1cd839d1ea200dc03a874d0e9e1d4c94688290eb649ec3cb92d5259612bc37e83f91f5e058484b81a30136076424985bd09a6469c36884f687f31e0c1fc450585be022403287b1259a4b6c96f876300ea01f496584af007a00dc21a86091eb2483c7ae4439802a0a640c685a505be10e41668505212e177c94b8fae8bbf045401c81a100ea1d343a7928d24f64f4c96a4505811a01ac16f808900ca071c92b8faf007201d43a68829095e038c17891ad098646aa21cc2df03ce0224032839b05361ec496692fb25b64b7c3b1933300ea01f496584af007a10d430490eb241e43c21fcc115034e1cdc0c5809b0272177c21c850508260fe22d2c2df03ce1cf4806839b05361ec496d933300ea3f9c01b85a48e7b0b7c9c645a5a5f63bea166c2af059a4dec870418d853200540c6873d1cc61e142d28fcf039e041417782df03ce0a1c19082af052a1ec496f92d506b240c61db83d69e671ab439645a58f0a16923c9c36102891e16131921d209d16962d281bf20ed169616f808900ca1e143c9904906c24b543d3927324621e5c3b4814b03b2169483b4793820a01a417781c9252612bc071808d1e1e0d8482e4785820a0bbc16f81e70f0a3c3c79981c9209206ac7c1804d0f253cce3c28f0f020a01a417782df03ce4a4c25780e300321e4e1b092d524361e8c82792cd05024d623c2c2df03ce4b9415792f705291cf617782df03ce0224032873d01960414084810d1cda3b040d7878504be4f743b18769259a208c14d8295072e0abc1ee83230e3e1b0436693bc8f0b06bc9ee92928e7b0bbc16f81e70112019439e87931cda06bc3c2825f06420ca415786cd0da20a547638ec11d874b3425b87628f0b1cf43c98e6d035e0b7c3c28e5b039e01ac1778ec31c96068c9c492b11cf20a0c44a4ec3835e4b3a3c9c73d05be1e1472d81cf00d60bbc7598ec31c964e2473c87930e7a0b7c3c28e5b1d6601ac0e78ec31c964e2473c82ef269e1d641418321055e05849e04ec385de023496080e31cf212bc131929303763b12759c1cf05de0b7c0b081691ca64e84761811525f639e41318045069a4d3c998876f055e04ec053851b00ae3aca3c2c2ef05be079c0448065036e4fdc9d787792462097c96680c5052a0abc19286cd0da23b1c25b8ec08e7b0bbc16f87851e661cf481893892206058c16f9389243a097c7ca8115007e43649938098a207073c177922b20fa06bc881522b80d20a0444a80e314460b2c192869d0cf1440e0e7806905de4d9a818c095266d1cf679982df0112019494d910327121cf47ee8fe7206248ac3da9019205a010c24d84b525311cf690e811705be022483e90fb27ee1cf4991929525094dd600c8082a6d34ebc7f35103812a068c9be8fdd009a440a799c16705de0b7c0f38f3304be05b419082af052a1ec499092a30ebe4eec984d3f71ee53cce0e482ef05be4d3c3ac879527121e947f3828102da0c847b982af276d1e560d3816d27611e163c2879526123ccc3c293091e3e06bc0e7806905de4cdc9b3d2b1050e22529b2c69b0cf14cde0b1937ca613073c03482ef05be079c0448065011a038c257933704be4c240d7876926424d669938294a66f4cdc99ec1af27a94cde03481cf05de4b3e04692b08f2b1e549df8f3384c648747974795a5363ccc96787950ef640ca3cad30905be022499b873d022e4c8c0ec93f90f294cde131877b21f54c263bd92f984c641f2967c2df03ce1e2c97d82af052a1ec495193f72067098c7f34f33a5360bbc16f81e70112019479993af1fba40c496792c90ed2031496f932110461e5c96a829b052a07641ac8397055e17141ec832727721c7c36086cf0d2640ca967d03105de130c25a903327721b3c95ec2cf064d4ac607184af25254a6e0d781b71fb91e160b38784a5270b7c0f3808900ca4b243b492df26424f5a89ad34f0edd1e960e482ef05be079c0db81170f120e5c1eb8359275a1e94947478583920bbc16f816d0f0a3bec7b992fb25ca3f9c1578263266d1e1616f81e700ca06dc3c293bf27ee1e9612f877906424b3415782948f0b01a4044808d25ca038c15784af250d063614c82df03ce02240328015031a041407f8109021a398c7538e6d1c961ea4760839b03461e143c4829b0f4a076400192cd0eb21d8c269809a831b0a6400a818d20c644d4731521b85be079c15a82950f624b7c86592d4a26b44d48c4c3e5209144d62d18f0f226a461e0b38fcea26b0d940de905da0ba44ce0b68f82a0bb0b7c0f3808900ca00fc08981450ef21dfc918873b24e603141f68241095e10e4304844d20d9168e16f81e725f64b9482782af04c60a541ae93cc831b0a6416f81e7002a06342d187a9223e) (q (ReplayFast.packedGroup 6 0xfe409c8e4b01da3b040e9809f07f204e472580e9276a39b209cc13902da0df209cc16d02c604e21fcc09f05de03940c2841107f2098c7608e7901ee4b04736441180a6023417780e5275e396c0e781611cda03dc760877d10be3b1c75c83f78c1a4aac4254185859e4b9204fc2ef03ce02cc05a8185013e394c9d08e4b022a03b407487891d8239b41cb81c907ae0f741ac871f07ee4b7c96a81d384be141204fc2ef016a039404f937d0f420df409c81cf2456104407481d31e5d104678f914320f90df61be841101d2098c2b4441184c64f0a1bec37d01d203dc7b2437d9e3e03b485b4139a77e03a49d9409f82ce0bbc0f380b1016a0394032837d04be0c8415782950f624c843b992a30ebe4c2408a841101da069c01f87a502721cfc04f902d0826497c80c4411a7ee3bea1bec0b501ca4efc3ca87a51ee6450c90e8fe6830b0bbc05980b501ca02340c28e53022a0df43d48e6d01ee3b041fc93af1cb6073c3be885f1d8e3b1475c860d25961e8c945857d03150fe612f8263265639e21fbc0b7016a03943d8884d052a0abc19386c10d9e4ef21bec2ef03924b0473c8263269e4ebc3b78e5b1d6606320e9d1350319061602580e522a502ae0c08299015606140e983f71d4e0df472580e91cd90fde0e9818501560a640c08f9700a603941be90cb275e058c806437da64a058c89341d381560a640c080b502da05843ba4185815604c414c8181016a00540c2911f06fa074c78f437d802a0a640c080b501564bec1be8e7904c63e921bec1e7016a039409881850f160abc14a87b1254641440f382950f624b7c0988185223e058c1fc8410830b460c7a38e4b0eea3f747d240ab8532079c0c080b1016a039400a83f706fa06147f6887f1f5e425c08a80f7234e487487082630096079c032804526624cec157876f01564a3439b84a325960fb48ca860924120fbc8ce487f83ce21fc08a912e9fdb1e8408a887f1d4f3d4407490968f433e440748ee4830b0a640f38015030202d41fb837d0f42059c0c2486783ce16920c2cfed030a03b480691a7275e098c3da90e08f43079c43390810f621e821becea706fa394a0c2c1e7264a06127f6cf51264a3bea1fbc3f71fda4df497d903303424be2819c2631f293fb61fb918307f23f740b38e4a9fbb4bec0b382631cf10fe60f3877507f2079c97d92e5055e0a543d892a30b564c4481943f99ea20fe477d477583ce3a9c72d83f987364c4497a829a87ef3e941fc918307ee4bec9e443f983ce16943ba43f79f4a460c1fc816707ed3e960f38ea70b4b0e6c1ae93cd05350fde9b485a507ee4efa761c2af26611ea672981a11cd91dd67d781a1212d16967538e5b082b0d949d643f99e8e394a0c0c299002a060482b83f904d616947ce8775082a3cec01b80750e9a1d3c3a992950eb61e5c9fb809b1fea058484281af1fd91e16351872c8eeb16947ce826b20ae105479d8037034601d4842874d252a05843c2441584d6415c07f9407082916961359057022a00e403a874f0eb649ec2d281390eea3cec2cd809a8eeb415c135803900ea1d3c93d85a5031a1cf697d90d08b4b09ac01c80750e9e1e6c0d38f3b01fe501c97d80a721a20abc0f192e68877078c999927d04710fe60c08299002a3a4c1fc843b05de3a4c08290570b4a3cec14383290e7a1dd23c2d3f71fe91dd651186cd0cf11cf60d381a31f3a05b484245df899e11322d2c5a50eea3a4a2d2c2871d250fe600a81811d260a641fc843b84c608a21fcc181229a0054749810520ae0a641fc843b21a20a048bd443b86ba0b940f182390f4e48c49888ff507ca059c84243f98302453414c801506ba415c178915f07f2434421d83e5210910ee140816706ea19e459a43f983720b94043806503c608e493994010ed108a690e90d0831b045499d4181853200540c6818104520fe4787826b087514160869334887700dc17782df00ea1d3494692d506c210ec7e743f984d608a41fc85050e9a4ccc97d904e8a0b06b417784f785be4d3a1fcc0ff011a0bbc1fc874d2666413c14192fc87f30b7c0448065251a20a496a84af06c2134c7e7422984d608a40dd81af217613dc11481bb07f24cf496090fa88734b0487b43f9835a0bbc16f93cf266508a613583f905de0b7c2d28229019604342828439006e00e47b28ee527d605947b3443985be10e2282c2df277e00dc21cd3cf00e908a60f382df0a0a0a5415782ef04521d3421c843b839e4d3a21cc2af08763e949b4422980ea10e401e803700723d6477282830c0a0d5411445a587f213de17782df03924d3c3a68075006e00e49e293be88770b7c044803b056a3bec78f8117087510e69998075006e3cba1fcc3f904d60bbc04680ff05be019404484390e9a20a425784d303ce4b8c14a82af05360e5c946929525aa0d6427b85a50bbe4c222d2c2ef24d20f5a27bd38d1fb9134e03581cf01c510e6135933301fe0bbc26992fd011a10e2269c28301fe02341778439a6d201ac0e792b087f30bbc16f81c908721d349a7826507f110e60e480ff011a0bbc99983f9252612bc071806b25824da21fcc0ff05be079c044806504be4bf41908329055e1b44366829521ee3b0c87e4181831a060414c83f920c609ac787803700ea1d349468f6a87f3418c8c4906305be079c135835d25aa1e8c93992cd0eaa) (ReplayFast.packedGroup 6 0xca85bc5eb215b1c4437450a385ae07941588294a12f0384067908584ae420600e8082a0fb072c092815e9fdb132c7f6507783624a940a55073839a0ec417a83d686570ec4920432386560334191506b85221a0c8a85067a3ea1ca2831c4f50b9d3fbe1af8feea0bb175c2fd50518c26413e413882aa093175c96850338a0e1612811c11f032d403634187269feb0bdc91c4fed880611327f3c5f9085f20bc4224425884a007c2174fdd80ae12847e9c3fd084d3f3e37286069f8f106c2fc4fbb8e0a1c727dbc48508213ebe38b86509f4b0f041d14f9d8d9619d27cbc21d06ad3e560ac8f918e26153a7c1c3351eb13dce38983789ecf1bb438c49b7866a0d5a45fc9b70b3a22fa7b2c4850b113d7627485d29eb31c4c0ac83788ccf1a0c3334f518bc619d27a3c4850b053cbe17a83dc9e3f179c2f280329e1f1b7c2c1431d862a0c72763c1dd01c53b1627785ce9d871a940714ec183a2173a15dc30b05753a9e24285871d4e160a75cc2fd0d713ace20784a49d4f1b7c39881cd0752063274dc6df1d27073439843a586620e92736c08b011239b273cc8751089168e2d1938106c24452736c5d90cd1398e26686b89cb70bd41d892ec9ca701943f892c324e64b24005823a9c97022c25e882890ff023407e80e290cf184c426c83d0ed91ec602b80a8878f0e6c1e347af891e12443d4c3fd09591e963d287a1836e1e823d2c7a51f9a06fc83347a5837a06e40e08fd28f4306ec0dc90128f2b1d6c3f5478b887e1e269b680788f07018c2978869246605323bac03f00c603a43ba88630ef74a543ac4775835602623b9c5e90ce91dbe01e8459087e1cf69b680768c6718cc8bf846522e118ce22c845f22ed16ae02580a88b4b0bc436784c90d71168e9c0900c8afb072c09281968ad30a0c994451986be051221cc6cd064d10ce0958337032d1056082805122a5104e0de83650289104628385828533047c114c1c5032d074e0768043093602720c6c197033604b42c141898e9a01e20c2c0370346026a0c0c5f1260104de31686330dd102ae386872c813f101c20286e8808b0224170839b0f5d005600a82990302039405a809f008a3a4c07780f301ce42148ac8f3b1d36415c97080ab05de1b4495e40ab84ca078c7ce8039022a45340558ff5069a0d7411c87a30f4e49cc93d87c70eaa04ec1ca807b0ac605a48ad40ab86ca4c449418238808b027c0c08015008a421407481851e7501160b682990302027c0228f3b01da456409b9057016602d400a8f9d034e02ac17781c9045204540f1818d0ede1e0c9468189274608e209bc26322b902ae04f9057008a3cec7ce81a7007e060405a8299002a42e48a6811506ca4c443bc877f24f649cc09b8239068e07840f190d10502013c1658226808b05b400a8299013e104482b8f9d03a61dec8688045069a078c0b392e51fea0abc05593f68823098c39e41d3a29a3e740b392fb25ca3fd486882af2622078c022834d0157080c3cf877e813f060405980b501ca0a6400a809f01de03cc07380ab209241cc78781d31d363e0a0e9c26b011a00e40e982ef0392217c9a7906d0e9a01ec22c845f20d641d436884a30b9213c20e9d0630072079c0e98fcf06ba4b543d19273259a1d5414a807b055e029c0b4805720ea119483541d386ca044c96a9283028902ae0c0809f01ce03cc07780b501ca0a6400a80ab1e3e3d940e9826b27b10fe640d85b887ef09ac96a41d387ee3d4417781d31dca0fdc7a881c905de00e49a7874d00f64efc17781691ece119422f86d11eb23d741939211055e182442543f784d6219a055c181013e03cc07780e50532005404680ab00a609ac1fc82ef1d3642dc9d981cf0efa217c85e83f721590fe60558181013e03bc14c81e7016a0fe42d2909687f3079c92b82af052a1ec495192df25aa05849c085aa8157060404f8299002a02ac13582ef011a03cc07781e7016202d4072806507f23e4485b811500724ecc0e7877d10be42f4856860d2596212c3d182af0e760fbc851805727310fe6177808d01e6079c05a80e503924d3c3a6876f0f320fe401c807b0822217c20992fb21e24da40b4845f21f1104e01c807103920bbc04680b501ca077c2e4817909a6138c76180ac8823045421c834d266204ec10382af0836029c02b91c087f30724177808d1f864b0442f93af1f2a3eec7b9803b0efa01ec7e384590c1a3edc42580570a3104e69b984268157060404f80f301de0a640f380b1016a019400a80ab212e3e4485b839b022a00e414d87b125b64b7c39f92fb07da41f4132807b259610cc304837d215902ae04f829904d6060404f80f3016202d40728299002a02ac09c83f90072219c209805500ae438499882af038e02b420884e903bd104e05a80e525f6029c76190e088234654193816905e246a433c846527c50fe60f385a51f5d04e609c811500720fe49d7900c87f3079c032839b05361ec496d92a325be1cfc03d931125960fb4219860920460df6263844c82733ebc20a8f728157079c2d291a6813f06040598299002a027c731813920c60bbc0c28f0f01da03a4839904903a644cc0558361230d04e609c85a31e1e03a40b69048827302cc7c185a31e1e03b4074907320920d7405582630f6a413a055d2d50f4e48c40b38fcf0226051204fc1810532005405582ef013e))) (q (ReplayFast.packedGroup 6 0x397e38391c48eef008c037806d00d615347468e5f225a1ddc7f84e8d80d601bc2a6806904d63afc116845b13051dbe1f7876e9cf7432413791069cbf01bc036806908b6119c74249f1861a257a116c06f00d601a47668e5f0a523afa011c02300de01b403580690a9a08b47668e5f1d1a3afc1b08529249e2542116c023045a1c7240bc06f00d6478c8eb852920751dde2948982845b008c035806f0a9a036c06487030e0e1c043bb88170c9e13e411693bd12b1205e46f88d911a2239c21b90288eef036c064806d04d609cc89c87772219053612092830299008e2b980231cf601bc0368069045a193c40b91391d1a44b4368910d04e64f3a40bce7b004608b4324864f0c1215444f892ed0da2205a4f8c06f00d23b2c8e7826b279d08b630480db01b20324037806d09f21af489c91cf0c1a4782011c71b1cf6036c06c80d7019201b40358573224a008c27c93c106ea0dec19e83dc8047009400b80230c9e190c32488e712b2263c4da89f10856471420d822d126e07fc877512581b60324036806b004a005c9de84f90c8619244c789b513e210ac20d912506c2407a9dec06d00d64ef2814c06f00da01ac814836122594efe036806b079a0cf41bf51c580da01ac19a837a9cf71c04037806d00d601a401280170ae61cb49df92ed1d96473c9e0837b066a39ec326842b238a11644c34e7b80da39ec89c53cf91be10dc46c53cd845a4f261dc822a902f009400b842b00d24f2440b89b513e2239c20d826704d63a5a40bc069102e183421b88df04ce238e1358ea0902f4f3446f88db11c613fc20d853108d21fdc40b53cd80de01a4133826b1d314f26037806911b2263c133826b1d42183474c4987930216544c3478f8df61e3c2984e7b9cf64dee470859511b539ee06c80c900d2005c011826304d639ec9bd864904594f0e1c388d8a78301a40128017129225444a693c1278610dc4ac86470c7e23444ab842b04d6106c75a53c3929a25240378069004a005c75d826b11a219344ab842b27854f1621b93c3883646ea9e0c94900de01b40348025002e44a4744843708b22564890863f08554efe036806b0e5a4bb49ded13906c240d2976c0db01924bb29ddc01d04a94ee63a987ef08ba10f49dbc00700ed4ed616c926e8e731ce411d53b38dc61b9c0fb53b1855a0edc15353ab87de115c21e53a383c64e86173823aa73313747e2cfc510111f9e3f387fea72f48b422653958c5647029c4c3fd09154e1e08a81a703154e0e386872ea703497412a537f8afe063a9bdc25f04ce0ca474e5379836e045c0a6534f80c606fc3b44d158a1233c620586e898d30b7c1204977837a05324b9c6ef0de64d3c1ce934505fa4de49bd8d1512ee25cc6348cff0d620f54071859b19e213ac9bec1dd0b9d4dee9a7839d0de60f34539934f0de60e741e6859d19314de61cb934f0dd62b4428390330ae24da62be854895a32b442c793678b262af2568cdb10b3a2b429acc50725794d3e3788da50b3a2b1a95ec6d70daa16142c1817f08de0e8495e8662a67b01b412b802901c54cee35093378e121cb299ac7130dd14cc620d932b8bb217e2994c4190bf14c960e490d09feb178ca048ff50ce94c8e24284aaa62b1a0c7f3c5d91fce198a988c6810bba198a984c01b26f14006049809120014c06417885aa5fb197c88752f9a02a4bde1b0911aa5eb27bc2ca89c49dfb135c3624497892e3bf424a8ef6892f125c24c901aa233404c1b09118a5db1b2c27c52cf812602340158019259e03540638093011a192495552e78ade3eea970d1f30e4d4b760498091281202340158019259d4b461e2906aa59f10ac25552b18b3e164c4cf47c390621f0a86acf8503463b5a7a0c2b505623d02795cf2b0566435294dc093011a13a42544f898bb217ea78ac2911e293dee049808f0b0d3c560488f7b1e2a068c0d38f889e2b3dec04680911db6068478a5041806e01d230dc61b0dd1227e068802702be227c94d90410b264ac295ec8410fa14ac694c88c8a537009c06892a102bd410694c89e29ef70234048808f1e0e41040d58f7a9f1715c42e64f09812602449b249539e12254a78ccfb1034e3d4a784d29b1f16069c78c49539e12410a3b8c0e70ee201d244fc02701a2057c95089530712164c44f52ab89f212a24a9c38912a54a96832909b03463d4a950c093011e4e527bec093011a12a2784cf7d03563c2294dc1a103463b7a94cc7050ae61c7294bc2f303da095a942d27f028948ae17681e904ea095a90dcb6116a610645a241f383e607d437451f581120b5c3b451c183d209e412b51ab80ca078c39b51a7897a0fcc3068444a33b18342215195822e42ea8c4d0330921461e04584bb1051460e13281e3040545ee2e085b8a2bf457c2e085c72151457e8e385c5214d45760e683b1032d454e37a8726a29b04248a1c1c901c544d62678450a2671b4426384f4a25f0bac15f912783d60a9287dc1c921c1220e4418870934701ac87d497da24e25f420d89a2a24f107420b898aa23f125c24a8ee0a22b1b1c881c74910f143f62eb85dd19851cf639e843ca1f701bc2a650f7821603f47734789896611743c484428c5b101c396862d089943c622e8442a1d718dc12e50e185de0f5a86cd3130131434604882f501c5432e33b9236a17b044c08b8ed2a177018c95050b980ba) (q (ReplayFast.packedGroup 6 0x98c3095481899a0bdca4054878e1a0ddaa42c7090c75520e3888376a9030ab40188490a8ff15c42a2547d8ac2158c6ad547b8ac2158c6ab54798d0a498aa3bc10b09f12f9e1c48be69a2b3454248547590b21b12a39c6f50d0a1c92a37d46f1ba951c60868328a8df1a146e64b37871a0e0459b546d871a0e0459d4d618d061a346b0546b85ca3d02a34c6830d1a386aa33c6830d1a373a625c6830d1a312aa32c55b0aca34b2a31c033068a518628586e8a8bf1c043c254478bb2511c998545d871e36faa2dc50b02ba3e42a2cc05d0855515e1c08b34a8ab0e0464b5453870232a2a28c0f92681513e1c6838f1709513627487aea897133436953eba7d605eaa24c38f12c70e044b15447885e19a2a22c6811ba5510e16086d2a88310dc308466b8bba1a343354d679ece1c643788c2a9abf357c6b3543f889618eaa1ec68324c535a62aa8d68a8770e046635439871e0e0466a5437871229b2a1ac84111161c9a111c4230446181a717c38f1c5d0cbe197884710892c861c98b20a8671a148a954318aea172aa17c1c501c541de0319076a85b0e3c6eb4e799cf24962a15c389148950a62af855317f5509e0f682f3055950963808730a847157c2b085531a9550865f7838918a9507e31e86bea6174c2c393541d85ee1aeaa0dc93f28330e24485541787122fca9f8cbdd071230129ccc0f3273118b629d862c808b06e4022538d84d64e329dcc45927e139ae0748e6a9cc31bd4730538b81e64ee27a0c26b27153cae7a08f2aa2f712d48bd478981e61e223c1c1bf0f050f1e17083c6a7230b649c8409d8082027239dc0650e754dfe0dd937ea30700ec8c1519d898246729f9c0ed27e544ce0869132a29b0bbc8a64569821a15a228cc1bd0a310a4e170829290fb12f443e4877897221da437c1c110dd21ae171886a90d3019c434531984ee4c629eac05d27a94b2e07f92ca9e1b00fc78650eb85f643aaa0ac1010151218e03188628ecb04143b2485181ce21429a9c61f26a5471617a91c4a74f012c9d351ff85e647faa09c645089950463068738874b021c04483a4a81b0cf41bb540b83fa4172a03c2ed04b51fb63f68001001a1cf2814c2ed01fe40a2a00c1e904b14ffe1b093e2a7f303c439c53f187de00f4135836100f61d343f4928d087e030c11f5303a60608fa9f7d27f00ed4fb6373837aa633013c98c526584ea49929f5c72102f94f9e08080ac8f17133417b86710d711ce63c58738a7c7078c131823898d3079c63453dd80b20502550c58f0b3a166c5504f199e3241929a6c6fb0de21bdc71a4d659abe4d346b24d5f8d0a1a0c6af503b883a106c5a14037806e40ea9ecc5fd26021b1a9ebc0c3018208e4941814a8b57078c172823881f703ec2d553d585060afc30293d383d608aa9e7c5ed00654f061fd9204a77f188c2ef523f83da48fa86cc2e506ba4a7a81dc0e721b201d273dce7b04d240ea9dec0ef00e928ee1ee80ab07ad07fe2f784830ce907ee9de81fb145607fc51d41fb83f607f452953bd941a28841008a0ea743024c035837306d64974374840b00654dee0e783de8d6f07a412e46b58d6a038435b50518bae41743429050a6a71b74371827d24ba0bb412b52cb858647ae02b80a6a3af007c225479d8c1a4e823aec75d0f3a0812735c03f1cd5266e0f1899aa39f1e8c11d51c5874e48e28cad30d264247d289cc35920e544b69198444a24b1444374510d837e43be2978146a1af106c2aa91bca077099486b5029859e0c82786c1ab1e191cee04481e70e753c36074809a9cdf035c01083a9032d39ae0d594109cd339a473784551cd53b2e06c80c905820c9a04ec2b701393afe2da88250f013a3614891ea9cc31a143084e518d0a0f0c8a94e4f81e209a416c882921761d3400180749c87079c9374e4185be4b2a21dc26508751ef63cd87bc93670044222443585b2078c15b8ae3013a10d43ae92df0475266e13093b492fb25f44cd8419136527ce38693be93d7428422e90a493d31fbc9619231259200240a349e58dc61b742a549cd8cb619642f08606930f175c2fc498385ca4d4a4aac00d088924ee49d9047034e3c7249dc1ab03423c32498d295028924b62428674902f0d941729076902706dc8ca478f8f1e394471f81a31c9d1e3e3c78e43034e39823c7c1ab03423902116c2010bf9008e4c3822d0aa2008c40b86470c9e19343c787770ae6238426c89af139a27944f484ff0836175c29885f9105a204a470c025002e10ac037806d00d626ec4f989fb13a6106c21b901706c244723bbc77712a91e3e1168573102e193432389870e361544036806b06f60cb447089af139a27944f484ff0f1d23860118987102e193c4704817a6f608b44c18573130e008c037806d00d2009400b838d125a25544a6895109b2257c321864912b2255c21584370836205c758492d845a15cc4c3871b0aa2008c036806b1cbe0dec496891f12460cb426c84ff127619243218931126e1e3e2eb878e93070e1c9bd478b802600143c548e189b226ec2ca89ea902f09ac88e477789b2257a116c22d004601bc036806b00d23b3481c913b23a60d8422e924f129108b6037806b0eee08b4470854d11be156446c422d80461c74035806f0a9a036c06c87030e0e1c0432786bd130608b440b8467132e263c3428998930725444c1845b2051) (ReplayFast.packedGroup 6 0x379a702c32f106f167441b442f865e3814247842f108b0edc422442f885e30ce197858f18660e3c7084e05885e0cbc535c58f0b2a3802217c42f0b3a0cbc1db8a4d106f163c2ca8aca885f0cbc418832f14d6123c1db842f106d123e262848e885f11bc2e787af01c2033ca258e050b1e0e3c5e68e09085e1a3419086451c1938162c7838f1c2920de2ce832f0b1e293a3d7c491106e1eba418c3b710611c9634686f50e492f86126940c94d70cbc535858f0b2a3812551c38d16f129ae2c78595185929561c98b1694a30e4c5924a4da4a22114247c4e9091d2116928848f0b9e4944248944d106f007c9e84831a9ba53942484363803a49b2197c8312986517433f832f06c620dca2a933b29860e042378c95191a31bc2ee86fb086e198c422883b0c210f460c983d10b0a1b7c398442f8bb20804331842f1f110d8e197883128ba19fca61933b08de306460b8be10bba1bf4331884510762fe441b9441181d0cbe418832f06c62934a61864928712936a618bed0c9250b21b1c3632986167432494b6902b16545354619871e29d229ac82710e10d8e41b945d0cfe530c99d846f0b3a29545228a47149a177437e84ff086e15543318845102a20ec423853506c61862507c879107a184241bc70b20660ea4398432f865e20c4a6183b70b3a20dc5518a56906f517433f94c308de20dc50785d90cc621144178a51070228b2528c2011f11283e1c08a6c906f4cec2378a53145629542ec8663108a21d4417940b141e4cec2ca8a5109d2172c2a888370c9e296aa2ec7330e5a1b7c1d48584a85b0e24629483787125342418c831106e50b4525864929a950b641b8831076e11bc525942d158228d455d8ab70402176432185fb29d62ae2a16c831106e5354525483790620cbc41b942d09d2172c2a8943128ba0e3c1c6864b16d152ce2ee868d288151762378c19183e307431e8f672966305aa16c8370c925172a15c5991b7d20de418832f076e53c427485cb0aea13a42e5855108de53cca7a942d28560e3c6e482011f1220ac41b94e31ba219141c68b68a9eb53cc5c68c19182a30747b38873105a210c7c494e303fa305c3228b12a9e7307c1c78ddea9e320c41db846f21ca5174a0f85991b7636dc5dd82010bb2190c2fd94eb1b715176418941f0b325172a15c38f1785507e2cc8c12a1cb16646e04831865e20c42ce90e5283e13a4a18942aa96721cc42194e2a857192ca59541f90621924872859d0b2a0e3c56f50e5865e20c4049859d08fa225c86f84e90b96173ca0f943114b605a40ed90e52855507e0668109283e1b4aa77c33d29cf1c441bd50e581c60f241ba82fb26ae1b4a418c59d065e0edc41890e509d2172c23794e729de15d457a54ef89d2172ca77857514822bf41008f89105620dca718aef0c8a52c2a77ca5b14ba291ca778845105e4cc2a77d4e30c862952a73c4e90b9615d457350e58b3a43942ca8adaa1cb20c42ce83b721ca11bc86f94e70402165456f8ae10bb2190c2fd8ad929d720ac41b94e2a9cf165451c50e58b2a2b5a418c38f0b3a295c2ce832f14a6437c27485cb0aa220c49988a46906320c443c8f6714b9437e2ca8a509fcb1c4c0ac85489af313a42e74bb189d2172a524c31f062e038a197c32f298629245d88a650702292a6bbc7010e592ec61978a491762530c2cf8381190530262cf8d7897632924552c59f18112926197859d14920eaa551c38114e12926a61859b0702298a2b7c59b15490eae2cd8a48865f0edca7383b7065e2ec451a8a4b156e080454e8597156a2b04a5f838f157e49442468031003e1024205822f0ade161455883a907561ba43838aa314c92ec61db94e7076e0cbc6bb859f1b0630245d894bf1af208041c78d8124a21234018801f0812102c117856f0b0a35cc1d483ab0dd21c1c6418aa3a0fa0f0c7f290e50a5e437a197c59b0b3a2924a738aa30b3a166c5578aa9297e11bc55285d9071e2ab4928848d0812102c2b78585153e0eac27f86f70dd21c1c3818a63065e53aaa76c055015d53ae55794e3154d33c62048cf0a4a3033c92854e982fe1612a73d4dd29ca1232a6ec031003e5372a72c0e1019e512c3258320a9c717743468662a9c3043419054df899a038aa06c7112819494607092512895537620583fd0c0e192c11354db884e181aa6ccaa31aee2a742cb8ab49aef16642cf8d769547166c2ca859d1545535e55f859f1b0152e6a6b94b91839535e1c79494a9ab0e3c55f54b7871e52daa69c3811979534692c8bea96fb0e3c5be54cfa962296aa66c40b0be5532ea168c18a9930e345ac4b1187262c42a25c4c52895531e28781950b095316262848ca9870f34a60c70d0e61351e2ab85631a8d52fe20184cb091952f68d791a108aa4662a5dc381071e326aa5cc38119352df61c68b7ca96f0e0453a54b5870232da591cb23070e2fc2702c38f1c0952ce1c794b1871a289aa57c2fd0da552b6365872ca9571024096922d092152a638586e8a94f131427c54a58e0618eaa51c6d30636195aa50c491098a12b2a1dc38f2875527e06f83dea8930a642e6443581d610d2a0dd449283552760e683dca9370e4c5894cc587123312a4cc5090065525e37c83c30e4d52561c48be0a9270e245f2549188161242a47c3cd2705523626886c48adf15bc3828544a9171c242f0863aa913))))) (q (q (q (ReplayFast.packedGroup 6 0x55860f4925a9633558458c5595866a42daac9c69f2b121b4aac8c69f0ced563e14882b8aafb5604a255461886e37fa8e4c6990ced434e387946097370e1c5cd50cfa392466279bcf2b227a3cdc15b90ce9e7b024cabe4f319e62451c7a582b521b53cc679882b1056e3cf2798cf310566434a5c8c3c307822e42ac6c0c701a60c828e4d1c70e464722ac5c2eb05514cd62839334ab030384ac0558985d60bc433b558785d60a92a81c0cb2a054c5e06e9316ab0b5554ac1c2ef064156060678320a7e7010c9f9557f83d60aaaabec3fd006555c600e803129b5540607082a4852b197c14a54658812122a2b2d4650aca55c28bad1752aa65402abdcb83071a3132a9dd34d2a7555e60ac925b1ee655de17c8256aaeb0bf435f55738a5e204aa06cd23077e33728bac33526693a762448f5096770e4c1c48b3a9b673a748ba845922f91406280940d1b6555c66378c750ac231faab7c71128fa1ba2ab6d54d0dd155ae5948389169d55a61e08c58aacf0e345a75565871e2c3a5a0cb3b077e2d02593c3c3164d558e614838d16e155862ca949b871e526aaafd16b21c60ac48a7555d87823402aadc37b2ab304a43745557839205eaaaac0cd01960f72aa9c71328c155461c78afeaa9f19ec34f82a4aa9b0ce419d8032a0cf1bb47b383bd20cd51f619f947caa9701b406c8df48a7f14fc29c86e8aa0b054c0ba54eb819a033c35f547d868200ca727c2fb04ad38160328e4e97130e3c7024b7d86f60ddc17a81cf07b92c665be8b1894a329441c7838d171150a6389850b06821ba2298d4292a0a303a281c5030b5a14c22afc55f28fa53aaaa4c1591fca1534284844ca9cb05641ba530b8dce0dda1d1c3c126160e8a62ec3c107863172714d4e51935157e6b88ddf0abe38a2a6ed4dd0e31551e1f183e5211d55161e0839e9aaf36f46f685551aad1fb603387ecaa872da41c68c1caa830f0c1e08c6a8243048409186e8a8db04941ba4c4183920f72528ca5118ad2c96a368b24963331041c98b18808b079c022553f878250ca6fac06b01ae0f741ba4b398dde37d2591cb0d16722c8a586c38f161954f6286848caa13106c6b64da3aa12303a6a3cd471a6e15746d14d3faa7a158c2ab8d3eaa7b366c2ae8d2e9bfb1bb43788dfc99b71bb43798cda8cd30a2c334553b8dea37ca334c46f0cd1513e06680cb07bd314ea278c52aa730fec22755378bb2198aa9ac38f17d954ce1c78c1aaa630e2465a51158d0644547b355298712326220ec41d2a5151063409440aa5f307c1c08c9caa5b2f5c1008c54a8eb20b4a3a50ed88364f627adcf5b21d9362e4b1893e8fb3362c2c787d89b1736cc2cd8d8aaa5749e482e5529883634aa280c5010a06369aa93c4eb09c6038a926c1eb2499549638786e9279f17ac9e75523a4a200ca446c031045514ce4468532aa43083410d8032aa3f0e245955417871e505aa8ec38f183d546e62b838119b9496e389925aaa33142485b4c3b871e30eaa89c38f1829534ea8991e6a96b534c6205493871e524aa34d4b5186d465616b9194a3fb1c648fe8f88a5c34b8442b4e27818a206c2da4e1fa8d2387c71355178ff220caa1ad4352a2b176433255139f121ee441a5511a6021b22a87c47d0b0d54362668cf10921542e0188510aa130e046465507813e114aa82c55917f11f763a487dcaa07037c27955018a12480a65dc38919750f6e23783daa9ff14243744eb388de3acaa7ec5a728e553ee3419496a9f30e0465c4d458dea3512a7bc30b0d8d53d641388569c3f1a0470f54f3803a00c421350ad8bc242b2586c38907262c32a78c5e7041e181a2a2d2370a8953ae6e085651a79539665e855f18fd5196648856318e9508e1c78b3987022ce2955c08d0126031c06a92aa9b7f01a4035817a9ab33564a11946529c935666df94eb1ab136fe6ce8dbf0aba34c2a75c5570ac635026f7c06b00d205e26accd590aaa37baa72cda70ab234eaa6ec6ed0de61bbc668509d8bba1a043325099a13246c42e3909ca133170c2e09098868b426c8d785c523690d0e1a18345006553562f381f696730e3459c54a1a94212aaa68c3cd06f1532e1fe848ca56b018c95a549f8e224bc2a4ac5e70bc24e5aa2ec6850d8951561c794d2a89b1364a1dc22d260247b2a1cc4371cc150b618b8288a4e31b843c246d98db20d3a928c7110bda1ba273cc05301fe029a526c6e30dbe2932702c393162936ae070949e9aa747f438c4a4d84a218ea247c599118910be1c6864b144d102e620859914b50cbe217848f18320cbc6a983b724a21244204840b1499354e217848f2995293643a9454891f0edc247842f065e29344224c338b26304255acdaf0b2235ea535c68d29c649c48a94875867a1c1c3744845908a16342c98ab4908b36ac2cc8ab2891f0cbc217848f106336cc2c98abe8fb316446c0448f871e123a3d7c33d0765123e2178c1d091e10bc3ec448f885e307460f832f0f5e123c23785cb0aa21f6c60b842f0c8a526a3edce7929c51f66a6194948f5f10bc609832f0b1a3042217c42f065e1f643d78a6a8fb330cc217c32f1c0a1ebc418842e8f5f0cbc2478844885f0cbc702848f085e0edc2e787af0f0a133439985cb0b9e512c1de83010dd615440e894c3285a0fac3ec87db105a21d438c943b2662163c6a9542d8b1e1674527540d89fe) (ReplayFast.packedGroup 6 0x569ead38032aa2354442fe47e780c203c416b80c48a6713fc37b92ef0b4e154c29943c587e211dc3f3841e873f4cc42b18d5286670f14199839eabdf05640bc51c98bd24722af6c6cd0f1557ae08f81230b0913ee34286f509f557a627484a4abcf1a643b955e586ba5792782c1ab03423c12af2c2e5047d4c2e36f930aabc709dc0f4836d2bc30be412a541189825042aefc7310d69577617b82acabb7131c22855d78b0a122a822c5cb02161732785cf0b034e068478d4f0b9e1606ac8224f819f023b8a7bccf791db13e067c781a31f013e1e26095d69ef33de40d18f86abb33b8476c8ee30982078caebc3ef08ae3222aeac02f02bd574e32f89928ebb010415b875d013956fe01d95beaba300ec03b55cf84d2215272ad0051caa117c7ff55cd822e051aae5c6ab054619daae4c1f30549571e0e683b1031957163128256ab8715e40cc55c183e649027e6c1b31f9956fe1378074ab7b032c06f84f4ab7704a40af54cb898a532aadbc3330741567e25b84c11ebd1cee16f873aa02b0d8480a5099820e13e49d384f1098a12aa1a2d099068956660f682f304a955861768328aa6b132c2018452a8eb043413d8082a83b0034009926ea8334d4c9158606a39f130c34b473b8e76473a9fcc2fb04b54f9625884dea6e30cd4ab09578a67f1b8c2c252ed8dce1b842a452a78d0651d47c452258d8a4c042fc484d909a1842889c6e70b09419e25684f908fe12aa34ed44b0d3a19d2786c3bd04660dda6fac83d111536fe24485829b1750cc969905c999f017479e4b2585b24fe24eacb25071a0e1c5f949c7999e0e0462649bb838a023c08592a6936b03e49b849a980c24cfa4d2c227076a49024c0c1e904a90fde1b083f692fb12fc9d54963896614a49d548e181220bcc07148db89720fcc21e41f585520a940fa8674912f06fc9f2477b9e1a1dec43148758ce25072054c101098a127c054801f0915123e2f18676804721d4011848e90eb0e3c44b45a18d3619da011c8b512c621d444b80231aee4bb42ca8d7701b60364037806d00d626944c085a1135223844a6837b0dce0e344e388db0c9e191c32689bb0d7225f44da48e19302269406d80d900de009400b838311b6191c326864f136a238421586b912fb10dc26c923d12fa46ea4e3c0db01b2009400b842b2b32160c31f8649090a1ae244bc8b50b32225a485c0f100f121d643a896300da01ac1c789c707120dec48549c781b201b41c4890b067a37d243ac963116a271c49189d5004601b4035838112a20dec37388749413169c01149c792c6271c036806b1b16567c19e837a938f22d401185a7138d21d606c806d071e50c46fa88751411258e91289630aa236fa4b1d06712c6008c247c48f1169258e83388b52226258c38087070e0a54d41c0892292c724fc4ea871312c5444e83388b50a42444c49f8a090e1a258a889c8b50b4e1c04383894307022592833c38f20ce22d4a0c87130e1a444c491506780da01ac1c7838912161c341ba9067128556d626081e3191156ce19883a0938f16544e351138b4e250a80ac35f22253fae037806d00d640547f5860d2015282650485a713a954d64a885a712c93fc61af835d1fe152060a08178a86301b403586e50dba0dea4d7c0d901ae01b40358335076a0dd41bd870d07b9062601d91ab031122d645a859d135d4e46297873ca7170bdc0f993b0a0a31bd482852bb89664e2a1e3c1b9078d21161b09390906f20dc42252b98ce2520204ec0eb01394a7638391f0886b019c21a4cd585d24ae240bc065102d332e031929c88730bc421c49e980c627a2652c35d0b55322630692bb0f3931ee231803d00ed21563d3875300ea001411d473da716117491888550022000c39e4bed810e204a5ccc7010e5a0bf4a12495d8e121acc397495b966a33544ae84d1071e50c45f6895b0aa215c464b8c7b194a1bc45cc871919a621e435084e90fee332c644841723c9256e4ad85cca86350c46699345194a2574268838f17da31ec5ccc6f10aba1c6443c874923da2e62a18d345194a257426884e918f632246bb933719aa332c2ae925910f21fdc8f28417192d330e02d8426966b1c048f8495d8b9e256e4ae895b166a1cb439881c905fa330c66a943121fb042c9744cc3966a1cc40e4872d05fa0f5c1da9534966b25744ad8b351986334c0ed81dd1d861cca661c6eb0e161c0466a90fd10f21d2459a838f17da330c1f186c70cfe1cca661c6eb0e161c0466a90fd10f61f7c0e895b917330ee45cc4b358e0233543858ca50e12332c37581d1077a1cac59a8cd321fa21ec3ef95b917320e3c1dc8bec966b2cd4ada9258966b21cc43d882d0fbe0fac1c98301166a1b4c274864b198543f6ad987189987330c87e95b7191156e618583eaab6f4ca463d55b58aba31ea761c6a31d8556ce64b85571949220e4418f66ab6319dc8ff863aab5f023404984aaab5b023c0498588ab573fb41be84a4ab5305742a455a7a8fa554aad2c15106f5568e0ac8fe50dce3dcaad0c6df0dc204baacfd54b2835551eaa39455a2d60fa484d499f8b1e166c4cf4be7a8aa2f9aacec6e50dba0de2acdc24503ed54ee376953a8c6b18d43745599802e00942134e29988205d22b2c5651c5155c62f39570a9ff1c4ca7f4b39a69a2ce2ab2c3932ac95326a648c0c95472a8c61b5597844e)) (q (ReplayFast.packedGroup 6 0x3b749b18eda86d305640b3966f1dce59ac76f836906e259ccb3ad64d1dc559ce04f9204acdf0564b375671a3d23b92b37c4b3096212dc7718ee51dda188ca9a566d847249f403e566b87ca3b5285cd3732171598603695bf00ea3b5c01a81e9007a00cc9b98ee0ac37586cab496611dd559a61b68ed8acc3105488f80f70962171426e880925865982b2fd65f1dd5599e16a82d705b20b7476d8ed91dda07b413f95c4accb58fc76a961b88aa586ab31c71f0b71591e16c80f9099a3bac77296472c39598646d965f8a5e1494768965d82d63ba2b23c08b0966019cb1f964725864b240df9622acab58fc0338edd01f209bc01d80790e9a1fa494696551db20b640f1962904723bb41ac84cd1dd63b948c388db037e06ec2908ed120fa3b4ab2ad63f1dba03e4137803b00f21d5c40587550f7e1d343f496550c12595c77684cd1dd63b9446d852f2cb71494768965982d23ba2b2bcedd04de03e416e89b50d864a5c18882b11db5595625780f926863b942668eed0d86165e2cb84e0aca7057c7685081a102033c018862b0899593e0f4827704ad593625f8eeaa7af0f8c76f4963ac9a3b6408181731f0a3ba477082d904ce0d849eb8ed70f6a3b9c4b187ef0fe248c49398149001e08e29ebc36103c64f8c9eb87ab0fe64eaab26c30113663bb421882fb0c4a09fc94b91c102e63b6c76b82d31dd2059c1588ed104da14a42a68b06936716a40b38ed12c9e3b744d98ed904fe16a40b38ed12c9e3b744d98ed902e63ba426081031f0a3b849d587ef246259341ac835f1dbe0be49dd5651872e0f824d9c2dd098258bc3068361047e1e9c3d592310fe626cc0a4564f8b52130420a8ee102e63ba49d587ef0fe248c4939964f1db20b9c30683610482003c0a4564f820659341ac8362ac9b052cb25c1bf1dd5592632e90a31db5576676c95412bb1591e46d85a9ac4614a42d4564581e601e2b21c2db1dbd59060f493ccac7f117422d8e3f0b5305cc774459788ba130442984430b2e16a477553bba776020a1b1c27b06c6020ab1ec15506f158ee1609316a47f48fc1db9426ac730fc47c28ee09c8702247215637836a3baab1ac82924de1d3400293bcac6702240458edb1dca13148685631847e4a7c94680010fc958be13082691dae38fcb16d62b0f6a3b9ab15d6291c7e4abc081961cac5303e417382692c4f1174a0854cb893a532ab12c2610562212ab11c1671da1588616c926f1336079c76b91c51db521164228ed08b2f003416e86c301f212cc033876b2682202c2cb561f84ee4d7a4dacedd05ba03e412f845d28223b6436184b304f23b5c01d80790eae202c4da85978b2e1382b0ec3e91da9586e77084152ad30fa476e5541a43a53961318ed6a94b0ba425b844b089a148429e86091dd63ba439181c10d2a45ec40d884ea81b18341f784c108894d1e29094131dd613e4261872303824d1a310c4b701e609cc36182cd00f9186e310861aa3871e140714eb7a81a3adc22e91c2a81b115422c8ec89c5f38bc6234ff19a320efc6684cc999920efc6894c6387860f046314c6587860f046324ba98a7614dc3744b9197222e741df8ba89fc75504a064fc387123322778cef1056a0ac477a4ef19de20acc7f144998a861ba224ac4951f8612647734495893612547724fc581e63f147f85481a40a007ca3a53e5803e1132958c113199544663bc92cd052543561c78b1a900f12547f8865f100e1ff423b503d80b605027f8c49527c93e1602880829f03130c4424f7787fa10aa79dd0bb13d2004421e4f159fe24462789c5e9294931861e083c318c13c1e2ca8599143135ee09581969a8b0f0cab44a31993a0efc68149db9a120efc65549d19756167451849b18dee35124d3c3a92aa926862ce859f1af5233e1c788ce923b0e3c48e4921871e24824cec019290122a62bc89db0b2222a248bc38f122d22ce95888b28ac315844d88597133915862ca859b1341156e2ad85570ac227422adc9a70ab626c24b8c24d29c9233673f86e32b59225644a88cd1e2a3c4a45cc29101260234048808f012e3cec7838471030625c2456c8ad0b3a167c2cc899d253626c2456c8ad0b361654454929b1171276e2cc859325624a6c4ed4f1391de584c472499f933e26b42c8899c9e230ee41904e75a1aa3dda724cf11207a069c7c24e45834e3c4a4a0c8f5071a250249dc93b1f0129f653e8e751c8a0ac47244e7585660ad473a4f37811a024479b536b81a603441eb4e8f818e4dd273fc093012219ea739ce7f0cbe3a3a723c1a303b133e6434936b26fd29f67238e73056e3a4253cccf914fa165453c4cf98b32167467c56198a1a160a6a9cd5326552b7e55f859515bd33de2cc8595156d29ee53d85930b1e29e253dca7b0b3a33dab0bc4ad0952103c2379314ac2b11f42c156138122024ca0453138c7647a433a42c385864b92428d31310a1584682e861303f208cc144560f870231fab06c1e304ca08f2b05c49f0202131427a5279a4f217e2b04c38f17f11f963a680748f631fa43f244a389461ec2b03c25d051158160ed85cc924f0e3c4935603850e05e2affc4ef2bfd58062b18b46abff07742e955fda01a4b4c7c455fb8bd219daafcc5e90d4e19daafbc63b2bee0d9c37454d38522534aafbc2f9270157d60908032a5e30cd497855f3879a2f82af8c1f3054d) (q (ReplayFast.packedGroup 6 0x5b2693787e5905200143f24f8183923b547c08eeaad8f5a3476856c5810638fab61c6250a4200c4b60968d1dc55b062678452ad7f073c0af56bd81f23b54b5dc36d2d730f9476f56b7a4565ad61388ed6ad6704247b456b18afe5abe0c5859f08e95aa612f827f04fa09e43128e3f1dba3b5c01d96a91dc61174b22874d25c61fa4b5796552c395abe76e82fb0d7219748518edb0f5a1e2c77288db2d1a3b44b56c36d27ad5aa601d862509a2133c90796a91dc2197423196450e9a4b8c3f090a31db61e2c772849509620fc423b56ab84fa3b72b54c2fb099e1ae2b53c27f0acd4eb64b18edf0966204c76c82f90c124eb413f9084ac47007412b53ad81f24eb476a481381f23b5407b80692c4618243068eed2c363b9440993ad820a55a2409c4cd01260bf40718eeb039a14bc7698087275a204c76d82d92bda3b72b11c1e301f23b540d8962304795a8e4b18edf01f23b540d896a31db25a9cb11d6230f4d5a9e9f182d505b23b74b52c2870a095a8e13f912d85f2041c07c8ed50362497c041912d1dc15a864b18edf01f23b540d8825f04c609b476c8edd082a0be4082836301063b84b268359225b00741f782570c123bac297912d02955a7620a8ee107de0d64b2680f91daa06c422a843f0fde588e918968d02954f861af81e304c60b9411c89b38f4e4b7c91892c9001205124b1c0f92cd524061af8ed08b53258c90440f9820603e477189b312023bb476f85a91dba0a1c95dc2f1263903e608180f91db209fc2b38963803e020a07cc0f91dbe4aec07c8edf0466040c0b98f8501063ba47708167003e1fec7688375277e0d940de8eed165211847739187240916a695d85a912c524064d98eed27c23b64b1182871dba240426496471dcd588e4d98eed0b52040cb4e8edd12c7258cb11569fa7c63b5ab4ec2fd26394f8608193e129cb09fc04153e184fe007417c82570c56189477189b31dd94c369f0814a81f303e448052bb850e0f8c76e490182064abc76b81e3046601a40e493251db60b7c95d825f050e3b74169969d056208e43d187a7259a48c498683972d3e3b8c4d98eed05fa038c2d4808f26d62404769815929c95a7e0348103264a3b6c9578ed725760a1c76e82df03c6097c11981c92d3a08e43d192cd21461974b4f8eed0cbe3b948f492370a0e100c0b381730a8d4aee0348103264a3b6c16f92af1dae078c7c2808302ce3b8400c80351da245341b082631dba0b4c11c82b10f462c0c3cd820508362c1207cc0f91db209fc315909681f3132c77284c71dce12bc034810303925a7c77680f91dba1d9420a82870ff64aea07cc2e702064abc772808b1dd63b9c13380f91dae078c11981672d3a3b4411c9273269d5a7e17e93bf099e00ac071569d9db20d84b1154a59dda1b0c25b80f90c120b540708521294a3b4403181bd2d323b641798edb23ea208c34a969b8e463baab4cc1bd00c60d940a692c925b24b7c0078240829b0024005814ca94b1124a5256978112079c4cd93b51dae097c134940f1c7d4de6120928326f151463619450ad2b06c40d996939da25a461b68edeaab30db40af81272ab15a3e0f282df04ca08eab45c10d2d123b9a93ed27d00f15a1e0868ee72d1203940828e3f02123b54b438ed9036200ec04480cf019a5a3c771968b04ae097412f835900ea22143a682e1252a3b7c0a5836706de1484a83568f82123b540828e3f021a3b9c072873d2d1b14bc775568b8062033c2265689896a3baab43c1b105be3d029cfc2d705624e7c98656538a4214bcb295685837e06d47688ed502ce595471f545b85f200b4095945b0dd2554c387825ca8b700bc01682f90c5e09742ef945aad074a54b3e835906da052c768567d8c4a1eb2a72d3791da1485625a9214a7ff197415652bb82e63b84253911f1dd22d0e2308b42a30f148417391870f6a4ffc76b51878f4e48c41b0814a903b097c083940f29c91fee02794e48f2f097c95780831dae007c2b382631db1159e3159097089913c6034810501c507662b38eeb09e2149477481691daa06d4946836906b2018407283e51dbe0db476c826b00fa1d4c3ab879710160764414800b047107660da80e5019e032c06493631dce17140ec859f09b9159e77584f10a4a3ba40b487fa89e33bac1b4806101ca20742b3845d1dce43dc0868ed509e23b740da8ee50116461cb3e82d92cd23b7a40eceeb103a1fa42de81dd1daa06d42da8579257610f446d83ef1dca3b8490385cea57707743fdced508ba5a0a278c7fb103a0da4067856708b211747708ee707fa0434903849d09e21b2c76e8579091a1b04776865d10de0b7476f869106da183476c456782b2159c76a92bb2d073b9c0869568a57717146a04567a1ee07740b4845d1dd217042928ac525761f8c2ce8566ad031814b20567f821a3b9c0848ed501ca3b8488f8c7b08c61d5c40584dd0b8a3baab3ec1b305b620a2b3dcedd04e603949de95bf006a001476b96370c0a4ed476c81e904f24f329b6d36d00f959e61db95dcacef022417092c8ace73bb4b37c4c31dd50da61b48e3f016e030c257815906b259bc77384b3096212dc7718ee51dda500ca9a8ee10c1218dc63d8ed90e9a09ac946823eacdf0da471f80b7018612bc0ac967526070d64a0195db08963b843048711013e00f41b58ed904d64c0a9b1c2d905be) (ReplayFast.packedGroup 6 0x3b640d680f9038e072471f8ed128d63b7a039c0f301ee01ca11ac0f91da9055e30482351c7e03e476a87931dc616ac77380111db2037c22684511fda0fec20285211dca129c045911f02ae3b4440b8edf039a3b4c2c58eeb0afe349a11ac6090f263b8c0088ed9035a037c11a844d1fda0fec7728ee1011600f413589a8846b004476c82e5046e08d476f908d21011e4e0088ed90f263b440e78edf05ca16ac77381c71daa03dc4098e3f08ba12cc4b1860d10da3bb24b1c26b0e7121b62d58ee70f263b440e38ed501ee12cc0e58ed3010e06b40088ed900ca073c76f82e51052201477585c5102638fc22e84dd0926485436080c51036037c06e86090d7a1c7ca1285b70cb215e42bf825f1dca26a49c4803d1dc1204e3c98ed102d616ac77387931da2071c76a8eeb0b8a3ba42e8845b0a4a055c6a04793ad1a16ac77387931daa03dc259886d1dbe07347698bed00223b6416c8edd10da3b7c2d58ee70f263b5425980f70e7a38fc0088ed9243a3b5c1318361102521b62d58ee70f263b5425980f70e7a258c71f47938b563b9c25980111db203e40e281c91c7e3b4c7758edf01e614bc43645ab8b5638fc07c8ed500223b648868edd05b203d43c9510d81ba5a923c9c0111db23bac94a910d010e002476981cb039a3b4476f879306ca4a0c8965295897e4a54771512d80223b642d58e3f0f6a5a7a886c5ab1c7e1ed476b80111db201940d680c50ed248c4939912d221a3b42896c0111db2073c76f835d27c544362d58e3f0f6a3b5c0088ed900ca06b43c990bd039a4f8476f479380223b640d687928b57004476c85ab1dbe073c0e68ed11da6443491893f6a21b16ac76f8eeb039a072476a80ef221a3b8c94a8ed3010e004476c8065035a1d4c9998ed7225a031294ac4c309764a3e776928f1dc944b60088ed901ba0b7c16c912ca21b16ac76f81cd1da6021c0e48ed501de3bac0e78ed1217a004476c81ad01ba12fc297910d1c0a55cc9188edd05be1d4c76d93330ad23b5a2d5c5ab1da2071cb35528f88064efa509c3e71da916ae0088ed906ca0b940d685ab14263b540778f408b57004476c877f24e609ac0088ed906ca06b406e89830b564b540788ed7225b3b6c76e8569857e15a2846d27f00f91d863a6807c828f0ab42488397211900463b0929500223b7c0a3966aa1df037c06584f8828f071c4808a12816303d407880739daa03e471f40118ec24a540088073035a073c0e690ef1da242f477180b1028e3bb4b6190eaa1df06b40e781cd1da242f48778eea8ec31d3489687611c7d44b6039827d04f23b7476b908581e256fa008c07304f201cc76b80112d55284e0e381c5142500463b08e3f00760d6400880f100ea1d3494a93d72103073c0e68a13adb63b423b0c07301f209ec192d5691da9056e2288ee280e71d840ad8e3f02aa01ca0adc15b0ec2071c76a80ef00c23bac0e58ed3039e3b7c00881ad0196037403a874d25b64b8c50982552b32078476d83e72cee0a4c76e84c3096a0abc1928eed0d9e3b9a509c1550ec1056e3b080dd01ae034401d803d1dae3b840f4825704aa1c441b5815b21711d863b0807314263bb476880cb01ba4204771912d0c124212840c0dd21022cf6315825694275714065801d01061d867688e3f0ec25b4c76847619daa072476f8eeb038a3b4c06e8a1304ae0954ae2860906b23bb494784c305d21dfcb67882301e21d82509ced503923b7c0e28ed3002207bc0f68edb07660e6c0ed8b3d0b32284a8ebc03b1dad25f606f80cb23ae020a039c0cb01ba4eea008c1ad0196037412f80731da2073c0e38edf1dd63b5400896b504b605ac77496cd0b863bb426187231f0a18ac770897d1dc55ad603981551da101ce12f96b500e60042b5ac25f01ba095400e80cb01060042039c0730c12097c312862b1dda3b8c896c4c101963e14770835901f23b54b5a8ee7225a258c76f56b589820fbc07b84552dbe10fc76f87ef039a48c485e963b912e3baa039c25f01960374842401181ba38fc00891c12d69004671f8061035a032c06e86090c4a18ac3148eed1dc613040088ed1039e072c0e38edf1da63bac76a82e90e46021c077876f0ec61da477092cd10461a54360807304aa56640f08edb05260abc18483251db901ce06b80d104a209c41b5815b21723b5a008c6251dda18ac77184c11c7e01cc0088eea80e738fc06e825503d25ad2008cee30a5e3bb430481ad06b2052c3c087f304ea1114039800d0022332c16e82e31dba58ec76d55c581ba5712b70d23302955b5eb698ed4ad9b03740aa862504b525f6292897d0b72335640d87ee8ec3335476e42758a5e110a058c25f016207243b08ed4816309fc76f825f1c7e09d40008009016201d428cc74d252a146213ace3f1dbe0ba4b698ed5038a3b4c77584c32d9a00ec76b82752d9e03c476e56cd9dd6130c174825f00c606b49358f8181e25aaa3b0c1cd1da6021c13f8e3f2d9a1d847c096d68ec33bac26181cd1da6021c85e81ad01be037471f80ef2d9a55cc3b08ee2adbf06b417484c12d1a5b764f490770112003476d84450c124a5ab6dd28f1da55b6615f8324adaf07a476b56d5aaa6112ab69c1d12da3050c0ba56cf822e021c0d6835f19955b3606f80cb01ae0b8c1748edb1dbe4c940e781748ec3021c5f687610a4200f4b65d4031dc1)))) (q (q (ReplayFast.packedGroup 6 0x97c13d8ed71c7e00ec9aa41cb817a02ec11a8ee506e63bb417481cb1dbd0dce017802d21d618dc336834106e5072e01382d50042004411a8ee50996038c05e80bb005e006c01682e305ba072c76d8edd0ce64534317825d04aa18e418c82a528c655640ba462f846a3b9426580bd05c63b6c339802f06825b5211ac0bd017611bc11a83410c5e3b7c1b686351dda0b7476e93530ce918d601786372d82142ca2d812e8c5f0d0405e80bb005e0ba41708eed1db618dc3378373aaa65b02172c021004e041c9b7423588de02f405d82d5005a09748758772817b02ec11a8eed05c63b6ca1382e9017908d605d82d5022200b411a84c9099e13347738ee31dd63b94172825d06b217141b98ed10a5e225c91988da86e700b405d82d505ca0974094837306da3b7c9c592e88b8b1174b328e3e85cb189405d423581760b540108027005a00440718235055a3b6c16b8edd0c4a1ae418f8256846b009c16a80210022038c05d802f003600b41a18235054e097435c82570d7e0c7c1e696431db90a9e3178634846b00bc1cb80bb05aa044401681290a1e04b476884911da63b9411a86090c6e3b8c67c8eea846b097435f83cd27621eba05dced905ca0b7c76f8edb074e3b6416c8edd0022009c16a80bb09e238fc1728edf0042453476a93791dce0b7c76d82e71dda030c05a802f005a0ab433783d71e5e0d04aa992510d4e3bac09496c11da24e4477140bb9db20b9476f82d5002202ec1ee82df1db60b9405ec3a71dbd02ee1738eed099a3b942678ee307e63bac01093791dce0b7c76d82d91dba0b9476f80c3017e02f405d82d5022200b438f86ad054e0ab415f839707623b5c76981e30afe4dfc3c3878d0e7e209401d85b71c7e171411a537985ce3bb400884c926c54946395866f0dd1462629085c10b8a3ba476a853d01f23b8c71f845d11b53546266866d23111d169288eeb03de07c45d48ee903da00c400e844d1dda3b6c171808900e6033c2658ee50cfa197c2d794e51c7d16be2e084b700c2119c9a284111aca35ac6a884e10b5e1d12928c031089d48560da9214949b0cfc5269250a6bb0b9c297860d26f14d6e03180652cd23b4299cc4b7098212f47738ee31dca024c42f52e985c23b6a963c07318f63b849b9807708ba119c7718ee926a618ac5d4844ea42f12dc17492c8a41b0194039826b06ba4b5496f9677036606f476a8ed102d2461e9f48ee88ad30bac2b4490b84d2242a896c07309a23b9424a84b109b93e1e267801105e213c400c8764903b3b640f18ee30f3a1eac96f87f32cbe1304173860d00ca50342228ee1001a014477580f91daa06d496480e501ea020c1438edc87f303e476a810d050e3bac0da801100d23a3c8868eed0986020c00f84151dc21ed476b86d10c1244b476c81e305ce2074771885f098e483422587fb05de16f4290823b1dbe1e9c39183f8903b3bac40e8f870f3a3ba43d5816b0fe63b44297940ca25b0044034810d050e3a3c8868eed1dd6130c041801f0f6a3b5c1b1856706b25af477196a31da1443617892e8a17b03bc03b508d81f238fc76c826b1db2182407c8e3f08be130484095e52746390476f8ed71db60bbc2b450818f564a343f9874d087e001c03d497d88ba01cc26082e312fa07040df81b51dbe3b4476a82ef21021824846508185de117403984c121024236846825f282209f476c508d821201cc19481690d823ba429285c1242e110a840c60d1db209f41b6940692fb117403984c100ce0b8c04488290e9a42044be860d1db248ac76b803b2d6e01e24bec08905c6130403380730ed61fcc414874d08ba25f2840c06700e61dac3f988290e9a1174304897da76e214a436c07300ce03e420a8ed51dc206d422a92c6852b0b8c14a481787ce3b7a3c9c9e9087916ae76e841381f2587211ec62b1db1072e00882d505ba13c476e4157a77e3bb2079c0f91daa3b440d8918680233bac0798e3f01f23b540088ed1039e5ae2008c5ab1dce12d40798e3f01f23b5403987931dc6004476c80df02ae073476f82e506ca072c30484511fda1484772808b20ed055e0088ed901e638fc0ab82d91dba487476b81e31da616ac77380f91daa171425a87931dc606b406f836127ee098c3bf878124e6209411e860908a23fb42908ee50afe16d20abced3010e42f42d58ee7096a01cc0088ed9035a0d8466540f381e616ac77380730f263b8c0088ed901be119c2318ee91dc2483ca0186090c46148429e8eeb1dda3b4494a82e72d322fb476f81cd1da503ce2d58ee72d1216ac773807302ae03cc76a84131c7e205c76f81cf1da2073476980111db20d849fb877f07d249cc76e921d1dae078c131823c902f03ccb3541cb80223b642d58ee700e6072c0d682e50f263b8c1b29699253e148412f897c839716ac77380730f263b8c0088ed901be022c04380bb1dca3b4c20181cb039a3b4476f96990a42112a209c5ab1dce01cc0088ed9102e021c00080091da6072c0e68ed11dbe4fbc209481781e63b542d58ee700e61e4c77180111db2037c40b8eed0c46483c770886d05be0b6476d8edd2bda3bac63d84950b8a4ce2436c5ab1dce01cc0ab80111db206b49ae48178b563b9c03981570f263b8c0088ed900ca06b417392c926b64b6c1328c7b00ee3b5c7708035271d204e29e8ed081e716ac77380730022) (q (ReplayFast.packedGroup 6 0x4de07a80270042004405b80e301ca011476f80bd1db201940928ed3010e04a409380b5005e0a0439f865d0ece3b9409b81d50c6a1ba433783df1db60d640ae81e725aa1e8c96f92cd0ffa4b2414d8187074d0756008804503aa3b7a09bc011024e04a40228edf0e7e1d9c77282810c1204dc3478ee28ecf19b40ea86e88e7f0a0405b80451dbe04a4093861b2ae91a3e07a80270042004405b80e301ca011476f80bd1db2049476980b5022212e4317ceeb00ca021c0dd929f018a0d6494883e1072e4dfa140c0f5004e008400880b701c603940228edf017a3b6403281251da6021c0948127016a0444017802d0e3e1cac3748eeb03760a0477284bb0afe03143b4876b2522206c939880326fe16ec1cb8521074e0ab476d93db25a90e9e32e85e908f65b041f98ee281eb02dc0948127005e03d49178ee281eb009c00880b7017a3b6407a8eed2c5e3b7427885b681eb00bc0928127025202dc01380210022038c05e8ed90c3618d407280451dbe01947698087016a04440ea86e91dd606ec062876b2522200c07a8ee5050319b431c41d58e560dc41ef40f583760fccb5840b7817a3b6403281251da6021c05a8111095e03d414080b71dc607541d340b78502097c05e8ed901ea02dc76d84af019e01940928ed3010e02d426584cf1dd63b9477681bb0afe1dac401887d2c7216de1358e3e850302f476c80f5016e3b6c25780451dbe0494769801105023b8c26584cf1dd63b9477681bb0cbe4a4a140c0bd1db203d405b8edb095e01940928ed3010e02d40888281074f3bb42668eeb1dca06ec2bf83f3018a1dac94888032d5d0a0625781251da602d4775860d0376390a07ac0bd1db20494769812900e60f1c7738eed098e13147718eeb0b163b94306857f03aa03d471f80f101de3b7476a81691dd2117c8468d4e81eb3b4c0398ee7098a3b94775857f1dda03e476a80f51dba0fe407c8ed501ea3b7476c80731dce131c771860d16ee0a0440e8ed683ab58bc76e826b2a8238fa05bc1251da602ec25780cf008a3b7c05e8ed900ca04947698087016a03143b492c90ed64a4493988232586200c05b8eed03aa132c2628ee31dce18342db80130f3a097cb178edd074e19749978690874f00b41d382ac8b6f12bc21f885308b6597471f41d5824a3b4c04380b5095e02f476c8065018a4a443b58803016e04440168ee503aa0ab41cb937f1dd5075677284af010e02d4032876b100619747a881d50afe3baa0eac4af005e006c23d847907e2124c2148ee0816f12bc088802d099e13347718eeb1dca15fc9bf83f30c5d011605e8ed900ca04947698087016a044401681b9016e0f1c2db9291008a12bc26784cd0ed63b8c7758ee5100615fc9bf83f30736075423d4045816e04a4093861b016e0f1c0928ed3010e02d40dc80bd1db201940178127025218d43b588030b6e4a44088802d1dd60114772857f26fe0e6c76d93b10cde1974374847b07e63b8c2a196c0808b3b4c02286398b0a1242022c0650cba19c40228eda8c6b3bac25f84bb1dc63b9424cd6c11aa212622dbc0b7078e049476981b9017a3b6403280870252049c05a802f018a3bac25f8ee3026e177a1e3c021004e0044072807301c6132477340b7824a3b4c0dc80bd1db202d40888021004e00b40088eed078e039403980e31dce131c2628ee31dd63b9430687230afe18d42928ee9016e213c40091cf10ee075632e93b11db502de0398ee71dd61314772857f016e4a4440d818b0b6e07540b48ed48c6b469c66a886e878f3bb40928ed3037202f476c8065010e02d431a966f0ed20314964927310364b0c1e385210c723b8c306844500261d9a31cc521024a3b4c0dc802f0a7a3bac774872322f60df477343c7824a3b4c04380b5037202f476c80652cde1da44119273005e3bac1e3860d089e3b8a1e3c723017a3b6405a802d239e19749d88edb18d20d641e346359dda02f476c8065024a00bc30486350e1e1c441e38639096e130477392051dc518e632e86091dda3b4c0dc8087016a1da4411969b0d2d0f1e0928ed3017a3b6409380b5005a4ec476d835d078d18d63048eed024a3b4c0dc83bd017a3b640328129024e02d400d802d0dd217a42f093b11db60ecc0f3839b0c6a0a4c157966f1c86097c1158ed703fa3bac39a87231a2518d604380b502221ecc96692910ec6063c26084bd0af23b8c91b8ee4878f06e41de8065010e0a2c1cd8c690766319c3d392df0faa4b2434783c6817b05440948127005a097405e8ee30c6318c431c86e8817b04a4093802d04ba09540928ed3016a09fc71f8f81017602f2317c47b03970e5c9ff40bd854e09fc71f8eed0982019c12f808724d600ec13c8ed6817706ec77540b585aa072c776802d017602d4312825c816b072c77680bb0c4a0d041ac81cb1dda02f405d80b505aa00b412b825f04fa3b7416b82db1db63b7c337836d06de1ba4768812d1da618bc13f8e3e8c5f4d541b9c03b23823b5a0e5c0bd01760b54016867f05ba3b740e58773046b09f412b41cb85ba3b7405d82d5005a072c13e8254839702f41718edb0ce60b7476e82e91dbe072c77180bb018602fc05a82d5022200b41ac834106da0dbc3748ed10a1e04b476982350c120dcc71f83f92d3a3b9a1b9c76f028a3b84918920727aa1d4c7738ed708ba574211ac2572456) (ReplayFast.packedGroup 6 0x11476881bf017a3b8c29780b5055b1834b1780f48503031476983b1102d075605881d4847b133433882ad032a12420eac0451da202d40a4c1bf1e8103d6729941d0889031605e8ee3008a3b4405a8087018a3b740588eeb097e55ca062c0f51dda031476c80451da206dc05a802700220bc41e3814909e23d0471f414981ea3bb40228ed1036e021c05e8ee300c602d425784cd09921dac7728eeb1dce1fcc1f9852f0b8a10f207ac0c51db2011476881b7010e02f477180b50c1a13040ea82811dba02c407a823d1c7e0d940a48ede8503075405e8ee3018a3b640228ed105d60bbc76d8edf03ce0d949ae8eea83ab02f477180c51db218340228ed103aa0d840e541d5808a3b440628ed906c208f20e5c0bd1dc6011476881110042009c00880e500e6038c77384c51dd61e0c77240c5805a075406280b11dba0bb411a40c58502011476880c505f2072c76f40c5810e011476881b7016a018c0ea8281018a48c405e8ee3022200b412e83592c750a0605e967483ab02f4771802d05020be4172839b04aa0d64b2681d487370e6c76e828105f20b940228ed1036e021c05e8ee300c602d43128eed04fe130413c8e3f10523b5c3a695be873700b41cd827d24d90e6e04380451da206dc05a828105f20b9405e8ee307363b9c259811106b2332a1cdc28105f209f428242e58c1202f477180451da204440108027005a004407280730162038c7738edd098a09f49368eeb1dca0d643c14281808a05fcad0802d050202c476e827d24da0d041bc42819dbe189477680bb047b02f477184c103ab01147688087036e044405a8cca839706dc0438063016a04440629231017605120a3c4c71dcd049e02283611da102f605e80451da2051c093414985de0bd476e8edb016209a472141478c5600bc22680bd06b20114768802d01c20974093c3611db102f605e8eeb008a3b4425781bf098e3b9c0398111016a132c772808b199502f60228ed1016a00bc00d8011089611342908609028e3b9c05e8e3f01f20b940838ed5010606c412f824b261a3b6205ec0bd1dba02c4017844d0c12112c05a81272462573c11e40bd828e3b9c0108027002202f4086910d2ce5051e7758073005e1134304844b0a1614840228ed1016a04440df84b525b2021c0a68ed31db204ac318413780f2001411c4127808a3b440888521029102f60228ed1022200bc05e82ed05de0bac76c8edf1db6112c22685210c1225dc092d28318d102f60228ed1016a04440178021004e004407180e502123b540d88ccb010e3b4c095812d245d02ee022890080cb132c775857f1dc9011605a8111005e049409381291da6021c02280bb017a3bb417882fd05ee0bec76e8edf1db63b64058839b00ca051c09b8ee31dd61264772937f09764a2209bc045017a3bb41788edd05f63b6413382fd1dbe0bdc76d8f6b008a02f477682fb1db201940928ed305fa3b7c17b8edb0736079c1788edd016202ec0708087016a044401787a325be4b3494592c90536063c25c865d026d051e05e8eed0252049c30d40bd808a02f476e82ef05d60bb476f8edb1db2051c3d181cb0c120d7463441cb828e1e8c02280bd1dba0bb476c82ef1dbe0bac76d81cb1dc60d7443541cb808a03849964147824a3b4c02280bd1dba0bbc76f82eb1db60e6c1768ed903ce02ec07080b5022200bc966928b0536063c32e865f026f15e42488ee4817b011405e8ed905f24f5a05ec045019a006c05e825f04d25b1205ec0b10176011407081251da6021c05a802f1dd6130c05e8e3f01ea3b8c9a880b11c863b6c17a90d91dbd03d6058860d133658b476b40bd817601940928ed3010e02d43b49273017a3b8c3f2879c817b0114070802f02a6112a05dc125016f02ec7694045824a3b4c05d80270042004405b80e3028e3b5487b81371dda5acc76e84b701ea03940228edf017a3b640928ed3010e0754b104147826e3bb4b3781251da606bc0ea81cb1dca04dc77680f5004e008400880b701c6039405e8ed900ca021c05a8111005e00b406287692522208c1408e430d2e3b6c32e814683ab075477180b7005e4d42140c1251da606bc05b81d51dc600bc38f9351017a3b6403281251da6021c05a80270042004405b80e301ca031494881d51dc6072c77280f5008a3b7c0948127022200bc94f8e4306b23b6c1f08397031e15e424886730dd2150c313845283ab072c77281371dda03d40138021002202dc07180e5008a3b7c05e8ed900ca04947698087025202d4088802f0c1a13041d38ed5035e03143b4929f1ca649bc94888231dd618e41ac80130cba111434b85ad0e3e59440c741cb826e3bb407a80270042004405b80e301ca02f476c8065024a3b4c04380b5022200b425e81d50e3e0a04771860d074e3b540d780c50ed2390c94888231dd63b6c9bf81cb0d2d0e9e07280f921ee58fca088e3e850302dc017844b03aa1c7c09b8eed097a009c0108011016e038c07280bd1db201940928ed3010e02d42908eeb037615fc062881b0b75075609b8eed097a009c0108011016e038c07280451dbe02f476c8065024a3b4c04380b5022207540ae83e11dd60e5c0dd928926fd07560ea8ee3026e3bb425e80f5004e008400880b701c603940228edf017a3b640928ed3016a044401784530c1218ba0eac1371dda02f476c860d0d1d))) (q (ReplayFast.packedGroup 6 0x58cc96440f381763bb420981070106007c902856701e515aeb3380b101763bb42098ed101f23b5477584c303623b8c2e2852f003a01444f48ee1281a0fbc76c844504fe1824b6e835904b1104eb2e84131dce03e476a856b2ad2189e26383f927ca1d922b5c0f91daa18bc2098ee71dd6170c05d8eed0986148477185c500a23b849d584570fde1f8c1f4856b1dba1c5c14383f90da219622e2c0bb1dda1ed476b81070106097c13f881c882703e476a96370b8a104c77545c58c5e03e476a8ee52c363b8c29e86271dd1104e2098edd082a3b8407c82871d1e1714268862f002213c477686310a7a1d942018ee90ba2159c2308b490ff63b62318c4b508263b7420a8ee10b8a01cc268862f0a4203e4771845507de10f43f792c3103620242dc84e10d0a1a2c436816b0ba22622278c4cd05e213c2317c0f902d63ba431786311dc63b9c2e2845b1dd617442928d408c6318bc022801102be05ac77480f91daa55a405d8eed0f6a3b5c20a96bd2bb118be0b58ee901f23b548f486271dce576c1f483f91db9189e77284d108263b741438415020a3b84253911f0f2e2d0a2e2c0f91daa171cb2e42f3836214a43c9423582d63b4411a92c305e616aa2ddc4b308aa4f1a179c4b3082a041490e83631dc23b5c1ac845507de5a849d6843e846b05ac768827f01f23b54b0d8ee50126019c00882f308263b74278810506c6425c304969c826f3b8c76c81371dae16ec7769629082638fa09bc2d900ce01cc25780cf008a0044b158eed099a3b94775808b07e6171411a876910524b24939874d258610f4b298359026e4abc71f4235836a06fc76a8ed101f208d471f936d11b516ee16c8301099a3b9477585c5011601cc25796471c7e00ecb2a89a90a5b06d476a439986023bb42668ee51dd617141f9808b03c2019c03984af008a004411981e903da3b5c76d82d705625a143b492c9232a4c8496190a3087a10fc33096530a5a14ac29788671da20e64b484499837e0704b4942e585ca133c13e874516790b961f0801105c90bce03982f905e60bec76f8edb1dda06f4044921687c30f8413e940687c348ac76b803b02123b540868ee700c20394b4a827100ea09f496d92972d123b6cb3b96872d250f1e0f0939f1db50e9e76b80cf019a3b741d386b90f1659221d3c0e50d821384192c5c11dd501e601d80e5217a01e476a826f02123b72170c26901624e720abc3fb01621384361815681e703cc76c42a78bc6181a140c2fb0c4a4cf211ed0f7064902ee05d8edd09a208f487b961c847b3b7436584c900220a041708def01c6024476d82a71db2189435e86b9244608f2153c2671dd20b8405886cb09920e9c946874d07d23b5407c82a6874f390496a860906ba0d8435e86b91dbe3b44911823d09a50b8617e93d6854f38fc03e846508be3b8477183fb277d0a0636584c909f23b742e4961c817b211471f40bb8d961324008810d050218241fc86250c4638fc76c8ee300c213d427c826b01763ba42e48eeb1daa4a540da80ef0ede3b8424e8ee5054e022c768963500d64d8a05dc26b08be02ec770849d1dca12e41f9843f21021fcc72087571db601ec2b491d6817700f41f7801104d64ee403d8ed10e9a01ac3f480bd017610fa140c0110992043417882e51db21694365828109ea13e42e48eeb1daa06d41708e3f054e3b4403592dd01790b9613e933c85c313c41439374854f00440778f4126c60b7c7658eda850337bc26486cb2426488c2d28011017a08f6b098650846b1494b2c41d580c21eb435b8edb1dae0224170803b24d50536176814d1dc6095c30480110c4a3bb499c876f00e6072e2828ee6829b0bb459e412b85de491a092d2e30cfe004417c812b1db6197c0928ee30c564e5476b90a31dba09f412b80290e8a217c773412b897a19fc237812b1dba09f494b8773247d04ae0458045016204ac3d6836d26b63b4441481b7025b4574769412b8fd20044304862b0c3e18a477183f3088a1484aac8ed110d23baa092c3f30fc212f443b865f0b2211da062c19f1da502f6086910c8177011401480190056024c77284b91dc6188c9cb4045817a3b8cb2680451dd502d612f807c808b00b40928ed901760be40a6835904aa011405896aa808b031476980bb029a0d6401681251db20be412e812d02560a9c0e58edb0112011476881bf017a3b8c29780b5022242ea0e5d3371cb505360928ed901760be40228ed1037e02f4771852f018a3b4c096812b016a044401688970f021fcc0a692d90112022c0068edb1dca11141d88609284e0974339836f0dd1053601680b10396075476e40bb824a3b640168edf017605340588edd05da072c0eac6090469053676f80bd1dc604440228ed10176225c3c087f32546049476c81bf0a5e0314769812b00c602d401692d92cee003476d844505e6182411e825d1dda0de47b9870d0e462762093c60912a9049609381d51dba02f477182811dda183409280451da206fc29780b50222072c0a692d8824b02f477180451da2044417582ef1db63b7c1b28125112d0a060ea8edd008a3b440df80bd1dc614bc05a811105e20f1c85d823d818a3b4c017802d0112022c76d823d1dc907560228ed1037e02f4771852f016a044405881d51c7e03e476a82e51dda42ec016808901163b6c7728281073719c4aee42e58162) (q (ReplayFast.packedGroup 6 0x4cf207ac0b31dc601cc18091c11dae03cc71f826f007605243aa87bf2cae3bb405896a90d82046c07a8eda82370b5c15840f580da01cc18080f31c7e004447095692caa3b52059c073016203cc71f80610c564e5476b8eeb007609bc25a80b31dda1d1416e825d09323fb4772808b24d502ce3158011099e072a039c0f31c7e3b7407a80b31dce01cc76c82ed0c560b92039c0f31c7e09ac0598ee71dba03d4037811b01e638fc00880731dae067c76d8e410f464a34966874d0502051c772809301c60bc41778eed1dbe12dc906414780e63b5c0cf8edb1dba046c72087a3259a4a343a68281028e02cc77380f500de03cc71f801108de12c49068edf05de038c474861d0c4619f4776865f11dd0a060f381471dba03d407084cb099e3b9477693270529067e0a380b31dce3b7407a806f01e638fc0089361078a4f5426586c11dc23b9401e84631f8901ce0598ee71dba03d4037811b01e638fc0088072828f02cc7738edd01ea01bc08d80f31c7e004412f828304fa3b5c76c807380e61d34946968f27463b6c77684cf26c101ce0798e3f00e64cca059cedd01ea01bc08d80f31c7e004405d86d1098e44cc776936109f23b6c2de82e3028e3b640f3819f04be0a0c11d8ed70f4e4a3401d881b0e9a4ef476a85c91dd63ba494a807b266611940598ee1278212742908ee50af616d20cfc01101ea131c0a38ed900de4d8476d81e70da202ec776811b06520c8c17782af1dbe067c3d187a7259a206c14a8ee523d214847f68eed0c3a432c2bc886f1dd5067e079847b1c7d051e13e82ed0c564cf207ac19f0da203d476c827d2ac103d60cf86d1028e3b8c0798e3f01ea3b941028ee108b23b8c0a3819f0da203d477282051dc20fbc05d8eed03120a02102c49d09e903d6771819f01763bb426086d1028e046c0798e3f07e603d40778ed5040a10fc3f58281259a097c194832305d60abc76d81e705290a062608c892b6a079c76b85691db508160798e3f08be13e42e48ee881eb022c0cf80bb1dda0b9c77184c10da2051c08d80f31c7e011400881890e72117c27c8ee90b923bac76a81b5253e03d41ac9652833f051c771811b01e638fc0088ee700e6117425982051dca4d0c961880905023b6c04893571db20afc36086cd09be3bb488f82e7033e4f541328ed685030a2c1028ee51dc603cc71f8ee708ba051c00884951db209f49a9828126ae19f4ae98eec892b046c0798e3f26861fc4939847b84d63902102cee31dce12cc0798e3f08ba01cc0a3811b0022024c9ab8ed9040a0afc23d8eda857f046c0798e3f00220bac9b08327065201ac15f825f1da23b5c1b084c288f70b7c4b143c585d65b62102c1470022024c9ab8ed91dce3b8c0798e3f0d9a3bb4173826b033f03cc71f80732c4d062607985b6828f046c77181472b02046c0a380e101e638fc95d85051dda3b9c16085671db5051e0798e3f04be0a0c13e8ed71db200ec0a38eed27461eac94687f30e9a4ef476a81491dce13147758ee510d2596c8d3414988ba59120a3c0f31c7e00ec022801101763b9c77580730f121174b2983590985046e0798e3f008a00440a38ed9078a097c1418ed700760524771860d0c1e182c77680bb0d9a10e477382af00e6117425982052c8a3bac3a6874f0fd24a343f0879b194a460c76f8349033e1334772808b07e6236c0c4852b0a5e594c3b686db06b2210408d92d508f5067e3068eed05e2182400886b90cba13dc1608eda829318240a48ee7226648447f684aa829303cc71f83c505063b5c01d825f028e3b6430480730ad612bc26584cf1dd63b9477682e708ee3b841fd844f0822067c2338ee90a7a0524768419f811601cc0798e3f008a0044b2289a90e9a06fc0dd81c10fd23b447698edf0a8615048c4819f075e4e6437484930bfe109223bc4d108c612547e283f12c8a1a043a687e108ed15ae0798e3f078a0a0c76b803b028e3b6412f86090022483c77084632c8a1d349468ca51dbe0bbc0e5447baa2a15fc23d43c5828e3b6430492bb1dda18347718fed078a3b9c899921109550f161e282eb05820c82166c4670b820b34b2243c580e64aec77681471db2183477186091fda3b9425e808b05ce03cc71f8edb03ce197c1e28ee107f6483c22795811dd60abc33c82950b5e4c84774934f10250f1632f84d1097a00f4231849507e20f1440385f50d0d081613281e30076591410284f18f3e1d520e5c06f01c600ac226414784fa0bb40e5860904fa4a5c76d801109e23bb4176933d028e3b8c0798e3f0acf25f477544f184fa0bb498e414785da03cc71f82e5028d130eb06803b24f9104e92e825687f3556476f42b185620c42179c083212e4f9207cc1070b5103ce07c8ed501e60a1cab44235896606c422d8529046a003479d423588b60bca079c5ab01f23b5474780f31dce01cc2098ed10362018c08283f91dda12dc90e80831dae007c0bb82351dc6159c76c836105ce26cc9f1423581e63b9c2098ed1086208d4b50881c87f303cc77380f91daa00447c384f11dc6586c77240f3882603e40bb84131da23bac0798edd0c4e3b8c297828701760fe436886591aee3bb43da8ed70ae65a845b98b6d0d0a2dba079c0bb1dda104c76880f91daa041c77584c30f6a3b5c0d8806300d2004405896670ad603cc13f8ed906c24f8c9f092df1dbe) (ReplayFast.packedGroup 6 0xf600581092cd500d6022801102be0da400580cf01e638fc01a8169280600f4087967f2ce100f6022801102be002c07280cf019203cc71f810d26063b7490295db26c60b6c2f5871107f23b6201ac00b01e600d487b817c806b002c0798035007a3b7201ac0351dda03cc71f8ee908ce0114008815f06d2002c072827300fa1d5c405832502ae3b843119535225900d67748065006a3b72032c0f3001600f6084817c806b03cc71f8467064a1882005c0f31c7e01cc05b8ee3006a3b9c005803d099e3bac77681b5037e3b5476881691dd2119c2e08620807b02dc77180f31c7e02cc76c800b007a3b440de8edf002201bc8688edb00ca1d3494683f6807b00f401a8ee7017a02dc771806f00e602cc76c82d901e638fc13480450022057c1ac80650e9a4a3496a8239047e3b6c0028609012254d43a880e31dca3b8417b84771dd9019601e80351dce02dc77180f31c7e01cc0598ed904d202ecb65403d806a3b9c05b8ee300de03cc71f807301663b6413480b10022046c76f90d11db600f43048e41251a1d34032853d230d01960a4800a807b002c0a480351dce02f405b8ee301663b6403980b101e638fc29e8ee91dd6119c2e08fed05c23b9440484dd02ae447a005c0351dce02f405b8ee300de01cc0598ed905b203cc71f8269016200440608edb00ca3b8401e8463017626a43a6808b00164a347728239099643441ae8ede80cb030476d8091006a3b9c05e80b71dc601bc03980b31db20b640798e3f0162018400883fb00ca4b240458ee5099643440718edf05ee0314a5291e8818b02dc771808b1dca132c907406581823b6c04880351dce02dc771806f00e60044032844d21a2038c2258edf05ee5292032d2df016e3b8c2658ee501160194227860901e901960798e3f00c201cc05880bd01663b6416c80b71dc6132c772808b0ec64a2c13480e101823b6c008811b1dbe031438f83df1e5e0d641cb83b104723b4c0078065031d0316290807301663b6416c80b101e638fc03080bd016e3b8c2658ee501161dac3eb882504d200d477384cf1dda1b0c3dd82af1dd603840608edb22f61a4c774865d0a6e14ecaf840c1806a3b9c05e80b71dc601cc0598ed905b203cc71f826901620184008808903ce390c8fa92c90c124c8441192db01763b841fd8fed0bbe11347728eed01c2197c361829b0d260f049498ede817700f42319644806b02ec05b8ee301e638fc03980b31db209a405880c50c124844770803d006a4d243ff4035816e3b8c26380c50c1211341f680351dca3bb4008806f026e03048688edb008a21f42bc8eeb0376066476940c5806a3b9477680b71dc6131c008806f026e03048688edb0cbe02cc76c81e7017a01cc16c80f31c7e09a40228e410f461eac96687fd0fae0a6c34883970d8213d424984790af2061c0624137806a3b9404580f500e602cc76c82d9016200d4772808b01e638fc03080bd016e3b8c134860924223b8401e926a81eb02f403980b31db20b640798e3f04d202c403096c881833b7c0e08eea806b02dc7718fed0c1202cc00880b71dc601bc954807306023bb406082ff1dbe100c04984c7017a3b6416c80b1008a47a491a85212d323b442a081f30e6a00cc01a80c11dbe02dc77191e9017a01cc05880b31db20b6477587230382100c26380f31c7e09a4030926b10aa23e440d9346818302dc7718403098e02f403780f31c7e01cc0598ed904d202c400890d11db648147f6860901ea3904b4b8ee1251a00f43a6890b08ca3ba429e8148817b4a5477540b7808a004405b80c1017a04dc290836902bd02de0598ed9016e3b9c09280f31c7e01cc13482d9028e02c439c845f1dd258dc76a81690293592c768414781663b6405b8ee7024a01cc16c80f31c7e09a40588045002202f409b852102be0d64b1841258c1a049209bd64d016e3b9c03980b31db20b6405882ad024b02ec77640bd80e602cc76c80f3017902de218807301663b6416c80f31c7e09a405880112c5204dc22e84b31dda02dc76d809105ee038c0358ed1024a22440a34125837a067c76f40b781663b640798e3f00e609a4b148eed086204dc0928edf05fa05240cf8ed109a6023c05b419f85fa00440db8ed3011e39bc071414981663b6404484b301e638fc22e807305b209a4058814780c2051a092c0b31db2079c092414790521d82092c0f31c7e117403980b31db20b6413480b12cda02cc1ae8ed8816702cc17c8edf02370f8c03940f5840a4724a6540b380da01cc0798e3f002202cc77392a91dca046c771827301e9046e0598ee700da004426380e3005618ac1be40f59dd602cc773807301e638fc07a845f01763ba4776811b036a06fc76a81691da1046e16e83f30972022c05880f31c7e0184022801125924b0c08d8869088a3b44b56965282370b7405880f31c7e0184725874d0c124704adf8ed681eb12e404580b31dce01cc05880f31c7e02ec77682dd01ea1d044d4860906e503d60798e3f03823b7c0928760816701cc18080f31c7e02cc77180f50c12189477689b505ba1b0c08d8273016203cc71f8149006a001c01e803b10a63b8476b87f10c0a07a43df822b055e0c4208dc6c3096603cc71f845d01621d343ab87e91016165a07ac0b31dc601cc18080f31c7e00448e08ed7007609bc0a487550f7e595c07a82570732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9a002c6b50d7a133433d4003893e02b2000c0071da203ccb6880010186002c0798e3f02123b7416c82db1db23b7c002800d04de000c76b40058002002c0848edd05b63b7c16b8edb05ba3bb416c8ed9017e001c76880051dc600443a6968d2d05004600590f701e638fc0848edd000a3b8c22e80e500f9001600082db1dbe0b5c76d82dd1dda0b6476c80bf0016039406780c701e638fc022863723ee0d9c1b795070a425984b41874c8003002c00080052d1243da002c0071da203ccb6b4003801603340f4825f04ae1c4406480c701e638fc0228367217209cc770814d1db9000600580c9018e03cc71f80450002001476c800304be00341b3836f04e609c476e8ed703d2004c0a68ee0801b097c0038ed10016039406680f31c7e096c9338ed704de3b7408681090c563b9c76a8ee32d8e1cf2001c00d0002001476c8011000e3b4400580e501e638fc030926b000600ec6658ed706b200d2008c0450112021c0968eda800b062400080071da20044b258004801b001c0a44005801a3b740c480071da2002c07280cf01e638fc0308829259249ac702874d25be0014290807d047610dc304815a8023001c768800b01ca03cc71f8089010e02e476d8ed322724a02006c0071da2002c07280f31c7e042476a81b11e8100060038ed10016039406780f31c7e018476f81bd00023b740868ee7001a3b641b2843b00223b5a006c0071da203cc71f800b00023b740848ed5001a3b7c07292651dae00ec01e888500ea002428c403d81e638fc9328ed70076002c1f080071da2043477381bd01ca018412f926d2b3207bc76d86292cee4b6c9634001801a03cc71f800104de09a40328ed703d23b62000c00b01ca03cc71f80071da23b7c0de800113063b62000c00d01e638fc000803b1dae00d60f4800b019a01ca000c0071da23b7c0de80f31c7e018400580e524d6003476f80071da2022400080091db600d476b81eb00ca146401e4065801603340798e3f04be09a412a8ed8807b002c07280f300ea38fa01acedf01e638fc00480071da206f400580e506be01da006cedf001a3b6401a803d1dc201140448edb03da022c772800b0192333c76b800906b2001c76881bd01ca03cc71f80651dba01de0a2927f2b7d0196003800b01e604240ba403d806a00240008359000e3b440de800b01ca03cc71f803d1dba04347738463250a01da01ec0350012001c76881bd001600f487b8a12807b0d640038ed1126203cc71f874d04e602ea01ac0071da206f40798e3f06b200f49598edc802707a485c4011802220a49648ccb0e9a4b7c001800f18f601dc1208ee108ba18249078ee28023002c0868ee7000e3b4407280f31c7e02240048edb028a4f549188ee10ea631ea006c00704660dd2003c03502b2001c01a800b01e638fc0068ed907c21c3c009400d8016001c084803501e6004400687e90016001c0848ed5021a3b9c01a852101ca03cc71f845d0966467446d84431dda3b9430495ed1db60b7cb1b87ec802700343f4800b000e043477380350a4203340798e3f07c249943048ed70076004c9c085411dc65a2c8784013801603cc71f800707c218240868ee7021200d4290825f0f1200460be853d1dc500360058007021a3b9c01a80e501e638fc3a6800d1db20f8438780111dd214f429c8ee324ba117400980b524d9004e005800702123b5400696bb1db1004601a800b01e638fc003800d1db20f84387874d021a3b9c07280c9018e0114233807918f63b5c770926503d20dac85c400d8e9a03cc71f826b0016001c0868ee7006a03940798e3f27d23ba429e8ee308ba01f2003c035000e3b8c29e8ee901e638fc0088467001a3b9a008c035000e3b8c775853d1dd203cc71f8edd00ca3b6400580e505c220240068ee7096a170426e84e102ae447c361928e801b3b74005810b2c39001e76e80651db20b640798e3f04d200d429080b10e9a1fa494680b3000e049411d80130881001e0068ee9006a1484058874d0fd202cc46d8ee51dba019476c82d901e638fc00580e504d25044776875710164a3497180cd019201140088ee709664eac592843d1dc21824307860b000e004c1fa8239074e333c0f58edb06b60d743b68edf108213dc775931105990036058874d1dba019476c82d901e600d4290800b1dd600340928169021d02ce058874d1dba019476c82d9006a14840798e3f08ba3b9c092800d1dd502c60798e3f1dba019476c82690016039403e845d0479019601a800b019a05640328ee30a82150c92e862b04b9019601a81591dba002c07280cd01e638fc032874d2b7e3b5c0f4807384f20952032c03502b23b742908eeb00ca0b7416b8eed2cfa3b6a032c0f31c7e3b7413992e30016033400880651dbe003430491c10f5a09741e38ed6801b12fc3f4800b01ca03cc71f80610886111422e800d21ee14b44144065897e1fa400580e5019a03cc71f8061038220a409381d4806b0114008815f00e63b7401a96ad1db100d60398edd006a3b8c022801102be002c07280f31c7e09a405881251dce117403240b180e63b7416c80f31c7e09a401a8ee3008a00440af836906b2002c072876f0e7208fcb188ee108ba4a3405c90f70e9a59ec76a4073806a3b8c022801102be002c07280f31c7e0434773845d007a3b7c1b68ed904d6019603e81d90e99) (ReplayFast.packedGroup 6 0x82c10b803288074aa42019237053a19dc355837c8e6b021c2bf84bb1c4e2fb40308e5c8e470ee436dd4b90b1e15ea36cc0e720811b5e2e5852b0b9918a636a8571076e1b54819857d0822141c2a486290b9615343878403241205e236ac6d507720e3c36b868f18251b5e1c783b90d1e166452546d5a532011235bcf2f05a51a861df95b68d274394560469187820efc53b462da0661c2c398862d0cdd1a3e2ce90de8d170f0453c46899af649140cb4687871e302a339cb81071a3112338c38f162118de99f86068c5b141c9a290330c6e19c42c184cd0afa18b47c845478a0e151a338c50720661c2c9b4466f839a09022a3c5830a0e40cc2be85468ccb1eb412e82fb091d19863e2834e8c6f141c819870b0e6252a40e68d7a8c6b40cc11485ce8c63318c664462f97fe0e3c6ae4629a89240ca313c69b268918861e095b28c3b1bcc3768caa8c27545c234434381be038406a834328fa0f5a074c1af01d114ae085852a88f31bd423c4275897e09d211ac0f70469183e24096188c1702243f3428180d20a0205cc5bd017108fe1b6823e858f0b1c92645ed809e587a003c10d000d17ae2f695ca8b8b0bbc62045c1899a21d22dbc71f2a7516a638b85a88b5f1c2c3c244a38202128a21ac261086916ae1a0955a8b531bb459c45978bca52522c0c581295515eea49946881d303a4723456b836e5732214c05707fa12842144205898a08122b4c1cd21a1159e36f93ec816302c475b845f08b6115c75a40b18162159c23284611d75159e8dd84671d6102c605891bc8a870be412d454182a205d229ec3050d121b1a29dc68507ed14e63f985ba8a6f09440fb452d848a0dea295c4c9001514666bc84e903b60774761872d0e661b4c38682ef07ae35e427483b7065e57a425484f780ae4f4226fca570b3a3062058c0b12399133e82284f50b95132e21284c38856015c25444b58bf61f0c1a744b198a60e3c1c98b1e895f50841c0838f19b10e1624f83850d061a141c78c48870b12bc625868d070a3332257c38f18a1127e24f8e330d1a38da24fc6830d0a38c224cd4172a35125671a8e3d0d0238ea23dc481084212aa1b1c08500c24ada13dc4c7020e01a413d947529020bcc1b180190e1e453405a854888f31774346861288ef161c2c181cd0dbe1cd2220c0e30d5a161c2c1818d0dbe1b8ca47873520e619f221fc6a70ee510c6b3c82d2882737d473043f98cf619d417b86bc87ef4b8436243f58d0a01f21f0c089250d0f1e02d842a812b02547788ef2878b1a14a198df50c250d3e198834e87630de41bd82f908250e9e17c825c83cf079c39d4399866a45d21cbc59914690dce0ac9261025a51f4acb436f8bae221c444882d107658421b4cb071792193c5e34365840220b43e086d90bf50cce03286e31ec90c961e092ee8623060433d42e78c4a4fe2172c7090d621cb2170c58303390b7e24b901885630ac41668b56812b02547788fe1056e3fca16dc09f08950b3690d82b1082e2d2a15fc05b03510ac681d921a81fb03f405642ad80ae06a214dd2d326550a06081932484d31c243984241a7521cc211fc1cf05f20f5a11ec4c5091508ee06380d103bd08e6148909c83b3048ca4c41d58aba10dc507925883a30cd4aca95228333047c0cc41cb80a650520e0c09f089d0696287850d2405067e5f394b4831f31fc1c08c04831300c415282ab05ee07fa0c3c48526c9056e2f8806482af00b400d822a829b1a6c39741498d3e45ca0a3c335026f04fc1ab40b9826e02e4375872c826f1bc437786f30dda381c6f48cb91c1e04dc61c81590ae20e445bd91fb1fc904de37686ef1c1e1bcc65c86f11bd2030412983351eb215c41da960507b904b602c804f02f1046e1da83dc81830cd492d40b98dda02e470386ed01820e3c61c40c18dda1bbc70786f319721bc40608de881e70ed4aaa40c1866a05642b8925b017b18dc2a640b98cfe030405e86a1017203cc096813706162f2c1dc811a826f1bcc65683cd1a160ef436b86c710b221843e687df07420fac0d28aca825b030405e86a1017203cc700867f0daa04b409b86c710b2210c33283b51a160a441dc8bca826f0ee41858bca825b02f406086a1017203cc61686f11bc21bcc656839112e22dd208dc38f185903d626885d081e71ac435986f10de603cc4ef89dd1bc632cc1ce83d501c615c482240f38d6603cc08d839d01e9046e37886f30236327c1e68d048237046c093c5710b95049618595b90fba1b1a08dc3bd0cfe1bcc26886c510c21f7c08d95b903a23e2a08dc11b079a0edc5cb411b98be25b44b783d521fa3e2a079c6b10d6619fc37886f30dd61b5407984d10d8a2164421866505221cc408d8f8b0b92042c4d1800b071e240c1dc892a8237327c4e489cb07aa549c6c2859f158503d637986f1193e1bac1c7839318424bc45b540f38d621acc37587310b96173c0e481dd0de215c44e489cb01c502f637780bc818b167454740c18dde1a9c05ecdaf0b3a2b3a05dc59b1b0d02e64b98e02816f024c03682fb29bd02d636f86e706f102ce7668ecf0e463aaa058ceb708c63af203ec5d7244901e63c295ff01c5004e036801280ef1a04362407585220cca039c2a10cf50196242867a808b2b7c2ce942a807b129401ac4ab00230404053400d8dca1b741bb400b85fa450a003c2f10d9e)) (q (ReplayFast.packedGroup 6 0xfc39a44978812565216fc49705be3bec24d902c8f0f06c40a240e9a2fe422c82d8f450b8e03a23c1c23523011df63be852907ce45f23bed00f0a52467a3b9cb8706162c2a270c4b70d8613823b7c2712779048e09193dc8edb178c13d83f88daf1b5c398476ba7ba40f4303476781be122a087c08103ba043a3b2c4ef0da51d8e06580cd14761cca3b0cd6d071e300a0dcc5f1053e19da0d7c1af036e06c40de9042835f1d840d781b91fad1d867e68fca8eaf387c7104691a3fe08c41bb42f384fe5a9c315803105e6033412b43af839a0ebc6bd418b83161a4454347518dde354a3a2c083019a09523a1c069009a57d23a0c59f0b362a2a39fc5070a911cf61008d8a8e77535c2ce859b15591ce625b94508e6b04540d393fc8e47043427c4385870a126224ac49f09291bfe29285272015182e25491eb094910be54d86ff15de10bc573860b0e462ab455f87350bb22bd4af384850c311cd62178ae7157e106c37f8aef0c16005456484ff0772296c1db8a85066249e437b933b15f91bfe2178ae7002a2b2455f84ff0772296c1db8a8506621bec2eb874310563f1c54d442f8772296c217860a8d9f1b34247460b8e462ab400a8ac90c161bac37d86f70dfe2bbc57e8a7515be0b9446288c90e621cb417e83d52a4e4df4071460b808a2afc30586198b1e2b4a305caf9153600545648abf09fe0ee452d83b7150a0cc43058ae70836186493c85d715de1c8c55685d50bb22bd42428065125a0b2433f86a709522bf426883f68c171c8c55683b914b62314464860b0baa1cd457a86cf29611cd6111860f0b72121403284a9053e0a7401995270a1e06447b2460b802a2b2455f8af915361c8c55684ff0772296c1db8a8506621d0c3b68857107a182c57a85e30b72121449684a90cfe5232305caf92882182c57747238b362afa36ac5d726511b3e2ec85dd15ce190457746b7890a1dca314c2db0c7518661de83bf078229d4a608afc8c171904a5845c58d361cb200ac0150da916e616482d10c0e3f7433d409d813a4ab451e45b59a8a33ba2b5d25f21310fc6081940e86ff1e6c1014015802a4b9c31483b906fe0e041f8437f871200561dc80150c524b9c1bf440397ca164c522437f8af6164c0dd437d8e161cc42e682978392090200ac3b708060df499d954b002a15447f284030ad60dfc00a855106fa13bc1db80fb02b247ec14b8019010605e214bc6e7052d0dfe201837d267615ac27784e909ce1c4c1dc81cb02b203ec2da86e70a1605049ee801908e6038c129837e8b6b00542a88fe486fb05641be456b802a15442e5437d8e2600542a8837d002a15442a64505811a0b4a267c3dd05de52ba263c2fd07b90df62e585490a120df225dc4c70b9511d612b929705da0b4a239c3b7261e1ada201c3b70c5203ec0ac80150aa2172c82289a30a9a4bb491384c7080611cc14b80d307ba3d62239c7130e624d141e990d10cf6188c35c43f1986e164c52d4315805e007c0a042979eb2496c17c83dd0dae4d1213dc6ab0ee500562b880150b95085e05a82f90acd06ee30c8a4483171a4452f40158c5215c41dc80151f761b6c2b88f8b02b2268c2a692ed244e568c263925b2852453413d899c802b00541db862901f6066c2b885bd0a42417c0c5835902b23f441f183e920ca412c0ee89a320f215349769227037e496c201814b05f241d43c083dd09762094b31418b8ae203ec00a83b70c52066c82f83e32796419207dc5712c0900562b8801502b23eec3148722802b062c00a85712c0a268c82285bd0c5214841dc82af0a9a489c263840301f60b0416782cb03760b541898315052e085c92f84ab099d0a5e39e91a8842f05fc3d2873f0e82079410b856b20723bfc72e80e70e69085e3bc8781259a2094149873b236906ee2b8854d098e268c0718019004e0504b018504831700542b896051346173482285bd0c5214841db818b279615349138fe5098e100c992867b01f6171417793450b4a1b3c8fd947081f7463c8c28739200900562b8960513461734822817f0b7a18a429083b70b6a062c976854d244e03ec263840323b640bc99281bb0ad6456c3bf878124e620949e5835929fe085c1ee82f905fa44c400a93fb23ba31a434685b8842f4efc9a2418b82b2227c3be934507b103ee4d186290a420ee4976854d098e4c9439f80fb207206ec2bf84bb0e76207c40d928b0c1639740b68fbb1eea085c9c3925b1dfe0be443f40fb8a42268c2a684c7264a1cfc16b922708de19ec31483b9055e06dc2b587790f0248c4966879b104a1cec07d818b17da182c0758ecd1ede05b4025808305a23f2412f92770e81062e25e847323c60a5c2958183118503ee2b58779251606dc08b818b01f612f48f1852b0032009c4d6892b028204cc7e440fb8ad61de43fe9231036e0b5c5f6860b01d63b347b780fb0946124c8e383f108e91cfe8b08ff70e7306ec39f45b58ae217342de86290a421ce405482c907c616d23a0d0ff1fd21cfe2bf84bb1d7e15aa39ed15b21f240bc0f291190ad516d68da91a9229e06ec2bf84bb0b6a208440d92a30c1615ac755816720211ce62b8960513461734822817f0b7a18a429082af07c646d40dd873920221534913856b08061e048d488250e7715fc25d85b48e733d4c0b081671e323aac1398036842f40e42bf857a8417) (q (ReplayFast.packedGroup 6 0x2142e380f70d861ce4369899481ef3ffc8b88163093639ac7d140e9801e013c13b81e9243a020c066964f279a18fc31e80f7036603a43618fff2bc6459a07bc04304ee013c04180cd2c9e01a406381e90e8a187c08383f11fb60dac16e40e9801e010c0278277274e020cb408107036603a480b95e3232503a6230849b095a34a2007c08500861544027827703d21d1490e8083019a593c38880690c3e5a0405f835901ca0fc40318143001e42d484590a1096e1b0c230849b268203dc0de9047212a0d9cafb811702ed003e0218277243a02fc1f8800f07d21e0a007c277274e013c04180e503d21d141ac80bf243a5a040db80430b8e06c40a18063010a12dc66587bf10521da4088800f0eb21e44402932101d23ed47d1846109c103a60278277243a5a0407482e3055e074c1f4917081d34f7413b80430aa2013c04180cd2c9e01a40f487450c3e1c4490e83f1274e0cd43cf87c101864154074906d05660a52021c277243a0fc40a2804302e245fc1f490b080870ba40a282df009e09dc9d381e90e8a487404180cd2c9e02fc1ac810701ca0fc49e6863f0c7a010c78e8f631e8a00040d8959f0d86044c6658a03072623ca021c2e9028a0b7c05f8277009e020c0f4874506b203941f8808500863e3c85a8113096e332c0df90b280870ba40a282df00c6013c13b93a703d21d1490e80832d0202fc1ac80e5036206dc7e08fb51f4612dc24d804315c60abc15982e31f3506de0d8808502261dec66584b7036d0ba60a282df04ee013c04181e90e8a0d64083921d07e24e9c8be8f5f239a42bc0b88fbd0eea0abc15982e322a9051613b804f01064e9c1f8921d020e5a040a282e91e920fa479042e984ee013c04181e90e8a0fc490e80e5020e0d6405f968105be0514174808507ca3e4c86181130982332c0df90c087cb021413b81e9009e1d141ac8083020e039490e81b107d246347d384c125610ba60b8918b07d242fa0a2c2df017e013c13b8083019a593c0f487450c120d64072921d07e24e9c17483e507e611542dd82750fde1fc49188823028a05c41f48f22828b18241ac93cd000218fc31e811310c6051479381bd0d861a544418d6c87e70f940f48277274e013c3a283f1243a020c07280cd2c9e182405f82df05d20fa478d43e583d209dc9d3804f0e8a0fc490e808301ca0334b278609017e0b7c17484b306b2021418183e502e20fa47c68113199606fc85443e587d2429a181c5bb07ca1fac2fa875b26be0abc0e942e9809e0ba40b89191211e3d2c8bb81b1010a11543d142e986b24f342fa82e900023c5c7a1853910c50ba6259808507ca42247d081b125610b7e027827701060334b2781e90c12041c90e83f1274e0c0c17482df1faa3bd4801900502e24f347b8860503563ff49f987950b750b7e027827701060334b2781e906060ba43048107274e4f342fa860505be40dc780902107cb126c021845507de16ec3d8841e85bf013c13b808305d2041c1f882df07d23f7a16fc30304ee013c04180cd2c9e07a43a293cd0c0a18f431f82e907e21b0c16f879f0ec211547ec83e520110b7e034804f04ee020c066964f018e07a43a293cd0c0a18f4174861f0e22041c06793a706ce57dc3c984ad28ca0b7c6bf858f1b110c0e90e83031ffe05ac8bf430384ee0fc417483e91fb50ba613b921d07e2578c0b59546817f487405f87c3058a0b8a16ec5510f660fca061c1e9009e09dc3a28083019a593c38883f12bc60d9c3a18176817f1e042f680bf05c6123c06182dc85c74c641da91fe85bb487417487d502d61f8205fc069009e07a413b8083019a593c06387450c3e1c443c09319066a1e4c2f686050c7e041c065921d07e24e9c0a1879f2bee0e648f787dd091e030c05f82e305ba414c79a9145210644fc0d193a527e502fe05f8359274e1f5c3f081710aee16f41818f4d231a42448bc8fab093639aa3f0d19105ae458a3eec277009e07a44d24781858a1f7229cc5390f011f761578277009e020c066964f03d21d141ac921d07e24e9cafd80c30fae0ba43ea816b218e0fa48c847d78fae0b8c16e90831e6a451c3ba81711f311f5e3eb82d722c63cfc84381710eea3e7a3ebd1911e9a42440b887751f551f5690e82e90fa9030e13b804f01060334b27861f03d21d143888609020e033c063921d00d2030c17484450fab3fe416b9006888b154413b804f01060334b2781e90e8a041c1f88159279a18fc1f9c5d11ab10ba690e82e905c60b747f995e32279030e06180bf06b214a40a587810fe6111422183ed07e6116ca3e87930922476417191588f871f0c8c082e322811f0e16b82dd22ad1f0608b95f684eb06fc29796e104e91efe04392b48e87024c37484090e8506de8df849b1ec50666855849b1e4d045e04791f90f26066207bc4b700c6021c0db81170e72332c07b908a8237034408d47bb87122c0234ac4b705ba1b0c34a454b8e26152c4f286e70f651876378861c81db03b407b8f228f470fbc3d147b3a9fe569a3c1c78321211ebe3d7852f0a4e46823d7d1a30a5246d23d5c7ab07120e1c5b847ab965a0e4c65447a787262caa3d1c06709824b123cfc7110f3b0cd41bc479787ca0fa47fd47938dd21e36287850d00651e263c48cc707262cc23c4c389070e2e0239ac735070e0e4c53a473594220e24513403f81d6) (ReplayFast.packedGroup 6 0xa4a14ac0c5052a15442ab81bd0e1a1c2c1c48c70852b031409282df052a16741f986eb0dde1bc439687310cfe0ef454a86a7152e4d6454643f38b3a0fcc1c48a6087e7005c7bd870d0e5a1cc417e83d52a4e173c1f982e51d8d0fce00b8f7b0e1a1cb439882fd07aa549c38c8873105a0fcc207898715290fce91e86b907cf11f40c6950e85bf0b7c3a08d2485270a4c5d542df8b3a166c54442959a6616745494125824a338406283e703431c042ba81bc824b3394062812519da338414a8cdf03420f9c00b870d0f0a13a416f872d1af21cc420786a507aa21fc2564301866a0b6a16fc72d037a4cec34d855119ce1d44674412599da0c046758ced19c20b7c1c48c59024a0f9e2ca8ce2824b005c38689690e5a1cc41dc867f05fa0ef41ea8b9f024a549c76043e5870229821b7c701284a0a5c6bc436b8dc21b9419c8367829a49042d043038bd256c2180c38f17e90ba68f495b080cf019c7c440c5818a34bc2c98a8a85c73acca9b40c58b1e0312033c06710690b7e14a8cde85bb0e2463742b9805a542a14ac59b19c10a4e1c783b917f109de2cf85931a4d09d605084a8846b3d1c371848500ca571c2c342159a7610746ae41d3802e1e346df8032837f1b8c36e85830cda1cb20c0c017030106f600b8f7b0dae1cb20dbc1df27d506ce243844083571a9c99b41a198b20e246764199898648f204cc041056a079404c92ff0525036e38c91031df9036622c912081af1774a2040c9a6024172037c459215d01b6346943480d70a448a440698d0253da012c6b90e59008e27f851e80431ebc8094017802e26bc0108023019100861c4889b0b3a253200bc069004a01ac0bc8021002e0502012c06b00da008ca0d8375077a50c4012954b29de0cf41bd871300de0e3c064c9c10b3a2312037c551128624fc49b892324c6220c33f868d0b5a247c26f89290b3624b448c4025804a008c49f89f3121e01b4035870d06f60cb41ba83bd0ace15440d08923123e1bc438c88730f9a0e842c7817f0b0a24a2012c023071e2704012806d00d627cc2b380d70042065c2c240258b1e2782011c0231cbe0662011c0d901ae008c1ef802500de190c32780c9078606ca064c1bd27860e1c47384372532237a037c1b7004a01a40df86f90192265c4c5806f292e222c3a486c706020c3446c864706de263a037c06f00da19fc3428683131e3c4c4c840c981b2035c01183df004a06fc1e181bd0df203241c381ab0c8e1c0c22e88f101b619fc1fb41bd80de01b403581b081b701bc036806b0c7617a4475868325f1032606c80d700460f7c01281bf078606ac0db80db00de01b435e80c913f63fac1b0901508be10dc88b857313a5032632a83c3070201b40358069037a24dc0648289042a24141858ffb028b0d8488240c981b203240a241bd80da06f20dfc1b7004a036406b802307be03244cc8a0713f20e1c1c088f71286191c4fe81450702250c1c388f700de01b40358069051207e410a905d121220ac41a882d06161f2c3dc885905721b2426c83b5116a25ec2ba83bf0d4239549d79104836f009406c80d700460f7c06d864d0c9218fc0db86bd03660f0c036838711ce06f634292f71fd5009606c802301b60324036806912ca009432686490c7e234419481b712b21af40de40258046259411a8949004a005c4ab842b129a106c0e981bf243e256211ac5730aea254450488b483a725244ab8023129a106c01280170856259406c80d707be01bc03480b11f761b2c4a88555219d06fe4ab894900de01a44af81bf07ea134405841bf9292255c06d80c900de009400b85730aea2544215894d09f21ddc9e24023a44615cc380922301ae15d412083b5004506f634289f111c6443a0dbc95f070e23c20d9c38711ed06c680a900a835701b403580691d020d8472b41a180d601b42b3806f1f29066694e9299004505161dc8326828724b43718f4682271ebc80841118cea19ec17b95c881ef0f541ce40e999ee36dc2ce8ad6817f02fc73a40c3811e50ba05fce490356068478140678f72563a031ce2528f636f2021c5950b1a36ba004c2f3009e09dc04180cd2c9e1894004400f801e0e3cab3400f980a0e4c587400983d2013c13b874501060334b278609020e039490e83f1274e01a405f9681008611140048067001e116c03180c301d23ff47ec8ef70d86021490a901e81d3116c2dd830325863bd477788090b8e1382061cf0106064082031c4b308b60d6411a852904ea110c961880901861374031819881871544792830322bd018e27084dd2112126c78b400f8c120d640078fdf214a115c13a90c0801f031c2a8854b06b2039403185510ba2003c29284bf1a82273c22b90772035018e1ac85c3001f40d48f08f6d0a5213040429076801309dc0278083020e00248e883f1215e48748be80cd2c9e010c2a8861f001e12f48e580c307ce467a007c069009e09dc04180cd2c9e07a43a28043088a041c004902507e242bc0d893a71ebe021405f861f0e220d64072921d20ee332c3df811320de3ef43be83670f8100260278277010607a43a28043088a4e9c90e9681017e0d6408380e507e2003c77c8f1d1ec63d147ab80630362171cacf846109c2202440292a3105200243c3400f809e09dc0418043088a4874b4080bf020e0fc4007901708c2126c7ed902b01d2)))) (q (q (ReplayFast.packedGroup 6 0x1ec40d4850d005602347bd94a1133d14361268341066a0dec3eb80e312ae143431481dd0cfe41142e7816509a213844db86c511f22a8447581f90efa21624aec5510aba158c0de8ab10b26366a4acc8f1066a1c24126837707aa0f3411887b10682065c0d4883729b2183ca878957011a024c06384f9094d255e3d8824d0fae11dc9d9803292ab23c419a824d24b523c61da870911a20e244ad89510e5a0a5c39882410cfe13440e686c50b0e216423787cd108654dc478495192a216742c78a6892a3323c2c98a64929b03441204949871232324a1c3c1287924a6538859d192d0a5e2e782970e6123c649488f0927f1c243a14937987a165460b49319baa37745e0807519fd24ae017848c92531674a1b492394e62bcc51f8e8d1505247e9f581cf02f524661c48ca6921f1c240de490b8b2635d2484ca650aae299a474c8e90b2a167456c48e99b72166455c480191d2268440043ab92120eac52549098b3a2a9247cc8f91576166c55448f98b3a167c6be4897912e23e2481c903120b2af42cc8dbc920716542ce8adc92030e7475c93448de71bc43798ca691f335fc2cf8abc91ef31947f848f39ef23c14722903e8adf15bc47548f199f6324c6e28e8d177922d637788b491df0e2442248eb98122ada474c9a11571239e578859d1ba5238e1c4838f17d5238628390330b0615f4a5f854c91bf28c42cd8c8b077e33d246dc1cf0a99236646c8ac10b362aba46cc59d0b3e360a468c389102b2054648859914c915be2ce856e918b0e3c5c54845908a320c2cf8a64908b16742cd8a62904b21142ce8824912322447838b5e916b1bc43798ca2913f32542ce8a6e913725cc66d43af875e1cc244bc59d0b362aaa448c59d0b2a287a442c59d0b2a2b82441c38f17c520562ce881490ff15742b18d9e90fb105c6c7487798ee158c6494875992621be2ce8a6c90db0ed41ec486b83d2095a434c3d52c7904a6094837890cf1a3ca0f8a4a90c71c343bd48138a16204a42fc3d30d4a4e0a42bc7410b05215610f820f0065214e0b785ca909f16745b3484596a6167c50c48258b36285a410c5930b3e361a40fc155103b076c0ba44d389de139c269481ba52e393c33b415d82ba0ec21e5c15507960dd240bc12102f1204e38995a89017540c92948098b2a2d12403c17907e205da276c4ad09cb13b427280e2900b033c06f81de90071c341ea87309003166c55347ffa48650a23fec38f184908ae018801f04551fee0fa86788fe705a41bd47f182aa0dd21e4c3c90796038a3f7cec501c50ab625282ad09511fb66a185571a651fae2cf859115651f9e269817a8fcb047c0ce47e192e637f23eec1dd00151f5e388824d06821ec40e847d58b3a163c5664341868256923e1c38f18451f061c78a528f7f1d040e847b382a200ca3d8c21b028d1dde1c78c428d430e241c98b288a131424350427784ee1ddc54747af890a57a23d1c41f0f2b0e243c9ca610b3a31ba3c8c46f08211e36341829128691e1e3e692ea8187030c54547838d521aac07145b58b6a0efc6a28c8083e707cc1554781851601923bec82d1f110ba635385e9087e1c24174477babbe1cba36bc6d70e591dde2c88a888eeb29842cc8c748ed30c4c18c80e28ec3033491042938e66072451d418f8526063a3a2c7011aee2e643a282408eb30f4c4ae475189ba0dea314c6e30dce18a23a2c0df0d71030e54d8557151902b607f80ac802f005c061454b802e152a08bc017022d1d0e00b87928e83005c3c646d7802e1b5a39cc0170f65082e00b820a8687005c1a14373802e0dca295c0170a5515a600b85688a33005c28c46c9802e2922188c0170621069600b81a483b3005c0ec46c3802e4f3a350c0172a491a5600b956c83a3005c0e84079802e01e20a4c01702911a2600b92a88c3f005c85c45ed802e333a005c0170015171e00b91c28b87005cab745bb802e3c7a29cc017137514a600b8ec28a4b005c79e4399802e0e6228ec0172a99138600b952689bb005ca3e4477802e54821f2c01721a10c7600b831c86df005c43f4317802e480a071c01701c500ce00b803285270e3c9f841b385061b4a092c1b3052606cc0928b351a760ed4b04429d866e1c04a6841b3824a06cc2ce8a4729860f920d9c3b5024b0c5c54581b3024a031424d836f05390c5e09280c503660c5c14a836f802e1c043c281bd0e622e6499d84770b0a110428684e91af20dbc0b481c90c9e21fc25685672c4610aa23bc1cd032e143c34444418b0a54f42c34317824a126c06241b38366031409282df15160c5c14ec5991a6106ce062812505be0c5c14a4187802e1a6c7848485030e06cc2618477053a0c749258440862f005c7bd84e9267635e40ee81db1d861ccc3698a3b062e195a261c69b090a061c49681f50dba0bd40a644bf8e1a06f20d9c01701c2033c06f81b2897b3c3c396449b8d361cb40df93070dbe1c342d090730b09049624d81250525126e0928294888b175c37d952a824b03140d0812486cb14741b24443831a161a092c125083f34ec20ec59d1535049609283f39a72167454c4125824a0b7614982958b3a165454842939a6216645454125818a049414a83f3052615440de870d05b90fce37586ef0de21cb43988d351a5a19fc1de86a70a0e4af469b42938e3221e43a4838918de1c34396867f29ee) (q (ReplayFast.packedGroup 6 0x1164231919e9393465c751845d232514262f48508800324ec3c784591e1600044e481a31efd142686985090065272e231845d22e127267c684591f1d271e17f80e284cb033c30540bf817e099447949c19d4a115475449a18c4a0a2233ed1e90cf9262657a85931c21036606c826713423a646d984551d2d24664c48918933b3a1422b8e8293270a9c29294088cfb44d433e44f189e2460a4c2c0050ced25fe8f486231ea114362868c8692d30bdc15248ff8cee19e4049818091731cac38a48a5932625fc4b488ff114a22e44c2488d8c0a223232fc26704d6197a4ccc99904e626724ddc9bb1d12116c74249bb88be119c89449b5936a099c1358e9e936b3a2c139910a935b26b4745435d936a0d841ae9010936b3fbc88b49b39d1644ac22e91369347351c6fb8d691bad036606c89a2911b223421549af95ea16746eb49ada246116489549a9a4ae3cc24d2c09f245a0b6a4d1ce891d061154742465fa70a3a8432f8e90934309ac06cc0d908c6117488e40d981b244a24ced10125fa44224cdce9708aa3a624c4cd65131126667398e86932f2dc421b8b82932b37ec70985ad1c79264634183f6931f44d46bb498b8dee52ca4c4cd611add18662ce861893071674573497d81c24b5a4bdc2f10d7124a66e68d8b1bb124666af8d6a8e7f1c4c2b881590e7d22ce9b38db0913f227c48c868329ee2e9406b8ba2913f33bc6848d1901ae3482410c277113e22cc410897b125252cc2c98aae92f736142c98a9e916716442cf8ad5158652cc567482190422a9a454c8a9116524a66c68d272966361a3f5c7eb1217242c54e49099582164c6da48e391c6167c2c88a3691c728cc2c98bb2913f1bc405c85930b222a7a44dc8030e1a530c3968443099a12342208883805e065a3eac7d5149e163c52547d58b3a30ca3d5ca5d0b3a307a3d3ca1d0b1e2862171c82d10860b8c99546f38faa36b42c98ab68daf200c172875909c214669be80e28823183c26e426fa16e1b0c2e1418f824a301a030c26f00c101b61c4892907121c5c468806d031e15c437988ef12a2104428392a10902151c23786d712ee14642f0870f0c821ba419b8b228a331bb43d387ab10b221cc44394dd0e4e146443ac3e30d8d1eae42194e3113d1e9e341868d1999146664c856318f9063e1c48717031e1bcc3d585190b3a242439a8a610e3205fc43c883d113514660c787ab07121bcc1dc8c99172a14643d3871902fe0ed44398c9518b6210c11c46f380da0e2438b864b0e6a16743d34519991a1574637418f80da0e2438b8b23110652e43788557031e1c6443c864b107a12bc06b864111c50df694d851880db0e2443a88d103761bcc2b8837d071221144a88bb1082211bc4bb83b900da16745398a2d06164c5428b911480db0e2446881bb0de60e4c2b8837d077225dc37683b500d925de64e859d14ed1bce1c48875071223440dd87ab07261bcc4bb83b500da16744848a771422062c931817f0d1a29ba036c38903762e5464e8b2b18b605fc14883c100da32524bbc3b903751bce4a88845075e0ee44bb897b06ae07e437991fc92f705bc0de86df0b0a0ed414c49778b9a173c6bc855109a2049438c839f10f232645ca874923d906ee1c48717297216740dd4973a4ae029c27585d292e30bec397437d876a0df2033c30700cd22d610e8fcf1f2d1eae37887170f5605fc45a47d78fae16542ce8ada92df15c45d8496d8ae21b5a470c3b511c10c7618e86d2927f178449f496586760ce43038421084600ca4b1c9630ac61574607496397f6155c5fc40c38e2e2ac42ae80c292bf36942ae8d3890ff2ac455c843715151fb643f87ec92b3176493c4957860e2f1a034cbc500d2374a4aac4d900ed246648c8ce69293049469e4923a7620eca48ccb9f00d233aa44dca7314ce035c53746d78e161b5a1d7c6e1075d21de27484ac8fc30ffc914476f80761dba030c06124d510d60f589a48083010421a42cd89260b323cac8e3138d1e4619a957881af1bec06b478789ae47b2379c8770f29112638786e5089214720bfc3b902fd0ebe37383af0b0905fe320817e8c534dcc661417f8c8a05fa286c41b190505fe0bf83350e2209341a0925b0a1a1e44af9869112061f84092889711e225242ce8593137a36c4307895682ff14340bf86f30c521c6443987cd076a54a42ce89228c532464a94417f8a1a1c5c1da8629113625543d195290b1e158ca988cc50e3240cc1cf887302fe334c71c87871a3524662ab891892ab15c41be4949957a0e7c57949319262326203aca8315e629cc51f807515f523c66e3859d15c918a665d85952a51143628686290f230cd4388824d06ee0dec0e78791076a26dc98788eb82c60a223c8c7b10e2209341a0833506ee046c361837b039e11dc04f83b50f21046e069811a8f23131c31d477d8f2235342ab8d3c8893112431d46298a1a1c5c3d186290ef91f5e6dd859915751df61da87d70efa21de2ae856312911f5e30e8fc3071232741cf8cd68f2315742b18da88f1b388c2ca8dd88c531c5c3d1850d076a1e34314877d871224a4a1e911506162e42314c3b51f861df41c4862919ad1e361da85630efa1bb41c4887718b62e5464b83c10f191df61c48c9c8c5331b45ce858f052232e43c894468a1b1c244788335049a0ddc1e6823107a60f544aa895905ca) (ReplayFast.packedGroup 6 0x481c2e781db03ba1e0c071810b0605036e1da83b90bd201041ab86e70dc2044419c864100c6191c800865d0c120f6412f8425108a09ec06d9111035e0ad44b4931281b70ed43d1884501b620c213dc5e923fe27e206dc5e90dc209ec989861d0cfe0d1443e87ed01b6498c6c9427b81f610cc819827a835f0cec19c8609222206bc00f82b5054a033407084f50c6a122a15ad0dd22960ad4b1280ad22c906be88883390c1202bc224839b0569010632083b500c6191c3d185e920020f641dc818b0832124c4ec83c7027a04fc01985eb048e2a0c14492e502c605b40b89323095a12ac3f284e128aa06bc07d91e90a1a115c86e8f4f222201048b2450da12a0fa48b344198c8e23bc39d42b5856a212c8a5434588320e24286427b8ade106420d890a80d317a413d91270cf5018e1da83d90772018c0fc821d043653641a2867d0c8e1ad40c580e900d220dc2ad860f0856466a034c18b102a0b7447486fd083601a233ec3451511157e688829117a50d16a6c806306a2086c10e820d07720ed41a2855f0352159621586dd13b1157e16e818b01520f6451f8011088f4c8c41b4345841a0ed41dc85e9151a285a054c7fb088e17bc33e4063a9b24aac03183570dca2594054806306ae53641a286b50dc21b9c1da83b903e60cec19c83d90abe4b94143827f05fe159402889d7106d159625684ab21de041c344455f80c60d5c0548345076a0ee4373833b06720b742af840f01d220dc3eb855b0b0611bc7f3455f91be0f640c586512532057c5388175100a51da1a2c06d0c8e01120f0ca0513c219dcac489ee81530ee4a6c806306ae0ed437086e70dca2a3408840a1890a11fc02f80a1015227cc4e080e3021756243c74063876a0f64085806303c201b435a83450c9a35642bb84951fc646da1a2d4d9068a0f1c3078836868b53641dc834525ca020425694a709550d161da810b00c60ee40c583d9068a29c416e4345876a042c03181e10772062c09f813d29b20f64877815f002212ac2628723068a51dc0bd43458d6a05bc2ad889e83c3018ca6c92ab076a0f641dc813d027e06040f092e5010205b40b8906713b20f1c32682871ab2551a0f0d4d902160ed41dc8063027e04f44e492ab03020a24501958902be2784541921902f600c41e3864d0aed0516ac48a8280c74a6454482dd29b24aac1da83b90216111c54582a7084610840c5813d00660d4c2f189c903ee0a8c2fa849307b22a3c0f0856500c6058c0b682870289018e2af879705121af490c87230f1a0d141c480630d0a38720f0c1e104be438c4f292e5050e3d4c3ae916a93cb27943cb872305112a3ea6c810b07722a2c1538423027a4aac21080330bc605c43cb83f9151b121441b49c98f5a2722545c10b0ca127264cc88ff05f62612085d4d9076a0ee432389c915120f6432087a3031617a408592e50102419c4ec83c6821715dc6ac8a8d036e4fac084810b15152a368778a0315171e3c4f249c98c8e0d4ca6c83b913922a26036804493931c3c32082bf027e27242f5824715060a249728081095a12ac8778688950739e4193810d095929c64e08451089e0384067803113f529bea5e8a6f232e116c8c94a6f88ae11848cf4a6582be05d2531c641054e199450489e100a22986ac48288888f3fb43fd8407088e0fe23cbc0e1019e261419381ed05110516530879707d20512530cfd706c241fa15ad14b21ba0ad47a74a0594920bc44fd82fb05111aee35d8a0494bf38542c78dde940b02441ec8a01120e25e45058a051fc641aa52ecdd71ba21a346ef478da34a46cc22e8eae8eaf175c308904f0bf5156e50785950eae387c2ad878c939f273c69c4a0f941e519ca3749cf939e2eaa52bcdc31b961a146e34a539bea50ca527c21d054d292e2f789d9831227621dfcd0f077e32fa524c0cd019e1af2503c5ef140d0bc61788326947f0a144e049db98ba276a509c2850161283e6ee94451bb125de04081dd02f524c61c48950881b1224206491f8392247a0dbc577036d24a675691a308ba46c244fd09f07d245ba418ca0f1426372203ac18b00d216744188f89105620b43e5882710b201d4afe889f12ee3a34521483195ee2bcc6c58aea80d320c47c4882b105a1f2c42c89312bfa01a2418c9291ba9062e0c5859d1459186630c8830946715c42a34a319fc6158c516ca3107820f0c62d4a1d8d6a24644e890e722a20ad47aa4a178cf625a433a4a13882e106c6c84a0f8832106c6c04a09854e149408843a1a9d20e8246fc0dd019627ea422c8df078621124f2d1af1d5611748d04337866e14740c489e48ff711342ef8fed01c21fea503d54f0ce9280e06e80cb064d27f67558459234110e606e80cb054a472433b825d08720a224fdc3272c0d27e6312867693e7037406f82a5064e19dc14486250d7927c633b89efa3fe0a2233ec4512a0219f24f4c70b1e65260e4c18dc893cb1b944ec851c93af183c7bd80328ab71a1470c45538ab627144f7855313ad2786152898493bf376c4eec59d15f114ee37a853a93b3120c33d49d381d247f43eb49cf98de252469b92d119c121f643e8dc6939340042844999a5560602479cae70b26382232fc65f13311e3e315828883471e3c13588f2817f02fc3c740ed96f2164c51340999cca3aac7648e4d1d2a39f473880ed034602624e0c9c91382))) (q (ReplayFast.packedGroup 6 0x284325818b0f4653641ec8645015202b4106821b06a206bcad78a3f002212ac2418033050a036c2bb81530a16541409787610a7102b61ab86e70dc21b9419c833b13b239fc088803308fe01fc21c86c905121eb4ac8825c814301043258a89076a02841dc92e5027e0d4ca6c81af088d0286020864b00f60ed41dc804106aa062c09f813d06a653641ec87a3151202a40d780db2b5e02842bb40a99fda1fec0188a06814306045d489c10d961b444f8407b8c8a010203ac4e92bd23fb44e04069815a4f9c05786d31382007c2ef406386fe1d3a02fd589064d01061da83d900c6010402f85b500f601d432692e700d202842ba871d0dc20d5c10d828502f205f421581c72ba902861dc83b506aa016c2ba8425078e25cc0c48a1c80d319341dc83b500d215d438e86e106ae086c0d7407b876a017c2da804100c60f641dc80750c9a01ec1aa820d043615d438e86dd01421ad4abf8919139e466c7d9851b236d02864f080cd01c2029c0a284ad05bd01ee02f83b900ea1c5c1da85b50082018c2de83d904be028435a891921ce466c0248575236e274403d8eaf25ca0a1c7aa82b722dd01ee03d87530fc6145c2b640a1877201d41da804100c602a438e86e106ae02840b685cc828b13d499180c481431c7436e86e103c21e5c1fc80a10cee05148ff82a30ba607ce90c82888153018c2ba80758f46017e0208063076a0ee402f81f9043a086c1a880a90ca24b9c0f981a9084a10ac375860f00ea1bca0f9c3b50082017c10e80630ca24b9c0c583d903e60a1406d81f589761142054c05f06a2086c10e820d00820ed41ec83b9015206bc0c581f3050a036e10480db13f907ce02f8041043a018c0dac5750ca106be0d485650849017e031805f036a018c02f92e7008206bca9c840f0c9a0ed41ec83b900b601a435a8425078e062c018802f07fe0ff4307857505c225cc25484d109d61bcc0f9816d050e551c0fa82430aaa283c44f41f383161ad41ec825f11be27ec39082d50f4a07cc123824303e9091e35a85550dfe283c8dc42438486283c03e8da08487163c2ce8ac283eb07d42aa88b283eb2b1c2c98de483e73aac8d090111ea646dc260888080d319341dc83b500d210920d7c06300be06d403182b5076a0ee4020805f0c9a018c973818b035e0f6453895db03e6172414c871d0dbe161410481f50de508268c98ea308be46620fac6b501b6106c50791b683e7018c2e680630aea017a0d7c06300be06bc0dac3570dc247c20d7c06300be01041da83b906a60ad4973818b07b229c40d781b50cf247fc0fa82eb051106d650284c90be20fe20d7c3d925ce062c53880a1098a051436e91f0828b19dc0a291ff09ea043414441458cee47fc0a28288814319b41218a0480bf010403183b507b20ee402f80a100da0d1435a84951fc619440da83570dce1b8419c833b03e645440d792e500a20a1c28e85251e5610842c188e2835f1ad424a81af083106d635a849521ce0ee41da834704be016c0da816d050e227a103c16d2996091a0dac6b50ca217d424a8eaf007606bc8d68265094648447aa91a50972117c4d791b70b9246e484f81b50ede0d8c3a782d50f360aa41038209051e4542132c78d07f611341328426835f3fb4a65878c81430ee41da80a10bc606bc1ab86e70dc20ce419d8a62835f02842f1804100c60ee41da81af1ea250241fc8a4905e247fc2648429051106be02d83530142010403183b9076a0ff4213849d035e10a60b68246835f178c0d782430cee07b415182892432173a121c5c1000a090c0fb41af8bc6199453089e081430104328406994960f1a02fc041076a0f6402f806d0d6a12547f1919b0ca2181c37285e506ae01a48d295ab0e7501a622c84571d5e05c48db405f8082293c32840418c8e1e8c020806d0c8e017c10e821b049601a4214842a80d30ee4323804100be092c10d803d00be018c32383b5008201b47f183d908921ed402f820d076a0ee4031864700820d1410d821d0a121d041ec806d1fc61124262957f06a20d5428680a10c1e13ac23b81af0506186c17f806909c114363878cf1146514260368618889328fca5f84ad2582173a1a2c06d01a6035435d405f80c6191c1da804100da3f8c1ec864100be0d142248425078e10a63078618868b1094a6583fd08520f1c21583570036014437386e10b9e08a41a291e9125216144ca898911e6585c52f43458ae218d42a2405f8c8e0104036805f068a11261ab86e70833160c30c434580be0104036864707720d1409f801109561cea1a2c4a50e75017e323804100da0ee4049805f25ca10641ab8449098a041c27a807f068a1472224c06d095a1cea20cc05f00c60ad60b681710b99091e0b885d280bf024c0318647076a01040368fe307b2091c1ab833b056a582c02f851d04960d162408618856b270491b863523d1091e0498647076a010403683b906a604f409f86c3049618643078033048e07dcac58288849701b439d41af849600240718069829e2072020c3b50c8e19040208351041a400410d8509077201a41aa80a100d21214085c9310c31036e23284571d4902863d1818b23d20f642128a3f2b7a131427a9393020e05d42be815f2b7600bcaeb4041876a018c32387a30bd240041ec83b900820d5c37386e10672044406d833708fe121403f818b0142) (q (ReplayFast.packedGroup 6 0xcd47c180c102b2111c124813d0a1604bc1da949c81771d0420640b386ce03d40c0821b041a02bc1da80b3017609dc05482850cfe1b2c38b82df016215442bb88d924c60ef42e7816906e909de984842d0bda281a05dc279030102ce07a8181043609e405988ff0cee1b741a040b3815e03d40c0821b076a1094054827906ce08340fc8091225e49041ba828502a20bac05d80b30efa29ec13b83c101b502ce21288d90166031406d83e30c6502ee2a888d91ece21cc41686f320ba02ea1dfc33506f64c7c1df444d8d9a19da11ec0b105bd060607a89b7066a0ed41b380af0f6204f4213823d0896060422489d9048a07dc22684e9106d113622692b908561292226c6d31cf206bc256444b805610acad744498302276401944478f620cd47c180c1023609140c08738847b0d9c1da80af01ea0cd44db87b1027a109c22480310be2111c11e8f9c88930ed405780f5136e1ec409e842911fe1b2c223d4d90873214c2e74429a3fe4904ac388eb06e9109e466818105aa1b7c2c18489090e00cc12281f7054610641ba816302aa1b241444419a93a16121bfc03309120c421b3c0af01ea1c342e24303936e1c340a68f090d360ed419a87b1027a23fc11c91ff2b8200c492d849b0a2103d607a80af007e189c03640f581ea02bc03683b502ff00fc10681738d36171436e85a124821cca07ac0af007e01b434d8717076a05cc07a801d005a00c419c85f111fe0d5c33a82a3093605fc0d7883712e621da0bfc48b0e66037c51d40f5876a00fc34d80f506ae04fc09e88ff24824c1a0b9c3b50d3605cc00e802d067223fc1ab91ff02de05c414486d10b9e15da0b9c3b50d3603d41ab813f02e204f447f91ff285a0a9207ac6e10dca0d9a057c0af02e63ebc0bf824d0e2217a42d5833506ee0ef4a7381cf0aa21c5c92d837f02360efc23b809f1ab21df4181863b0dda19fc35487dd01ea0fda1dfc33506ee26dc1da930f04850dfe2f4824d0e221a9ca42809f05ca112a1a2cd8b1e1a4142193c60f0be64cd2181c95f0aae158c6a4400d9406562c987800d03ed0a3e19a813d051e0d5a178c70d07a64bca175c20d0e8236fc23b42d58e8609145be81f6851f05441a0800902f1090e475837a847306040198cf10cea19ec35782a484131c648fe8873105a4174705858f1b9902ee55a858f017502be1da8173066a0a3c0578711049a520ca73817f24b6046caaa81cf0bd21e0c1ee863b01c20c02057c28f041220dc53d80af15a201a41858f67078221e443d87490fbe47b41f584d11d8108261478173041216a438c887310e220b48f98239112e23c41218ddd1b9e33fc1e091530cfe050c50742438b3a2bb44c3841b153108e62d4871910e247cc43c87490472090c2ce8a5729ee2ef2121cae905d629fa11cc5a90e3221c48f988790e9221cc11c859d04860b54a9f83c1048e0b8440042d5905a239c46c8bc5130e091c8f6840f09a248f2121c2431a060ad467e42398b521c6443891f310f21d2443982d504720bae4a1953f0782200457582e180f6498a11cc843105a239c46c8a43130e47b411c840f09a248f457b42d584862a1c54082b58d0a53da155c90311d229e4a9f82a9910a1a4a147c173066a1c347d7824d02fe1a9c92d82658bd24c4a0c4c18903c101a6484859d00d1091e50794f717422efca9f8bc4848728bc2ce8ba084133e0c0608249293a40ca0f8c4d105c502be057859d0b262ee20f0d4c1100602ac1e98e630885074e10687b1037b1d047a341898e1a0cd440180ab1ef606fc22187430f160834acd4173926200fc0368ea711dd054e1d785cd037a0d5c36f82990b09053e8ff95f8828b47a418140af946a163c51b40ad98c20efa050d4eb0ec901be73489eb08c601ba03dc67f028501a62c78ad48083038412e403f8082192c02080a1077201a4972807f010200fc03ac4e9095a3ddc305403f80d20a1c13f828507724b941da80410142193c0c587a30d820f6412f8425007e01b441882b51e9e437488891651f5a078c16c82b724ea1ef451e403f884a01a4143828500fe0ee497280410142193c03d83b503161e8c1ec8347015201d436582b506ae1b9419c833b0cee39fc33a82a5006603742448197007e053c3d1407587b229bc0b985ce80d30104050864f00f601a438a83b50772062c3d183d9015e13a40568075028a1b4ca75860b28960ff435f842b05f6086ca16414580820284327807b00d21c541da83d90f46062c0578075028a13a4056806d05060d5c373833b0b9e08a42c28618815b0ee41da80a913820514056821b06a206ba0a2c353057d02be020864f04960ed41ec83b900820284327818b0f4601ec21280690152036c4e085c909ce1b2c36880af06aa086c0ba857d028a56ec2c2814f21260fa48b2414f926220c20a2c0dd029e48e447f40af85121eb433b86790dca17bc0f8809306ae122c09e813f03a501a61da83d90772010405080fb12de193c0c5807b0ae201a497284250f460a1414380af00da23844188f4f21ba459415b80e79482164c5e640af815202bc1ab86e70dc251fa01fcf4f21ba45948308fad056e00fa057c57102c61532034c7a30d82097c212806901b602a425d806d282620c4018802b1e9e3a8c15586c90db2039c8a591650eaa0b5c15992be81430284327804081432a241da83b90082) (ReplayFast.packedGroup 6 0x76409889b70c96083410d81c100ea03dc0d987ff089606220d9c69b1e1213940d941c18986183c2f9844b0e8501d600f89b704360834098864b0e1a0cd40ec817300ea15dc0d481250382284c00894a102ff33c4255407584ee076200fc3a703b204c4274864b003e0ebc2e7843906ae077410d92c100e9007e274843909d205fc19d95e910ee100400f93d10b9d10062488d7901c21a8c149433b8c9613a419d83fd095213dc2e7433b8856132c10d849124e20d5a098c3b90261062639c803308925334200803c826304c43d88189080d0ce60888606826319440ec8069043a04c4203804502a704f409f81531ef605bc2dd85cf0c0e12742c184431d36161a098c1d9043a3e5c45a86e70dc21b9419c833b0842108c5048130880f01a430c43a780d201121b8c5c501890d9e5cc86b8865710dc3ab432782c60dd217fcd2b0b3e2a6a16ac355077d07660ec803f05564a74a6c42ab80d21cea10ac83104290a8e122824913c1097638688030f0a1b2407184ef021d091e2af8e2c817702ec01941d9848e536202fc3b906ae1b84372833903b2081c02f8288848f01a459a873a82ff0ee41b5817f06ad081e065824083b309741d38970830324ac114413180664dac3bd411da95a173a062d20104621cba061ce93033502ce92082f507ae00c43b34069877201a2057c03303b204742a44069815e1904057821d01660cd44db83b503020a8c17f80690c0e56bc37186dd0bca0c7c1df824908320de408e81470b7501a617f80af043a0a8c0c080b3066a0ed44db813d018a192c210805b00d2030c37195ad0b75031609e840d0181030e02d871700d203146ac80c30dbe3dec16a40c58262103c03485a900b61c64439887910e220343a491f30556030c27e86df0a3e0b5412389bc8187016cad685830066081c122800d051101a62d480691a7e030c06240698e3221e4438874923e62b440348a7b048e54fc4a1858f1c150bfe057821d054602cc4db82ff0c0e53c4ad785e50f6204f4019431fa942014c00880a7094a033ca4842ff815e192c057821d016626dc0c082a3076a0cd409e842100b60bfc2ff870d0dd2078428842ff843a26dc09e80c1048a48b448042a3830202bc059821d066a0ed44db82a305fe192c30394f10dc61b742f287b1027a00cc1df8597245a031c08d95ad04fe13d41bc88a502ca02c217fc0af043a02cc4db8335027a016c09c94f30dbe14942c182df95421faa151c181015e087405989b7076a1c34151864b0c0e1dec1ea90230c6e1ec409e899f0b750a8e059870d015e08744db83350c510606057821d016626dc19a83b52c26293c2f1864b00b6060421082090dbe1c3409e8449048a07dc15182df02c605c41ba8f2f0832581441b42df854609143cb82890d7a017c90c810d125a173c41b420980b61ba40908449048a496c12181f70a22017c965810d24a9060610e89b7149e016c1da813d29e610a44c940b380da02cc01f8ea7126102ce1da80b282234dcc89240f58dce1b8408883fd075e122c06f8240816702bc03685e3043a293c01f80b30e1603d402d85e32c2653cc91d81d9141103d638583570dce18b408889e9271102ce057821d00da293c01f94f3247602cc1ab805b1326149415286af1ea102ce03680af043a293ca7986652476192c2f186e70dc2282402d805111be0a240af9589243205d2057c0af0c8a0ed405940b98032112a059c209016603d40608245017206044db813d080d02e607a8335016602e410480c1048a0c9c3d88713015e16bc07b8d150352112c12484e50949082605780b901ea1c5c10485511ab23d740ee87b1014e01d2147c8030a51082605780b9016603d43d8820904ee0a0e07f807501430c7c05040ff814e03fc0504277a53613a4386885f10061e1428c420981ea1ec405c80b3066a02bc10485a90e32274c43987d7106e03a40fc88430bb226dc09e89d7048a0efc36f86dd0b0619a40fb42098e2e15dc3d883350e1a0a3c1048873105a22b43eb883701d23e24307878503f200cc4db824504860dec1bb81cf0d91082638c92590de237ac2ca8da0817303d410480b8830308347c180c102b209240048c4102ea1ffc20340b9817202cc13b957f0436083407a80af04f20a0c142835529b20b7c212833506ce11bc04994cd297e512c3a1832b0aa205f40bc818103ba0dc417f8f6886cf3c3c19a83770236215a05cc0f50172082619a827704f2496a05cc12501ea1c3438b80b912ba356205cc0f5016609dc44d81f929b2082437886ef0172163c6d0420984121bca13bc27701ea26dc05983670e261ffc1df840d848a101e38983350f623e0c0ac811b0e72076401984070a9d0d9e059827729b20d9c16fc40d1a7e0b7c061c5630b26030a206c5a911f2208429a871886cf0d9c16f85630aba2ac42cf8d7286cf02bc07a87b104ee0cd4059832b08de160c36f86e3115a0b52195c8f910021f6c46c427781ea02bc13b85af29b20bae2b8954884ef02bc07a8335136e1c5c38681c1024a109413b837b048605940b186d1016109de38681c1024a109413f82770e1a52b421c42778aee02c4365880b27060db40bd423daaaa029a0c0c6cb047902ce059836701ea060405783b50436083413c8355089611240a883412b420dd436e89a7039a0cac097c1490ced02ce07a83670166))))) (q (q (q (ReplayFast.packedGroup 6 0x55479741538726054c09c89b7000e2094448817f89d210e20a9c0070e2e19620a7c6cb240e3d4209cc717013d0476ac386ce813f001c39a859d00f30e4ca8f400d876a027c99d8007001a01e43c8833502b21c3410440bd84e60fa47334079813e4cec1dc8189001a027c42f870d000e02f4435834100f2003419a870d044a084c0ec80930382110a03cc079001a0cd404f80bd04260894386800710be21ac1a0817f0e5a54342bb81b306aa04e4972811c827305f4960811d89560b7a03cc00d066a027c05e870d10be070408e8079097e009c9fa411d801a001c04f885f017a21ac38683350fe6047205ec0bd000e053a05ec00d136e027c42f8007017a095c0fb81532ae102f60068335136e1c341bd816502c2173204fc0ed001a0cd4034809f0182056405e90ad0a0e20da05ed3450ae202f204fc0070cb600340348139013e00fc19a90ad034a4aaca6c420d82620e4c3ec409f813e003403486250155027e09c8069001a0cd4003809f0052006401390ad2799027e003865b00d2003419a870d06ee0d0409c83d303820c5c04f948b0d6220dc3ee85cf09c20b7a09cc00d066a01a40a389b7027a0ee4076870d0bc20ce430381ab027200fc34892ab0a6e24fa104c3b10052141c4b68836840f0e4c41241f78e1a001c0fb823f0e5e393c15c925c83ef0cd4003879d07620ae4abb41d98b761d0a0e9c89511ad06ce301811082ff584c11c414f808a0e4c4484027804e00ac2884145ac2601d2085ce7b1d0a098474c400d876a003207acd911c1211c471640c3827a04fc01940b380ea19e204bc38718fd01d635786ad01c5003604b8075001a186204bc00700ea003404b4075877201d204bc1310716254203ac097267601d40598a8880eb001c04b8709028a030c7bd829700ea09a412081cd0b0a161c24e865b018b1b8c0d2860681871c240a280c500da0c8c061810b029e1cd45cd8309070e256c63580f5196d053e5eb8d1f15f238dc709829103060c1c82941458e1217a4353814f0cb625fc31d410b86462c2c5c28b3f144e1dcc5bc80f58522060c82940b3812e1a9c38480b301db001c32d40b3828a3d4204bc3b9012e0ebc28480970166001c1b586528167025c05983510dca1b8430384230842253428e40b381660d4404b40b3812e0ebc00380b300da05fc07640b38dca03d41534097812e011446880978312025c059835502a6042a059c24b0bc601a424d81d30b4202cc98341318f4e164c2ce8b5c812f06241ab809700d204c4544409783120d5c03481f7000e025c7bd81a5093616142c1907d036600bc114819702ea032c9574097812e001c0ec806d02fd025e04b81f789d2173c96086050959025e00394ed03ee3dec0d2849b0b0601b4abf9535012e289a0fbc00703b201b407641d9800e089434d848f086a4c1a0e9c69b26ca19d436e8370836755f42464097970a2c2c59f8b59169e265c14880971e7106be06e82a48313001c32b417f82fe0e1c2c78cb682ff326c0b9c38716d104de2428ff48263084c0b940698cb2001e1da8006801b0e7481981cd2795001e006864700d201140068007066a1c441268377080e1ec41a0803f077e046c106874104dd00fe7bd80ab0dae1a9c44d40078556003401f83b900d21c2430c890f075e0a5c7bd872d0c1e001c1348241039a1614287847706ae05c44d0407585ca1c24220866f04d1017e03a83e900dd00361da800c806b23a434087d6801b017c09b81af006a05fc09e800d0e0e1ec41dc83350d22193c32681d90262003438382d482ff00d40d7800d026e1c1c19a83b90c9a07644db821b04f20ddcaaa81a90366029c0bf4035835e017c006813707721c1c19a86910c9e19340ec9223006a1ec409e816506f604c61228279255606243078032806b0034383864f066a0ee432681d9136e086c95581a9006a04c20d7c00d253a04de02f800d007e193c3a2405f835e04dc0ec805f0772292c00687070c9e06cc3d8813d06aa266415183be83670034383864f03b226dc9558130835f017c94e800c826f076402f83b91496003438383350c9a488c3d881af2b5e04c44db813d02ca14b4224413184f20d0423b40759b66272c4cd405f8772003401f864f03b22cd4955807506a60d4419b807f00bd01d601f800d166a1c04327864d03b201d410d813680eb06bc10380a720cd00361da800c803f1384254400d826201d4006801f00d206cc02283b903b204fc14141b38c960032098c07503b2003400f803f077201a44db864b04360a0c022407580ea0d5403a800d003e00fc19a8069027a04fc213861881ef51846b8400d82620d54328801f007e04c403480f707720cd40ec84070c1e04f409f800d00660536464859d1389003612285e7001a07dc1448231064d04c600f803f136e087432840f78ca2007c03a81d9007e0cd41dc8069043a293c2f196130842082436f8f470c3101d600f803f077207644db820d080e121450b86e32b5a074a00fc3b900ea007c19a870d03b204c407b860f0f0a0d540a6813d027e070422586c90066091412140f78262007c386807503b203dc19a8691029a04f409f835503650706386886883671c3419a844b031306a40c48033006b33c401a82ac831300c4122831f03ed0536325813081ef0cd4178870d029a0f540d9830280eb007c19a82f10e1a) (q (ReplayFast.packedGroup 6 0x47cc44281f711d1082e4c385fd126e08045e741b9800e16545e88ded1c3630fc6ab84ff0df6261c100904910660d2c407851e814b0cfc38394d90926097c1ac83bf05060abc48184871a6236e42eb8987105620cc41691f3104e1fe442c853d03ee370491185510ae636744c786fb086e479406b861108d6185426d8dbb0cfe090c119843b03fe06e41a0820b006602947964487850617d42cc8487244604942a8857309b223a443f8613130d121e00a85f5090e25246968d3529fa4b4c4c3448789b2121c1fa88e8890f13646e98da9130e1564a8b91e48507001c4828283182636e45dd820106164f64200c67f0d0a35dc6e04283a5320a0c2988c17181e2fe44c3843709b2184a141c5f5050620b442c8401024a136436284478cfe35da200c283105647cc200844709b216fca398d34888f0fd4a1d8bbe880334f4a268bc48507261c14143bf8c8e0cfe0508044858f53d406b429789b2169c27d4283845a2efa137d29d0945098626c92a681ef03dc71a40b99a1a30dc6f38e0d0662080422240a1814217d405c83d283f307e42ca892083f30e3c4974011890a48f49918a17003a004207dc595072d0286050871703f200347c180c105f20ed41ee80fb03f20e4c003889083f30284213873f0851075619f84008143075400380a1072609842ab96008143075400383930262111c38c8873105a0f4c05085f504de07e4115945923fa17ec2ea8283052e16745114283a6460b1c032426f800e04c419a8717001a17d41da89b7028e183c09e80c30cae07ee13786c3031107560ea8b8905060284378871910e620b4a4d85f52aca106c2ce81fb0bf90ad61c782f12a3a2e3415a953283ab0f4c05085f5047e109c24382a30e3221cc416838f077e0494244870d05e2303c2eb81d50cfe1cb21dfc23f071e0efc2488bf8894717d432843bf871e0a8c38c8871102221e43a4883d10e620b42fa83bf0913106c2ce85fd130e1d1a1dfc2a305e2303ca8e8503130e4174a598c11081e0efc3d784de890f109c1e986d7014208fc13c88790e920934388838f0c8a121c24484918b3a291a244c0a10e2208fc13c88790e92121c1c78873105a4cc42ce84df04ca19fc0c594f71455121e1c795332a3a2e34a7b84838cfe1a0c13284de888f1c5c0068007088d11f6138824288ef1c4426e837706f209443d94435a74e503c08384ac8437086c0bc4431871e0e4c58e43bf8bee106ca8e82f1077e54ca1cfc2d10959043e27580a30632043a050c01507720282188c4972bcd0a5e1c98b6481430a5c050871717121bc4a4d8435086255941cf84b10622112e2cd8326889321741bd429787720a5a223c6ed0de20e4c5b9429781420a5a21ac5f50e2e028432b443181421c5c216c5f50cb50f2e38894e706ee18ec0aa84c68143005405042ad8e2615c40ac91fb0a910a7e26985d28143001c2fa80a10e220934224829f0172092421482ad0c1e0c4c12687110682082c144807f0d86104421c949e855b001c21483cb0bea02e412284e1019e10b419e847d055910b61ee930b08590ffe13286ab0d5209121e5c0dd079605541ba8567083210a213cc38f1acd0926126843505ca1d64122c4e101c61da4051810e8143001c38b85f50ca20a7c05c84470892103423182790492091422585f50e2e103418d8007014211c421880b7014a57a421583ff085b10b4214446389d20c6c2258471076e133c1ba815108c60a240b581671eb911c606e80df0d7d118e10582d10f5212a2225c2311af111260038426888f1c342e2837d084d10e607082fd287d10d61ea87f0816b0f7405a442dab5a58540714429871e1f52213c38f10cd0a7e003829e8723024428241f18d0640344c881f1110d027e1c48717013e100c00688ef00da3a9c1c844038e2e2cec0038498813f027c4984391871e100a1b2c7d5072204c204fc09f06ca0ed45864365800e1c5ca5c806d013e23bc7db83cd076e155c7b3887307120d9446242e184ce41420c5ca590b3a306a04fc717013e01b438f88ef0e2e52e47db83cd0aae062c1704365905a16745228365045901ee03d9496881b13a4a51431189d21a64a2191c883234a6c2748485247a12a402b80a3059e0b243698333062206440a44199890a0662203d58d1e6d1006122925a87a70f4c14f43f990061c3403a872c87a7001c103428b851655121e6c38f07122f8a1dfd45d08aa39821d5c5d7105e20eca44905c874f19fc132439d8bae50e21c5c59f17bd0dc6003879086d7001c9b8429d853a00321a9cb350019045e37381168677023c3f743398bc616e219bc0e10ed90c9e33894c883ab1bc40ea431f91065312181c59b29350bc61c78c1685bf149442b42d58726233a155c3cd10c50a9609c829e85471bc437787fc853f0e3c1d542978e2e2c62148c1590ae205e2141d49b0aae2e22085ce7b021639da13bc1590ae2489a130cb450aba2d6a12bd43d28f22baa039c48500e60fe406f8442837b019414f81bc8487214436c423f871e258a11cc9db0b6a10dc47b423183b607740a4421d82fa05e40e3815e84373e1408181768413121449683f91492132430541f78d0a21d48a941b383c61d720a9ca310b6904e638b800d02720cd40a987110bc226dc0a3813d076a181c85693730312030c08b852502363e0c2c383388313094429b94e72616) (ReplayFast.packedGroup 6 0x399c139907a8147294c23c409b88221d0a032c0cf08fe138c305404390b2221c0fb402b8056010c050929d029900ae02180c701aa019432784f90126023401580190bea10ac253856080cb010c05092f480870194a618042810320ac41691f310b207da021c065076e0204032833d00864a7400380a10136028c0ac85711eb225dc1e484e70b95028e051859d0e76296c05c89af14822bf454d8ac915de1a3410085b7065502e627485f50c32290457e8a9b15922bbc0cc82010b6e10dc0ff867f0ead028e2fa8ddf1ba234ec60e8bc31b4e16dc10084370eae19fc52e873b09d207fc0cc86188137020402180a10506028494e809b0b3a2bbc57c8afd1536082c564409b9bbe37446ed8d3b0416369a040c065076e1914050800700864a7438882ad049a01945f083bd0102028c04d861881474a740038c55171e035c62b409b8e76167452082011592167457e83bd15f21bdcafe8235135d02066ef8ddb183a2f0c6d386f704020294afe80a280cb010c2fa80650136039418d80b90e1a200c092885f0f0a09742e3824505d604041b780810eca109489a805e8173019407280430136028405c929d000e377c6e88c1d1a020f04198929d0bae1bd42fa821524f207c427e85711fc9085620782152bd211bc30c8a6b0322375a0f8c5f924f220ac27e85010f960e820dcc1e10c31039604d826f0085026e322804300ca4a74050809b04921cea05cd29d0165026e050804300ca026c021929d014202ce2ce842e81374a7412682ad0e2217d46ef8ddb1a02557404d8215253a377c1568da70dee5574126871103e2375c1ff80dd02aa47ec1ba84190c31026e6d386f70136375c14d900c8137369c37b8007183a0cc469d89bf055e1974132867f07ee1c9c26b84db09aa221c4458d81105a1f343a483ff0bf2551436381ad0bb60c141f040658086026c032870d1006217c3c2825d01c604041b785ce80cb010c94e8007014204d4050804301361914059929d05061b040328ced1ae2352c6b18baf13620cc427f820120910196003825f00ca341c6ff83691be60cc42db82010bae412428a84b480cb106c27f934d0aaa166c0328bd5174e175c198927880cb163c100822d017220ac41987cb101e147c1a5895924f2412471885d51c6a345c6ca828b00c902ce94e8ddf1ba22f0c68086f504020cc482e9049105613f414187cb0a0253a4310409b80864a7400380a10bea02cc092809b01ca04d660e859d14b50396021896d0142039420d929d014216740dc822d106a1f1454282010b3a4a74198834f0a2a04d456441b9a53a290209ad29d0402111457740e5a53a37446ed8bc30bae08042fd882d10b253dc33f80aa813702cc021929d0142001c04d8c1d0b361b5c606409b80860ab42fa80b3024a4a7405081b90486200c3ac82e501c6077494e80a10136106c5d3943b09a2173a04dc41b10061d6417280e301ca182438f929d0142166c2ce809b0dae2ed204dc201045a026c41a81350cc1026e116882d10b220d43dc8201061650eca6991e729ee0af425b828d01361a5c411875e84874a742cd86d71b2d06e66ed8bc31a020804a6982e91bad02ce021929d000e02840598c55171e315c5fb83c101ae313434286f50149035e003929d0e220ab41268c290dee120c05240b38142010c94e80070166035c0dc824305071cfc94e8618848716f412182831a2e33b41058d06850716dc14b828317920a546f942979ac62ebc14ac3c10d0a0292141c4ff0662106c2aa92790b36175c1418bd4837306e471e8e332a5a347c2eb86f5066212d428a927881af377c6e88ddb178634041e0873c81670284021929d0e220ab412680b301ae0a546a58d0717920c2c10094d321da0e9c6fb42958142010c15680d7253a1c4412680b30b7a090c14a841d083615542cd859d0506290214acced174e106c185820127b2166c2c7867f0d0633cc68686b71a390a0e37b84ff040208b44158833106a47cc40787df0f72147c1e0830b0e520fac15e85b31cd5090e2fa8d7117b2348c20d859b0402534ca1d8a5f1b3238ec2688a4b0331035e94e8711049a2774059cddf1bb6369c5e18d012aba1bdc10094d31bae0e9c052d2e129ed028e1d38dd68087010c327833e8087090c94c83bf014a536402189030146106c14a40a3881e02cc6988db91b3a082c6e08db91a6220dc0518dbb006a035c41c883b05c6216c268807684170e74064c83d1076222c42d81f68167103c16e88e90b322ac414b83b70fae20dc242923d21de110a051d323090a48f405182c921de02ca021c0a5077e090c4818707000e17d4021841b024a16546aa8d4117fa2eb46ad84ff0df608041a2832d2091010ea6c83bf0486240c00380431a62304c6dc8bbb1b3a10dc10086fb08021d5a021c903000e010c0648d2d181e082c5db40c990ce17d4141812509b203241cb4297858e2552141c28304024174415882d23e62164a7e91ed09b234f2141cbab052e2f12021cbbf1a6a305c021820109b247b442c882d0f6e17ec7c491e70baa1e046e64243877e128a105c4d90193080406491ec837354246ed40a5867e4a6419f80a50c8e06e4003859511d2175c2ce83b70d1e29e4562833109fe1bec93c41b9a532001c0dc8595041620ac416885904860a0c2ca83418b3a28e2011c34d00450a0e22394f68487))) (q (ReplayFast.packedGroup 6 0x294400781ff03c215543888609025e06e43b5822902f2048405a89cd00660b4407b82c507da11ec20481d5274216b402341218bc21c4430280a103f60482097c1db253a05a42e480b3215a02841cf89cc825300440fb929d00e608d4097857102b209dc409876b043604a2097c19900e607dc94e81e1025e1c34401878510be038c0ee818a825f06640fb929d00e6003c0ff81e100160edc097818b9af2112a097c1f7253a01cc22581f70aaa2ec40fb81db00164a7403984e9099e0774528818b0df605a4ace8375252e04bc25894b3107e206428181d508860f9c0f4831c833301cc0cc81f6846b091433941ff9712558a0fbc07303fd079e1b38d76817b09b405e41e1a936550a0eac28d15450486210803302a2048410d41b982a2205a0c5c4312af50576abb8e4f249104a6403860681ef0b4425540b78dc6179405b40479f9241e476691c722c244ec023811504d6079a05bc71309ba057401940b58bce084430340738016005403940b3842e02d2039c0730c9601cc059864f002202dc343859b04c902de059801100e6193c094800b016e18bc2ae86f10c8a043c206824d0cfe0a3c21b8e2f1ece21e441e86170466118a05bc0730c9602cc039864f002208d405b40b380e6192c039864f04ad01ce12e8641016601cc0ea81b901ee062c05941d58556078421441b984f202ca07bc25d0c8202cc151823f0e3221c48f988790e9201cc0fb82f10b3a0752039c00b04ba086405982a50522043c32085e307f201cc21440b385224a744ef800b05224a7412e864104320a5414181b9253a02cc07b8e3483734a7415581b881ef1bec6ef84950d6a315c07b8e3b14be13fc2ee826f052e2132059d29d0e3e127c35a929d01660a2c011c5b7086e0a6c3039539004643d44d185550bba082c60e85230692213214dc5b70baa032430840238b6e103ca9c8022816702cc69d4023886e43d4021880d00460324a59402389be008c6eb4297869243d214ac291253a002c12e8641052a0fe4087873a852b1cec2f180730c310a462138291008906f62f1822303790a46326825c850b1bd41e24265aa26372212ec029253a004413282578022260a126c7771c5504a63e18df0816f30ec70b407f82521ba2005c011028e01fc005857102b20934122837304ee204c05b8606849b09341e9807e849b051c005873f0ae2004440986f304ee0a52005c28500fe002c181867080170a14126814709d2002c6bc424d80fe0a14126825d17121bc438b800f0aba1c6443c874904ae1e1c338428d871e295212bc285028e095c36b819884af01fc142825d17121bc438b800f0aba1c641268011048a2944a4d836504ae1784146867f0d0624b4258428d90f21d24a7b4285851a192c142428d80fe0f4c142807f0c820a34148825704f30e3c3d54257847e09e443c87490b3a10a410481d503170e3c0c541d584ae0f8c0ea4291847e09e443c874905690a16008807f04cb1f042ce951283ab1b1c88a868515d5066694e8658830f18f40ac89cd0846028492d82510c56152a05bd03d043501fe03f8147253a0664a67400b83ba076c00595812b064d5c0c3400b83ba182c0ed86d32896002c05b818786ea05a42e5407f828e09940c381d50ae209dc40981590ae21dac148807f0066152c1fd8284852b07542b882950ed657ba14ac07f00661084142c2850c0d061e132864b04ca19040c3828da9860eea0c3c2650c9a277c3268187051737442ce8aee830f19340c382839b4e167456441878c9a061c39d426faa6a113c2028582830f061c326841f0c32082424a94f7058e26ba0c3c64d030d09960088983253a051a104c5e30411098624a8c571bfe38d46ef8d231c7603dc9a684ff06621774426425d871e2c82126c3932aa109262f18984848b0e4c86a42358b2a544a105c6f70e4a37d4a59420180aa4f420f4c471016d061e5e1859d1481051e2138045028e07fa072c0e5030e22420a3c64d005104d60f4881a80032d2c0008a2080572ba40158c468143108421184dc805704cc6e5402981d200462fa80a10056004409a8147005200649e483b512f20034505811b07720f042038906828f04d41dc820b040204d4008802b014208d40a342438e2210e211ac42d0bea003439d8355076a08b6274822b28b212b421a8055103e133c23b4147802204d4050820b066a00341da89b7028e04f40fd87bf0c3108566bc848a8417004401585f50cad0806008833e83fb094c1b68e28826b02840088135014200ac00894b103331674aa14011a53a00441dc8200830f0e343474143866a11243ce40e596be0e3460940678dea1a141d5885b0d8e09b41704011805617d41008011076a20dc44894d9033229e407287d700ce03ee07d820a81cb061c242843f0ca90046100833500560aa40cc80e50286082c1da8643120620dca6c87070bea29e430794d30fae17a400884850dd251640c48a16828720dca6c88e920ba0ed4415868b23e6454c33f868d02861f5a072c19911220aa494c85990b2a03ec55886f70b4e07f432183b501c907f644888e928160ed4415868b0e950666448819903fa082e1a08bba840300ac0ffc891071a219a0f8c08120b9066644881fd01f5053633f86b681cb0aa416e8837120653642cc80fb0b2a098426c8abb061217a4008840f2a21035e2c288368173) (q (ReplayFast.packedGroup 6 0x1934323812518ee31e464086f50bae07c40408043130e0d24432851318dd01260008913122a2f741c38389161e301404d83c30df2028c5ff864718021a1472885d71b1614ec0408987014a2224445888f050a012441d874906b60d840f182370406398436388470f320fbc25983e9061e1fa44148737087a16cc08c81c2814700045ee8389180a0e1c3268b0e813719340c74095800202543ba8001012a0fcc00386a118fe2cd48f88c810dd61c0c63c83b90d0a2e4c05283b51a89025600080070d420fcc1c38b4f012a2d2459a91f116a21bac38183c3169a0ee434280a5160502561c38007101102463818654811f02440478bfa812300041c08c70811f00040038b47070e31c2046c001161901fe0008b2280e7069434a406f962a0e04596406b9d7a149c72c4069800201960068b2280bf183426093b4808f000438a4045800201b201fc1eb045e001c9e9403d911e0c9201ac6c507b6198a019c623226900a66c983c3190d009e0e4942480431bfc0104013964e2d02007c00f160e0c2c5b7401181c24d2a007c30d12ad002e26486bc80030004005800f25323e0c006811a801f0004005800700264a74008800f066a024c0478029215a161c01340298016001c00080c700264a741a9811b01aa034c0688093011e4cf4985858900d24a6c45440198126024447a865f1401004e0058001076a0cd400380d501a603440638093011a0064048808f002208ec009800d0e1a488c04183010052584c32483b90c7e0ca435c933d06f605940e981a30cbe230a014c23b01aa031c00c89e7035222f44c681d700de4b3c279401380160004003801300521c44000800b04760cd400380d501a6031c00c80110c860ca427c8083060218fc00c81a900be2632014c00101aa0344005811b066a001c06980c7267a0ddc383800700270ee4ac6811b0476154c2bb9546801f23941c989f68017002c00980012532003c15680d505d5004e000929903f24bd2005c001028e4a740078011001619040008147253a3dec00989c50b1e278a009c093011a08fc1518917124e248438c88790fee166c48e8f7d0956134420791e5071e24e2007c2d51281002e49a838f13ed0006000800b066a004ca8c8f830182094494c80c3076a0034007835680270004389852100160cd4003834706b2004c1dc802906e20dac7c180c102b204f42f381ed049e0ed409c9335033a181c94c925d001a039c05980f32b0a31040d692691f0a29f404a814b29e61de43bf84930eb61f241ca80bd04e202e4794904d01de0612014c335000e0d5c1098225016e1ce2009c0010016001c94c8656800300d4000863d0065003e00481fc800300cc01a800b0e220cd4000813f027a00a436182bf001e00c412894e706ee05940b08243053d003e00580350066190c09e813f03a21b0c0148711066a030c3a181170622125caf4833500220ed41e983b90d22003a000c033006a002c00880070c8600343888335076a0d5c1dc81570456004ca73837702aa15f426783dd240a1b2c3da8243149a1b0c30f805500021d84116856e8003000402381a315cd004e008800b000e00d4019864307720cd41ab81570e220ed400682532c820024009805503fa1e7c0aa84ed0add00ce01a800b006600f431f800c807b00d40058335006642b401e85e1066a084c1da8188807b002c01a8711006600f419a863f01864dcc1aa8007139900f60198035001618fc006800b066a00cc1ab822504260ed401a85e10e2200f42d589a5079500f601a87110066002c19a863f06ae178437481a5000e083419a8357044a0ed42f083b90e22181413d803f092e00f201fc33506ae1ba40d28225076a0ee418b94a1047a01fa019c03301da002a01ac06500160d54005803f008a00d409c873a808b002c01f813900ca00d4003865902fe0112032c00b007e00d4006806b00e6019400382070e75019619a8357044a0ed41dc86052bd221dc07f8201026e0194525821480e7002c01a806880d701ac005803f066a0d5c1da8007100e15f403986df01ad01ce005833506ae001c4038151044a084c0ec883680d715dc01ac00b007e0ee419a80070e0e192403992230646026c0b8816502de4a7409e81c1053a050c1bd83b1042e065c94b815d05720314314815b2a1e1ae4448890314f203ec3eb803500d5026e383833506ae084c11286010e864a7441b4073807e002c039813f027a16ec1aa8707066a192494e813d0c0e1c74314811102ca08241bc837b077a08cc04d82a880d702f4035409b920623a405187d680e74a74383800b066a00fc1ab8601042608943a18836807f00440058007006600fc1c98982808f0e4c000403f944216745b0403380224a74074400f95ce344470480f5048e060c82b400b80e607dc007800b00224a7411a8129007e0c9c0fb929d00e61cfc019403f82b215c42f08711253a088c0c38211100e0c54057400f802207dc94e8073046a04a431e800e806716440ea400f80e607dc94e812903c2003c01f858f03a9003e00583b700e607dc94e812903c2166c193800f002208d42f0800b044600cc00881f7253a01cc11a81290bc2002c0f0859b064e088c38880b50b1e026c0ea40338bc2181421080a108ee170caaa81890e8248a404185410065003e03981f703ba004494e82350252178400582230106) (ReplayFast.packedGroup 6 0xed40308013222e00dc8b580992a8d00de030804b007600dc0b0835d14221674595403780e2012c01d8065076a01840099117068e426c04f80370e2e1cd40bd857d254900de0308065076a004c02583470076445c84d809f1ea61b643a987c7006e0d741ca403780ca004c0258f530afa4a9402a80371f760abc98b8720813f4bec73c90e3055e13c43b7409981e20b640b0829920224e3483240938096030a031d11704ce45aa030c04b0076018406189b480c34c1401d80611d1609c41aa90cc80c3098c13583551cf9016688b826b1d55015602580650e6a3f8c9524053870e3372025c06507b20ed4032944f00fe014c0258fbb0106006c02696bf02ed013e58e83811665012e0298065289e36ac14081c907be0bbc041804b009e0b4c79880b9071a0282029c07f00ca0f6401d805505ea0bbc4da806300b2014c030801b1f760872030c06507b20edc02a82f505de00ec4da806300b2089c05c93d11e61014e02983b7044e26a405c405980aa0374030807e80a7016402982d30179018e016801d00fe3eec0a0821c80c33eec9f5405580ca0f7c9bd95568077019401d944f0a86578417c83df0c56007446d8083016d00ee02a80c101325664032809300760d1c1da801321c6557c1dc954700c63aac50680c525ca05b412a83571e320374219403b8126015406080992b32027c8a7916b21c6557c04482d701720b4c1db871d1f761c0c173825904b646dc016803101ba03840af8453234213049d381971d56419401d80f10f42018204fc09900ca004c053809e817b3cc405c40a78126015406080992b320edc05c801d1e62029c38e80cd0e06096a05ccaff07022c0204fc055243e0962049c0b900ab2c8c1dc806501325664591886d076a004c049926522d62604066914f018e0acc7a98055014d024e03280992b322c8c43683b50026508c04f8735017a3aac031926d05da00b41dc9029262e491c04992a480c700ec8a781e522d6557c0319084817b2c8c03280992b3221b41da8013017a557c1dc80c78f762c2a062c1ef06ae030e0b69546817b0bb40828f108133566403280bd164621b41da80c324ca49b4176809f005a09c41dc9029262e0c84a7092470126041404c40c380ca02f4591886d076a030ca00809f04e209b406340c380ca02f4591886d076a0314063826d0186027e591806521c6027c7f181390f11030eacc8065017a2c8c43683b51302002417d80c31d55027e871809f1fc5031e0328b2310da0ed474f916b00123f8c09c809f0f110316acc8065017a2c8c43683b504e645ac17380c39fc657ec03640bd818202f413982710172436a060d21f280d02f605e921f04b2096c00e80cd010502f674f826d1cfa02e690f940080cb488c03240b78002247a050c001070e2e2a04ac72d05fa1cc2049c3b5032d01e600094b9000e01e203ac381162500d60008815006a0e0443340358002205400383871121008e00285e3004617fc2ea864d0c96190400380930cfe10bc0218015051601d404a86fb006a1842049c0050dba1cb40494035907220ec421885b0b3a26bc01a8dda80eb01d41454093876e008c32680070c820a2c00285e30baa192c24a8015008609842db80930e4e222441d80750c21024e0008fe2804700142f18044800b001419c80450c9a001c00fc42f00021674a5c40058c82086400282d30002007c1db83910c9a192c003825f092617d40118093037a1b6a049c7ad01260bd401283d8812701b439886b51fc61254873916f1eaa06cc88d40238046043c3208219000a0b4c00087ad0512007c30380150722193432580070dbe1c5404980a103b6038c17b87328143173c24e85830db5024e00a953907ca0a042b488b92c0a173c0b8849d1ea201b4145842f1276010c03ac4370129008e000864d0432181c00280150aee3564169801f0c8254e432587ad0512008c08384f88047001c2578795008602540cf843709b2473200fc0df076e193400383e700021b6a002c015003e01d40028f51043219343258641000e1ccc00084af0f2a010c24c8385012a01b4011401f80ea00147a8864d003e0734000806d0b0e186200fc3b700024382002c0010626192c320801f0582001200fc2190c0e108403a8319082a0c4c111864d000e028439580b70126035406f8343003e1ba40ef85770a1614fc3b58174812701d4189864b0c82024a05bc3190626192c32080b70d720edcb0990fb0fcd02de18980df2061028610c860700ea0c6420a83130c9a192c32080a1028a25ecaef80d50e1606dc00fc2cf003d028603a83130c96190406f80938d720b04a044075863209f410c8607082a0c4c21082230c9a192c320800701260b0405081bd130a19dc03a86db07aa1374a4340a18c96190405084cd12f5028610c8607002a0edc32084210142011c18987330dbe28ec06f81cd0c71028610c82c1076e192c320872d0c0e128404984210446028423983d9039e1d42050c6070942024c1118493055e02dc050806d092a3f8c8738f5508fa3aba05bc0150126181c37494d506ee1d042c0806d0fc212547f1842f1f6641a40d38f54816b0a8412440b3832a0dfa057c49d0849028e31282fb10d5026e00086a080430084089409580020f34a298c28809326ec4d9404387e60254024804300020e3cb074043809200041c0838d1652)))) (q (q (ReplayFast.packedGroup 6 0x15ea021c05d111900ce4278a24804f000459b4025942a16745a2401f8c9e010a00bc5d70d0a221c444888b105a20ec3a489871cc21154362400d8dfa1a141e180a4800b00140d580450342003400f8017000a4cdc359826905ca3dec01383d109c20092013c1a1001a0eea00bc00505ca06ac22082690e12226c00b40258fba173a00bc1cd00a100160028017004715d42e64005800a005c2e7802700460374012804b2b79009601183d1002e173c24d8d790065008e00280170b9e3dec0238f7b002e173c4b68023004a015c36f870d0b06161483e865102ea1ed408382050c0d015e7bd80170b9e25b401180270e620254071810700020f5ca638a64804b005c2e780270dba06fc0124005802e1ccc055872d0dbe161483981cd0b061b746bb85cf00ae065c01780050cee53146bc8650800b015c3b180170e5a1b746bb800d0b9e009c00c90630776001432c40578046005c39980ab0e5a1b7c2c281cd268a41f42c185cf079e1a240838174804f131426484bc8047005c2e780570992005c2e68575001a016c02b80170b9e009c75381cb093657ac831814127ba56f4086801d08860e6c011405b804e005c753849b075e173402d86df0c520d4c2ba8123054e194202dc027037e0ebc02d87010dd1016e01383b5093606fcaf5876b0ca1015e01381bf01561cb439986df0b0a41cc33b4027802e173c0138d7909c6009436f858500ae1ccc0e683a92045015e00b85cf004e35e427181e7001a17340b895eb0b4a012c17d93dd051201fa012c0950049009e00b85cf00ae1cb426480270881015e2e786df0e02160c00683152989009e00b8731012a1cb40e6833b0d71008e16983ba802f0004011849b002e1c04a2f9425004e090403183a90881005e011801700b6005c02b802280b70724006849b0e5a1b7c2c18585065e0f5c070832f06fa060202bcf7b0d461f7200bc0230e621ccc36f86a30d4a16140ee80168047008c02b94250ca1015e0118f7b00ae14ac0da85ca80af008c6bb86508047008c2c38583038a1b7c398805187520902011c0511aee1cb439986df0b0a41cc247802307520a4a011c00d01c20f3c114802f091a008c1dd40518032133402886b903ba076c0a24051899a2e6404a86af001a1b7c2c28051076e08a401780230919014604a8b990d5e01b436e86e105f600643c5873b001a00647bd84810776531c02b80512996181c42a865880af080427b860680a300347bd84ad08460b7ca6a820f00fd012e7538d790d7100ce273844100660734365873280670c7c0c640198066192400c873a808f13bc2944033808e011200ccd790096181400c92c110ed0066325804b07e218f432480470066139c27785c90da21b2c0008b2300ca500403681db04420ed400c957f07b2271a019c64b0c9201a4325864900fe1924028809b0c7a1b4c0238471076a133c325804b01460fc430280331382036400080128067049c01940518c96012c302863d0c92011ca0c82cb0256172c0b483750495012e3248099000e04e4000805900c21cd2011c02300fd011eb09804709d2012c05080510096011c2f184e92b26192c92340518bc60b04226404b9af2011e023804b0c92087c112807e8097027cb09804b0da608c42e7804b808e178c303805700b60144324809f0c7a0a94145801d0c96206c039801b012e1a7422886cb091e02a40258093075a06bc0cb40a98bc6181c0a7804700b619243258073003602cc1149113015102ce1da807e81530d5c1dd4093817e024c49d409b8c96026c17f40a7870e0162039c6490c960ee403f404b944e012c0854047ac26011c36582310b9d011e3258649013e18f404b85e30d3a123c7a886d3014e4c1c039814f0916519430382c524c20d4402386e880e7178c04f869d091e3d4405393070c7a192c94b8649012e1144b098e9d015218140f582c5263602ec3a080730b0a51b438a40a98bc63a74a6d40a7a38a029a050c2310da5027e04f80a1003a0ed41dc811c81430ed4366848f0142178c89780a79fa6181a050c6cd1ea1025e04b809f8c920266325807e812f02640038571012e1ed41f885d2812f189c3248007076a18f404c82210bc6584c1cc80a907b218142b880970026036cab540978c4e192400383b5013208842f19613073218f409a80a90c0a084c08e857107b226d40a980db0136025a04cc5710bc6181c1da85cb0d96053c74e854681270a2c5b88437169d018e031864b00c60ed4324807e80c7018c0498485119a0ccc0ad86790166064c34f814909ca09d2049c093013212a425280571efa10ac9bb803105bd0266274803480c7018c2428093876a0cba031c3ad0b0d01862ce817280b3000453a80010b3a326a02acbe317e616b45f2404b959210dc54d4039809600ec88b803900b2018c131921d21c500e601b804b0072059c01d835d02060ed450893a71e3208a400d8082807300dc0258fb10076445c1da83471d5600e40bc857d20ca021c08a805500c245ac9cd874d0e9e49ec3cd813b07724f44100805721c646640f19405235501861a38055038e04240ef83b906464f4407e801b12de057a02acfb120ca045401c8f531e321dc201bc04b007601941da80610026445c01b8eab02da058c049835d2022284409e8055032e0ee498b4055a0ca4a949d782c3229d00de025803b00ca) (q (ReplayFast.packedGroup 6 0x15e40cd40178b0a005a03bc58b002d019e242801680c3143c00b405185f20f7a01ec3fd007900ee000803a803b000400e80510b3a52da028d4bb003b00c400e800701121674046401d811e1674042401ba4be0004002864301f21b443da920b003a005412c93a70c92006c018801f0d82014421b80610aaa2c1401a84e9056201da030d0f3237a44ac8bf8f61059a0182028cb7f16122d8c20d85551eb5006e00a803509d200c400d8fbb0b362d5200dd29916b500668b490590afe45b2002c6430d961b4490587b501f24e9c00e801b08ea0edc002400d803e276c11c8a2d21ae18c2002c00500020f649d3925f0c9200c4009803509d2008c15880670452059c8cd90dd2222464c7a780eb0f4a078c006400580020064002805101161664043405180ba00141c0805080ef01dc8b84005800a2cd4048405180a2102a048c0510c31023e0288a26811b014460e408b80a232f2044c05114b5021e0288a74810b2da4028c00100a101fe2c1801680f7105c00f40798aaa007a03bd0e9056e3d5a036c0b1003d01a600f81f5016101460dd80070e2e01e42ce8050808b00c4009401780d20114036801f0c9e000403b801717c901de000838112a101b6018800100d22c5c1c08b2e802f30d43268647185e30c403680171ca101a600380310261019e21282b122c9018616c809c80bf118400f405988be007a02ac465003d0126233801e808f0184649404188ba007a01bc41b003d009618a83c6803f00dc018801f004900e6020800700723092020c03116d900e6000838119450036006805e806f00043d14031870e00c400087928063000401a8047006200dc973838d23e215d436f870317d600e45f1871f09be1a344c5820b107a20ec02a888b10b6454c2e58583078213445ed8077065e2fba01cc001071a00c45228067000200c401a8037071a47c436f8a451e8e0e2a01bc03104be01fa018c059006a4b9c023871f04be00048f885750e0601240188ca3192a155401b83b502fa23dc01c4031806a4b9c0008031086e0102029c6d1064500c601a92e7000200c4020cc8d0b3a299a018c25f006a011c38f804923e21c0c2ba92e70002010401d854304b60bb40188555076a0ee45168b95060e459a024d1f10dc2008c1f8816d06ad010601a91f10e0615d497381f5006a15d412f805304e609c41358049220e432402086d10c0a016a029c0350aea011c38f80011d7a15541da83d9145a3a92023c03504be0004034805d008e014c97391f10aea32ac3708703193a1554668803b006e29dc21b8357100e07d483e80231f7e44ac83892c107e209ac0d38e4c80d30004034838d17e501a601a825f011a00041c68b3517e101661c9805880cf164c00083870726029c0348caf00f632b42ba91f100ce31ca03dc5bd006901a61c980a700d21c0c039d1f1006901a6039838700020e345f2805d00d20e4c05383b518be0f043248cb500ba01a437a80010d0a02941dc8b9680cf1c04034870300e6019c0008cb514d2167c642807b176232b203dc00114d21c0c0398705193e10dc38080690b7a156403d81d723a64314402845080f700042d38387193d01ce0008387196101b600c8069800232e4034838716f501a60038c39000253e201ec49d1985009e35a93df05fa02d44be4019966a00d200ac575006900360008015001a0e3c1c9890d000e234a00ac389001b00540068019000223f200cc00d002a006447d8007070e232a00cc015001a00041c088fc801b00d400c8091001a009c042808905761ee4430929d166a191c45f94f70d0a00f2013c381253a193c4b0400d800200640038091121a001c59a86470c9e251445f800d1279006601380190b3a2372013c001003216741c3894e803300640134015802a01a4458858f115501a62c9859d135500f61c0896680330e040344015802a00f400c838100e500f6002803480330ee44a24015802a0062013c899000e224c0008387113900561db80150b32228404b88af0fa600f200cc3b7003222842ce896a8033009c04380891f4a00640368035010e02247d287d3111e54fc45f809100f60e34323889280f7021c0448fa50fa6223c048859d00f600042cf808e80f701ec94e894e80db021c0448fa50fa6223ca9f88bf004e024401a92e70772249444c86f70b3e0e8c0a6891a80331f3c4178019011600d43e7882f01220ee40c880990c862454036891a81170ee449e4019812200644f6929d0702258200cc091011622dc00c81911176190c451806d114d022e2ce838d0122193c46e40278122024c01389ff0772137c1c6864f11d9009e1db80270116021c0448fa507722442045c027076e024c04883a512ea00d4327929d11aa0e0c4a340278126022c04487d1108239b433588bf0772009c04cc93d1266025600c8034804f0244013864313e9009e04886410c86009a049c3b7012a024a04bc08701123e944504095811602243338841111621243e98091010e3e94a7d8035253a251a049c8c10b3a26e2048c8c70b3a270a047c381129501ce000896680db1b5445f406980022272032d1d32bb6477a020c9ad133a119422f911c8063113c22880310081018e57881331ba501865f4813314d901761a9803480b702448f8405793b6036c047405180021cd2025c00113a9000e0808002808f000420140458002) (ReplayFast.packedGroup 5 0x204024405980020184034806b00ee001c2689477272600f404186df010a00e40378075004600dc03e83f500b21a0403f80671bf1021603580690002018403b8007008701e4010c043004101d66508381184501be0378ca6807f0b1401f40598b1e008a024ccab070230aa01fc12d007d00be0398075000e113c01783150439010602c80410092023c75240599d52467c02c91ae80833aac02091a080df0e04613405f80be46848d780912331017e02f919f0116465a02fc05f011e464a00ec06f00b90016002801c810747c400e4077a446007203ad24f003901ce7dd801c80df1c0c00e406b8c9e0072034c64700390186326801c80bb1c7400e405b806200040374015803a00542e58034808b00c4000804480af000466083811885015600a801c8017007431f86491ea20cdc00585ca8097001c025404d80b60072022c0751655010e02183811836305c60a80891ca2175c20940439932325464980890bae0324730403da5ce0072011c01d0002001c9738da28043001c000952e801f4a6400e40098dea1bdc01c4007806a027400e8001001e4b9c02e857523e21c0c1da800907b2001c30281f50037006c0108ea500aa4682010c08b011a3aaa00dd1991d4601648c94007803a4b9c00491f10e0615d4000805d076a0f64018800f000e016c00d83b909d2010c034401b884a0ac48cc8ea300b201248c995db232d0066018806b1cb23a141b08b2c801f00742ba83b925ce47c438181f50dba1b7c1da801b00460a640b0800100ba0f6400480070b96013400b803d00ae192402283230042003c00c4057803a1094274805a809b0f643038057001a008200dc0610039002600e80070012006c083940f010601341ab86e123e215aa004c01d000e0024a078083009a01861ab86e100e5002600e9299020600242e88034801300740818007019603341da871b02e215d403b80a106ae0ee4004809f010a065c03093f502ad027e00e805d0aea05c4000800702d6040c9d383b507b2027a050c01d0aea05c4000800702d64e9c02e83b507b21b9c2199381013f02744a9809f1e2a06c40188a1b1432287c514852f0a65027e00080070062284204ec3b500020174003804480ef007402e8001000e05ac38d810502064e9c06780cb076a0f6417991e905b61144a0186e7086618fc3218077013e02742c680ac813f129c000805d076a0f640038f150b4615fc01880130562418204ec953003228441868a72813700743218fbb08a1026658d83811661025e08f95c2803f11a400f409388da007a048c455003d023e22d801e811b116400f408b88ae007a044c437003d021e2ac801e810b))) (q (ReplayFast.packedGroup 4 0x405c400f801a01dc025400d801a173401a400d8002008c0078061001a109427185ca801b007c003807700d601a4030803d00de010c010800f1b56003401b807b00360a1c13f816706ba011c7d483e31f61006e03b800f1b560184034802f00da006c2718028801b007c003807700d601a4030803d00de010c02e86dd0dc2003c6d580df01c24664012816720fa057c017802d00da003426484c50cea248a012c179050e0f8c8bb401f800e0184012803d02c205b402e86e10dbe01dc0078dab01be01a4017806d00361314006807f012e007a011c805001d007e03b800f1b560384030806900d60ecc1db87ad007e07ca007c00f00b20004030806900d601dc00384510046007c00a947703b6020c36f806f00420224015886f006e46f4057858f00fd00ae813835f06c24684028912a803f00d40348039000e01dc03580610002016401185cb01061b7c003807700d601a403080010042015c01b805909a24e4c01587f5012601c40bc8315078e40748e3852f003d00ae416932b0b3a163c575806700fd008e228816702c2071cadd907d02be4ddc03684d128ee005c0118fb9009246f48e380890b5a018c62740238046008401b802b0112015a015c0651f7e16b4015406f8092008e03a80370045016602c8014809300e40378075130e) (q (ReplayFast.packedGroup 3 0x1dc003801d0062016c00280110016026c044804500f20edc1ec80132341002e003800d003a0044002807300b600c400780770066002c34284510112475432a802723420edc00940118062013a005c00700e6003402d800980f20112002c3b700ee36ac067800700e6003402d8031003a004c0028011012a007c36880092a72011403c8037233100260208f8500bd001600284c90029001600680df00e60024369800509ce20149f5400980ee00c400680131b56001c0078073003a00240198021009a005406f80cf01c2134434489910016515c26f4021800e01cc006805b001e039404385a72369007e01880988037) (ReplayFast.packedGroup 2 0xaa005400e80732bb60004002800f001a001c02d80110112002c04186df00a600c400d805b001200c401d912b22fe0b648e985b10b5a16cc03f8017000641f47b08363056e00643da90f28017016c00880892bb6039404385a723a500160008073001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39113 : (runProg 6 (evenMask 217) (s39113,get4 s39113 0) p39113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h76 h78 h94 h96 h100 h106 h111 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s39113 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,Z7242,(R u1 Z4 1)⟩,⟨Z882,Z4716,Z882,Z882⟩,⟨(R u65 Z1695 65),(R Z5358 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2590 116),Z5819,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u76 Z184 76),Z3875,Z7417,(R u76 Z184 76)⟩,⟨Z1008,(R Z4974 u78 78),Z1008,Z1008⟩,⟨Z1902,(R Z5453 u100 100),Z1902,Z1902⟩,⟨Z2826,Z6809,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z364 71),Z4220,Z7567,(R u71 Z364 71)⟩,⟨Z1182,Z5058,Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z5549 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),Z6916,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z602,(R (R Z4474 u100 100) u106 106),Z7717,Z602⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5181,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2339,(R Z5715 u106 106),Z2339,Z2339⟩,⟨Z3430,Z7061,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3753,Z7271,(R u65 Z25 65)⟩,⟨Z908,(R Z4915 u78 78),Z908,Z908⟩,⟨Z1744,Z5382,Z1744,Z1744⟩,⟨(R u116 Z2644 116),Z5847,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z286,(R Z4067 u78 78),Z7461,Z286⟩,⟨Z1058,(R Z5004 u78 78),Z1058,Z1058⟩,⟨Z1957,Z5475,Z1957,Z1957⟩,⟨Z2856,Z6838,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z421 65),(R Z4276 u106 106),Z7607,(R u65 Z421 65)⟩,⟨(R Z1229 u96 96),Z5085,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,Z5585,Z2189,Z2189⟩,⟨Z3228,Z6941,Z3228,Z3228⟩⟩,⟨⟨Z653,Z4528,Z7778,Z653⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5225 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,(R Z5756 u106 106),Z2402,Z2402⟩,⟨Z3498,Z7120,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,Z7295,(R u1 Z41 1)⟩,⟨Z943,(R Z4935 u78 78),Z943,Z943⟩,⟨Z1789,Z5401,Z1789,Z1789⟩,⟨(R u116 Z2696 116),Z6715,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4107 u78 78),(R Z7480 u111 111),(R u7 Z315 7)⟩,⟨(R u94 Z1104 94),(R (R Z5020 u78 78) u106 106),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1996 7),Z5494,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z6869,Z2878,Z2878⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4308,Z7636,(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1277 121),Z5114,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,(R Z5673 u100 100),Z2230,Z2230⟩,⟨Z3322,Z6983,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z725 7),(R Z4582 u106 106),Z7803,(R u7 Z725 7)⟩,⟨(R u32 Z1557 32),(R Z5274 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2459,(R Z5773 u106 106),Z2459,Z2459⟩,⟨Z3564,Z7157,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,Z7362,(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R (R Z4954 u78 78) u100 100),Z971,Z971⟩,⟨Z1829,Z5424,Z1829,Z1829⟩,⟨Z2738,Z6764,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z332 71),Z4162,Z7533,(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R Z5041 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,(R (R Z5522 u100 100) u106 106),Z2055,Z2055⟩,⟨(R u121 Z2957 121),Z6893,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4359,(R Z7682 u111 111),(R u76 Z573 76)⟩,⟨(R u28 Z1349 28),(R Z5151 u106 106),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2254,(R Z5699 u100 100),Z2254,Z2254⟩,⟨Z3382,Z7018,Z3382,Z3382⟩⟩,⟨⟨Z811,Z4642,(R Z7847 u111 111),Z811⟩,⟨Z1605,(R Z5317 u106 106),Z1605,Z1605⟩,⟨(R u121 Z2535 121),Z5789,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7203,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,Z7257,(R u1 Z12 1)⟩,⟨Z890,Z4730,Z890,Z890⟩,⟨(R u65 Z1703 65),(R Z5363 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z5826,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,Z7436,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1017 u92 92),(R (R Z4991 u78 78) u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1914,Z5460,Z1914,Z1914⟩,⟨Z2832,Z6813,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z368 71),Z4250,Z7582,(R u71 Z368 71)⟩,⟨Z1195,Z5068,Z1195,Z1195⟩,⟨(R u121 Z2123 121),Z5558,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3055 121),Z6923,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z620,(R Z4487 u100 100),Z7722,Z620⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5192,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5729,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3446,Z7070,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R Z7275 u111 111),(R u65 Z29 65)⟩,⟨Z912,(R Z4920 u78 78),Z912,Z912⟩,⟨(R Z1761 u100 100),Z5388,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2648 116),Z5852,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4080 u78 78),(R Z7465 u111 111),(R Z295 u78 78)⟩,⟨Z1073,(R Z5008 u78 78),Z1073,Z1073⟩,⟨(R (R Z1974 u110 110) u118 118),Z5479,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2863,Z6851,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z428 65),Z4282,Z7613,(R u65 Z428 65)⟩,⟨(R Z1233 u96 96),(R Z5090 u100 100),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2198,(R Z5660 u100 100),Z2198,Z2198⟩,⟨(R (R Z3234 u61 61) u64 64),Z6948,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4558 u106 106),Z7783,(R u46 Z661 46)⟩,⟨(R u94 Z1476 94),Z5234,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2408,(R Z5760 u106 106),Z2408,Z2408⟩,⟨Z3505,Z7124,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3809,Z7301,(R u1 Z45 1)⟩,⟨Z948,(R Z4941 u78 78),Z948,Z948⟩,⟨Z1805,Z5408,Z1805,Z1805⟩,⟨(R u116 Z2703 116),Z6720,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4116 u78 78),Z7494,(R u71 Z319 71)⟩,⟨(R u94 Z1110 94),(R Z5027 u78 78),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2013 71),Z5498,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6874,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4322 u100 100),Z7642,(R Z517 u12 12)⟩,⟨(R u28 Z1290 28),(R Z5131 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2238 u111 111),(R Z5677 u100 100),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3335,Z6987,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z739 71),Z4590,Z7814,(R u71 Z739 71)⟩,⟨Z1590,Z5283,Z1590,Z1590⟩,⟨Z2498,(R Z5777 u106 106),Z2498,Z2498⟩,⟨Z3586,(R Z7167 u111 111),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3839,Z7369,(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R Z4958 u78 78),Z976,Z976⟩,⟨(R Z1839 u52 52),Z5428,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6785,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4172,Z7539,(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5046 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2070,(R Z5528 u100 100),Z2070,Z2070⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6897,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4376 u100 100),Z7699,(R u76 Z579 76)⟩,⟨Z1379,(R Z5155 u106 106),Z1379,Z1379⟩,⟨(R Z2266 u12 12),(R Z5703 u100 100),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3388,(R Z7024 u111 111),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),Z4654,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5321,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u121 Z2544 121),Z5795,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,Z7211,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,Z7261,(R u1 Z16 1)⟩,⟨Z897,(R Z4906 u78 78),Z897,Z897⟩,⟨Z1715,(R Z5374 u106 106),Z1715,Z1715⟩,⟨(R Z2634 u52 52),Z5833,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3927 u100 100),Z7443,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R (R Z4995 u78 78) u100 100),Z1032,Z1032⟩,⟨Z1923,(R Z5466 u106 106),Z1923,Z1923⟩,⟨Z2848,Z6818,Z2848,Z2848⟩⟩,⟨⟨Z387,Z4259,Z7597,Z387⟩,⟨Z1205,Z5077,Z1205,Z1205⟩,⟨(R Z2131 u106 106),Z5575,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3059 121),Z6932,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z638,(R Z4498 u100 100),Z7729,Z638⟩,⟨(R u28 Z1409 28),Z5208,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5741,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3469,Z7076,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R Z7280 u111 111),(R u65 Z33 65)⟩,⟨Z916,(R (R Z4925 u78 78) u100 100),Z916,Z916⟩,⟨Z1765,Z5392,Z1765,Z1765⟩,⟨Z2655,Z5864,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z302 7),(R Z4091 u78 78),Z7470,(R u7 Z302 7)⟩,⟨Z1077,(R (R Z5012 u78 78) u106 106),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z5483,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2868,Z6856,Z2868,Z2868⟩⟩,⟨⟨Z440,Z4290,Z7619,Z440⟩,⟨(R u57 Z1242 57),Z5096,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,(R (R Z5665 u100 100) u106 106),Z2210,Z2210⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z6955,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4564 u106 106),(R Z7788 u111 111),(R u7 Z710 7)⟩,⟨Z1487,(R Z5258 u106 106),Z1487,Z1487⟩,⟨Z2418,(R Z5765 u106 106),Z2418,Z2418⟩,⟨Z3521,Z7141,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,Z7326,(R u65 Z65 65)⟩,⟨Z958,(R Z4945 u78 78),Z958,Z958⟩,⟨(R Z1816 u100 100),Z5412,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6733,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4130,Z7506,(R u71 Z324 71)⟩,⟨(R u94 Z1119 94),(R Z5033 u78 78),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2030,Z5502,Z2030,Z2030⟩,⟨(R u116 Z2923 116),Z6884,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u76 Z522 76),Z4334,Z7659,(R u76 Z522 76)⟩,⟨(R u94 Z1319 94),(R Z5137 u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2242,(R Z5683 u100 100),Z2242,Z2242⟩,⟨Z3353,Z7003,Z3353,Z3353⟩⟩,⟨⟨Z758,Z4596,Z7826,Z758⟩,⟨Z1595,Z5295,Z1595,Z1595⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z5781 u106 106),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3594,Z7184,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z7379,Z141⟩,⟨(R u28 Z984 28),(R Z4962 u78 78),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1879,(R Z5445 u100 100),Z1879,Z1879⟩,⟨Z2761,Z6789,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),Z4178,Z7546,(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5050 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u100 100),Z5539,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3021 57),Z6903,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4408,Z7705,(R u76 Z587 76)⟩,⟨Z1386,Z5163,Z1386,Z1386⟩,⟨(R u76 Z2275 76),(R Z5707 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3413,Z7042,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z853 65),Z4674,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),Z5325,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z5805,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3649,(R Z7224 u111 111),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7266,(R u65 Z20 65)⟩,⟨Z903,(R (R Z4911 u78 78) u106 106),Z903,Z903⟩,⟨Z1724,(R Z5378 u106 106),Z1724,Z1724⟩,⟨Z2639,Z5843,Z2639,Z2639⟩⟩,⟨⟨Z268,(R Z4059 u78 78),Z7456,Z268⟩,⟨Z1048,(R (R Z4999 u78 78) u100 100),Z1048,Z1048⟩,⟨Z1931,(R Z5470 u106 106),Z1931,Z1931⟩,⟨Z2852,Z6832,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z405 1),Z4270,(R Z7602 u111 111),(R u1 Z405 1)⟩,⟨Z1220,Z5081,Z1220,Z1220⟩,⟨(R u46 Z2149 46),Z5580,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6937,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4510 u100 100),Z7772,(R Z647 u78 78)⟩,⟨Z1458,Z5218,Z1458,Z1458⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5752,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3488,Z7107,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,(R Z7287 u111 111),(R u1 Z37 1)⟩,⟨Z938,(R Z4930 u78 78),Z938,Z938⟩,⟨Z1777,Z5396,Z1777,Z1777⟩,⟨Z2659,Z5870,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z308 7),(R Z4096 u78 78),Z7475,(R u7 Z308 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5016 u78 78) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5487,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2874,Z6863,Z2874,Z2874⟩⟩,⟨⟨(R Z462 u12 12),Z4296,(R Z7624 u111 111),(R Z462 u12 12)⟩,⟨(R u121 Z1270 121),Z5100,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,(R (R Z5669 u100 100) u106 106),Z2219,Z2219⟩,⟨Z3318,Z6975,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z719 7),(R Z4575 u106 106),(R Z7795 u111 111),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5269 u106 106),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2426,(R Z5769 u106 106),Z2426,Z2426⟩,⟨Z3534,Z7148,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,Z7344,(R u65 Z69 65)⟩,⟨Z967,(R Z4949 u78 78),Z967,Z967⟩,⟨Z1822,(R Z5419 u100 100),Z1822,Z1822⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6757,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4142 u100 100),Z7516,(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5037 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,Z5506,Z2047,Z2047⟩,⟨(R u57 Z2946 57),Z6888,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4350,Z7673,(R u76 Z529 76)⟩,⟨Z1341,Z5146,Z1341,Z1341⟩,⟨Z2247,(R Z5691 u100 100),Z2247,Z2247⟩,⟨Z3372,Z7010,Z3372,Z3372⟩⟩,⟨⟨(R Z780 u12 12),Z4619,Z7836,(R Z780 u12 12)⟩,⟨(R Z1601 u96 96),Z5312,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u57 Z2512 57),(R Z5785 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,Z7194,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z164,Z3862,(R Z7392 u111 111),Z164⟩,⟨(R u116 Z1000 116),(R (R Z4969 u78 78) u106 106),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1895,(R Z5449 u100 100),Z1895,Z1895⟩,⟨(R (R Z2769 u118 118) u125 125),Z6800,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4187,Z7553,(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5054 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u100 100),(R Z5544 u106 106),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3031 57),Z6910,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4416,Z7711,(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1390 u92 92),Z5170,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2295,(R Z5711 u106 106),Z2295,Z2295⟩,⟨Z3424,Z7055,Z3424,Z3424⟩⟩,⟨⟨Z864,Z4690,Z864,Z864⟩,⟨Z1680,(R (R Z5353 u100 100) u106 106),Z1680,Z1680⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5813,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3658,Z7237,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z7243,(R u1 Z5 1)⟩,⟨Z885,Z4723,Z885,Z885⟩,⟨(R u65 Z1698 65),(R Z5360 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z5820,Z2596,Z2596⟩⟩,⟨⟨(R Z190 u100 100),Z3880,Z7423,(R Z190 u100 100)⟩,⟨(R u116 Z1009 116),(R Z4976 u78 78),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1903,(R Z5454 u106 106),Z1903,Z1903⟩,⟨Z2827,Z6810,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z365 71),Z4224,Z7572,(R u71 Z365 71)⟩,⟨(R u32 Z1184 32),(R Z5061 u100 100),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2095 57),(R Z5550 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z6918,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z609,(R Z4478 u100 100),Z7718,Z609⟩,⟨(R u28 Z1396 28),Z5185,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z5716 u106 106),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3441,Z7062,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,Z7272,(R u65 Z26 65)⟩,⟨Z909,(R Z4917 u78 78),Z909,Z909⟩,⟨Z1757,Z5384,Z1757,Z1757⟩,⟨(R u116 Z2645 116),Z5849,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z289,(R (R Z4075 u78 78) u100 100),Z7462,Z289⟩,⟨Z1062,(R Z5005 u78 78),Z1062,Z1062⟩,⟨Z1963,Z5476,Z1963,Z1963⟩,⟨Z2859,Z6848,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z422 65),Z4278,Z7608,(R u65 Z422 65)⟩,⟨(R Z1230 u96 96),Z5086,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2190,Z5586,Z2190,Z2190⟩,⟨Z3231,Z6942,Z3231,Z3231⟩⟩,⟨⟨Z654,Z4530,(R Z7779 u111 111),Z654⟩,⟨(R (R Z1471 u30 30) u61 61),Z5226,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2403,(R Z5757 u106 106),Z2403,Z2403⟩,⟨Z3500,Z7121,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,Z7298,(R u1 Z42 1)⟩,⟨Z944,(R Z4936 u78 78),Z944,Z944⟩,⟨Z1790,Z5403,Z1790,Z1790⟩,⟨(R u116 Z2697 116),Z6716,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4108 u78 78),Z7482,(R u7 Z316 7)⟩,⟨Z1105,(R Z5021 u78 78),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z5495,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,Z6870,Z2888,Z2888⟩⟩,⟨⟨Z493,Z4310,Z7637,Z493⟩,⟨(R u121 Z1279 121),(R Z5127 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,(R Z5674 u100 100),Z2235,Z2235⟩,⟨Z3325,Z6984,Z3325,Z3325⟩⟩,⟨⟨Z728,(R Z4583 u106 106),Z7808,Z728⟩,⟨(R u32 Z1560 32),(R Z5275 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2461,(R Z5774 u106 106),Z2461,Z2461⟩,⟨Z3568,Z7158,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,Z7364,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z972 28),(R Z4955 u78 78),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1831,Z5425,Z1831,Z1831⟩,⟨(R (R Z2740 u54 54) u61 61),Z6773,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4166,Z7535,(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z5042 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,(R Z5525 u100 100),Z2058,Z2058⟩,⟨(R u121 Z2961 121),Z6894,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4362,Z7684,(R u76 Z574 76)⟩,⟨Z1355,(R Z5152 u106 106),Z1355,Z1355⟩,⟨Z2256,(R Z5700 u100 100),Z2256,Z2256⟩,⟨Z3384,Z7021,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),Z4644,(R Z7850 u111 111),(R u1 Z814 1)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5318,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u121 Z2538 121),Z5792,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3627,Z7204,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z7258,(R u1 Z13 1)⟩,⟨Z891,Z4732,Z891,Z891⟩,⟨(R u65 Z1704 65),Z5367,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,Z5828,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3884,Z7437,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R (R Z4992 u78 78) u100 100) u106 106),Z1023,Z1023⟩,⟨Z1919,Z5463,Z1919,Z1919⟩,⟨Z2834,Z6814,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z369 71),Z4254,Z7584,(R u71 Z369 71)⟩,⟨(R u32 Z1197 32),Z5071,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2125 121),Z5559,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3056 121),Z6924,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z621,(R Z4490 u100 100),Z7723,Z621⟩,⟨(R u28 Z1403 28),Z5193,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2347 u111 111) u125 125),Z5730,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3447,Z7073,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,Z7277,(R u65 Z30 65)⟩,⟨Z913,(R Z4921 u78 78),Z913,Z913⟩,⟨(R (R Z1762 u100 100) u106 106),Z5389,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 Z2649 116),Z5855,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z296,(R (R Z4083 u78 78) u106 106),Z7467,Z296⟩,⟨Z1074,(R Z5009 u78 78),Z1074,Z1074⟩,⟨(R (R Z1975 u110 110) u118 118),Z5480,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2864,Z6852,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z430 65),Z4284,Z7614,(R u65 Z430 65)⟩,⟨(R Z1234 u96 96),(R Z5092 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2200,(R Z5661 u100 100),Z2200,Z2200⟩,⟨Z3255,Z6950,Z3255,Z3255⟩⟩,⟨⟨Z663,(R Z4559 u106 106),(R Z7784 u111 111),Z663⟩,⟨(R u94 Z1479 94),(R (R Z5248 u100 100) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2412,(R Z5761 u106 106),Z2412,Z2412⟩,⟨Z3506,Z7127,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,Z7303,(R u65 Z62 65)⟩,⟨Z950,(R (R Z4942 u78 78) u106 106),Z950,Z950⟩,⟨(R Z1813 u100 100),Z5409,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2705 116),Z6725,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4123,Z7495,(R u71 Z320 71)⟩,⟨(R u94 Z1113 94),(R Z5029 u78 78),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2016 71),Z5499,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2910 116),(R Z6875 u111 111),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z518 u12 12),Z4327,Z7652,(R Z518 u12 12)⟩,⟨(R u28 Z1291 28),(R Z5132 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2239,(R Z5678 u100 100),Z2239,Z2239⟩,⟨Z3341,Z6988,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),Z4592,Z7818,(R u71 Z742 71)⟩,⟨Z1591,Z5285,Z1591,Z1591⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R Z5778 u106 106),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3589,Z7173,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,Z7371,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z978 28),(R Z4959 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1842 u52 52),Z5429,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2745 u61 61),Z6786,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4174,Z7540,(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5047 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,(R Z5529 u100 100),Z2071,Z2071⟩,⟨Z3018,(R Z6898 u111 111),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z581 76),(R Z4383 u106 106),Z7701,(R u76 Z581 76)⟩,⟨Z1381,Z5157,Z1381,Z1381⟩,⟨(R Z2267 u12 12),(R Z5704 u100 100),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3390,Z7026,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),Z4662,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5322,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 Z2547 121),Z5797,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z7218,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R Z7262 u111 111),(R u1 Z17 1)⟩,⟨Z899,(R Z4907 u78 78),Z899,Z899⟩,⟨Z1717,(R Z5375 u106 106),Z1717,Z1717⟩,⟨(R Z2635 u52 52),Z5835,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4051 u78 78),Z7453,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R (R Z4996 u78 78) u100 100),Z1044,Z1044⟩,⟨Z1924,(R Z5467 u106 106),Z1924,Z1924⟩,⟨Z2849,Z6823,Z2849,Z2849⟩⟩,⟨⟨(R u1 Z389 1),(R Z4265 u100 100),Z7598,(R u1 Z389 1)⟩,⟨Z1209,(R Z5078 u106 106),Z1209,Z1209⟩,⟨(R u46 Z2141 46),Z5576,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z3060 121),Z6933,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z641,(R Z4500 u100 100),Z7769,Z641⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5210 u100 100),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5742,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3470,Z7077,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,Z7282,(R u65 Z34 65)⟩,⟨Z917,(R Z4926 u78 78),Z917,Z917⟩,⟨Z1768,Z5393,Z1768,Z1768⟩,⟨Z2656,Z5866,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z304 7),(R Z4092 u78 78),(R Z7471 u111 111),(R u7 Z304 7)⟩,⟨Z1079,(R (R Z5013 u78 78) u106 106),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5484,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2869,Z6857,Z2869,Z2869⟩⟩,⟨⟨Z459,Z4291,(R Z7620 u111 111),Z459⟩,⟨(R u57 Z1248 57),Z5097,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R (R Z5666 u100 100) u106 106),Z2212,Z2212⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z6965,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4566 u106 106),Z7790,(R u7 Z713 7)⟩,⟨(R Z1499 u125 125),Z5260,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2420,(R Z5766 u106 106),Z2420,Z2420⟩,⟨Z3522,Z7144,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,Z7332,(R u65 Z66 65)⟩,⟨Z961,(R Z4946 u78 78),Z961,Z961⟩,⟨Z1817,Z5413,Z1817,Z1817⟩,⟨(R u116 Z2714 116),Z6742,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4131,Z7508,(R u71 Z325 71)⟩,⟨(R Z1125 u118 118),(R Z5034 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2032,Z5503,Z2032,Z2032⟩,⟨(R (R Z2928 u118 118) u128 128),Z6885,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z523 76),Z4340,Z7661,(R u76 Z523 76)⟩,⟨(R u94 Z1320 94),(R Z5138 u106 106),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2243,(R Z5685 u100 100),Z2243,Z2243⟩,⟨Z3355,Z7005,Z3355,Z3355⟩⟩,⟨⟨(R u32 Z772 32),Z4610,(R Z7827 u111 111),(R u32 Z772 32)⟩,⟨Z1597,Z5301,Z1597,Z1597⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5782 u106 106),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3596,(R Z7185 u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z160,Z3859,Z7383,Z160⟩,⟨(R u28 Z987 28),(R Z4963 u78 78),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1885,(R Z5446 u100 100),Z1885,Z1885⟩,⟨Z2764,Z6794,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z341 7),Z4179,Z7548,(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5051 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u100 100),Z5540,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3022 57),Z6905,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4410,Z7706,(R u76 Z590 76)⟩,⟨Z1387,Z5164,Z1387,Z1387⟩,⟨(R u76 Z2278 76),(R Z5708 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3415,Z7047,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z854 65),Z4682,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),Z5326,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,Z5809,Z2556,Z2556⟩,⟨Z3651,Z7227,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7267,(R u65 Z21 65)⟩,⟨Z904,(R Z4912 u78 78),Z904,Z904⟩,⟨Z1726,(R Z5379 u106 106),Z1726,Z1726⟩,⟨(R u116 Z2640 116),Z5844,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z269,(R Z4062 u78 78),Z7457,Z269⟩,⟨Z1049,(R (R Z5000 u78 78) u100 100),Z1049,Z1049⟩,⟨Z1937,(R Z5471 u106 106),Z1937,Z1937⟩,⟨Z2853,Z6833,Z2853,Z2853⟩⟩,⟨⟨Z410,Z4271,Z7604,Z410⟩,⟨Z1221,Z5082,Z1221,Z1221⟩,⟨Z2151,Z5581,Z2151,Z2151⟩,⟨(R u116 Z3105 116),Z6938,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4514 u106 106),Z7775,(R Z649 u78 78)⟩,⟨Z1461,Z5220,Z1461,Z1461⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5753 u106 106),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3489,Z7111,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,(R Z7291 u111 111),(R u1 Z38 1)⟩,⟨Z940,(R Z4931 u78 78),Z940,Z940⟩,⟨Z1782,Z5397,Z1782,Z1782⟩,⟨Z2665,Z5871,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z309 7),(R Z4099 u78 78),(R Z7476 u111 111),(R u7 Z309 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5017 u78 78) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5491,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2875,Z6864,Z2875,Z2875⟩⟩,⟨⟨(R Z464 u12 12),Z4302,(R Z7627 u111 111),(R Z464 u12 12)⟩,⟨(R u121 Z1271 121),Z5101,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R (R Z5670 u100 100) u106 106),Z2223,Z2223⟩,⟨Z3319,Z6976,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),(R Z4578 u106 106),Z7798,(R u7 Z720 7)⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),(R Z5270 u106 106),(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,⟨Z2427,(R Z5770 u106 106),Z2427,Z2427⟩,⟨Z3545,Z7152,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,Z7346,(R u65 Z70 65)⟩,⟨Z968,(R Z4950 u78 78),Z968,Z968⟩,⟨Z1823,(R Z5421 u106 106),Z1823,Z1823⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6758,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4150 u106 106),Z7518,(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5038 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2049,Z5507,Z2049,Z2049⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6889,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z531,Z4354,Z7674,Z531⟩,⟨(R u28 Z1343 28),(R Z5148 u106 106),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2248,(R Z5692 u100 100),Z2248,Z2248⟩,⟨Z3373,Z7012,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z791 76),Z4624,(R Z7837 u111 111),(R u76 Z791 76)⟩,⟨(R Z1602 u96 96),Z5313,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u57 Z2516 57),(R Z5786 u106 106),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3616,Z7195,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3864,Z7400,(R Z165 u12 12)⟩,⟨Z1002,(R Z4971 u78 78),Z1002,Z1002⟩,⟨Z1897,(R Z5450 u100 100),Z1897,Z1897⟩,⟨(R (R Z2770 u118 118) u125 125),Z6801,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4191,(R Z7554 u111 111),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5055 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u100 100),(R Z5545 u106 106),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3032 57),Z6911,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4418,Z7712,(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1391 u92 92),Z5171,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u46 Z2297 46),(R Z5712 u106 106),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3425,Z7056,Z3425,Z3425⟩⟩,⟨⟨Z875,Z4698,Z875,Z875⟩,⟨(R u65 Z1689 65),(R Z5354 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5814,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3661,Z7239,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z7244,(R u1 Z6 1)⟩,⟨Z887,Z4724,Z887,Z887⟩,⟨(R u65 Z1700 65),(R Z5361 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2602 116),Z5821,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,Z7428,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 Z1012 116),(R Z4977 u78 78),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1905,Z5456,Z1905,Z1905⟩,⟨Z2830,Z6811,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z366 71),Z4234,Z7579,(R u71 Z366 71)⟩,⟨(R u32 Z1191 32),(R Z5063 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2100 57),Z5551,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3047 121),Z6919,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z611,(R Z4484 u100 100),Z7719,Z611⟩,⟨(R u28 Z1398 28),Z5188,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z5717,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3443,Z7068,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z7273,(R u65 Z27 65)⟩,⟨Z910,(R Z4918 u78 78),Z910,Z910⟩,⟨(R (R Z1759 u100 100) u106 106),Z5385,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u116 Z2646 116),Z5850,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z292,(R (R Z4076 u78 78) u100 100),Z7463,Z292⟩,⟨Z1070,(R Z5006 u78 78),Z1070,Z1070⟩,⟨(R (R Z1971 u110 110) u118 118),Z5477,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2860,Z6849,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z424 65),Z4279,(R Z7609 u111 111),(R u65 Z424 65)⟩,⟨Z1231,Z5087,Z1231,Z1231⟩,⟨Z2194,(R (R Z5653 u100 100) u106 106),Z2194,Z2194⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6943 u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4554 u106 106),Z7781,(R u46 Z656 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5230,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2406,(R Z5758 u106 106),Z2406,Z2406⟩,⟨Z3501,Z7122,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3805,Z7299,(R u1 Z43 1)⟩,⟨Z945,(R Z4937 u78 78),Z945,Z945⟩,⟨Z1791,Z5406,Z1791,Z1791⟩,⟨(R u116 Z2699 116),Z6717,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4114 u78 78),(R Z7483 u111 111),(R u7 Z317 7)⟩,⟨(R u94 Z1107 94),(R Z5022 u78 78),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2007 71),Z5496,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6871 u111 111),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4311,Z7638,(R Z514 u12 12)⟩,⟨(R u121 Z1280 121),(R (R Z5128 u100 100) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2236 u111 111),(R Z5675 u100 100),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3326,Z6985,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z733 71),(R Z4584 u106 106),(R Z7809 u111 111),(R u71 Z733 71)⟩,⟨Z1566,(R Z5276 u106 106),Z1566,Z1566⟩,⟨Z2463,(R Z5775 u106 106),Z2463,Z2463⟩,⟨Z3570,Z7159,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,Z7366,(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R (R Z4956 u78 78) u106 106),Z973,Z973⟩,⟨Z1833,Z5426,Z1833,Z1833⟩,⟨(R (R Z2741 u54 54) u61 61),Z6775,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4168,(R Z7536 u111 111),Z334⟩,⟨(R u7 Z1146 7),(R Z5044 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2059,(R Z5526 u100 100),Z2059,Z2059⟩,⟨(R u121 Z2962 121),Z6895,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4366,Z7697,(R u76 Z576 76)⟩,⟨Z1358,(R Z5153 u106 106),Z1358,Z1358⟩,⟨Z2259,(R Z5701 u100 100),Z2259,Z2259⟩,⟨Z3385,Z7022,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),Z4650,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5319,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u121 Z2541 121),Z5793,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,Z7206,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,Z7259,(R u1 Z14 1)⟩,⟨Z892,(R Z4904 u78 78),Z892,Z892⟩,⟨Z1706,Z5371,Z1706,Z1706⟩,⟨Z2632,Z5830,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,Z7438,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1025,(R (R Z4993 u78 78) u100 100),Z1025,Z1025⟩,⟨Z1920,(R Z5464 u106 106),Z1920,Z1920⟩,⟨Z2836,(R Z6815 u111 111),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z370 71),Z4255,(R Z7585 u111 111),(R u71 Z370 71)⟩,⟨(R u32 Z1200 32),Z5073,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2126 121),Z5564,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3057 121),Z6925,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z623,(R Z4492 u100 100),Z7726,Z623⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5198 u106 106),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5731,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3449,Z7074,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,Z7278,(R u65 Z31 65)⟩,⟨Z914,(R Z4922 u78 78),Z914,Z914⟩,⟨(R Z1763 u106 106),Z5390,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2651,Z5858,Z2651,Z2651⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4084 u78 78) u106 106),Z7468,(R Z297 u78 78)⟩,⟨Z1075,(R Z5010 u78 78),Z1075,Z1075⟩,⟨(R (R Z1976 u110 110) u118 118),Z5481,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2865,(R Z6853 u111 111),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z431 65),Z4286,(R Z7615 u111 111),(R u65 Z431 65)⟩,⟨Z1235,Z5093,Z1235,Z1235⟩,⟨Z2206,(R (R Z5663 u100 100) u106 106),Z2206,Z2206⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z6952,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z705,(R Z4560 u106 106),Z7786,Z705⟩,⟨(R u94 Z1481 94),(R Z5251 u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2413,(R Z5762 u106 106),Z2413,Z2413⟩,⟨Z3517,Z7137,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,Z7309,(R u65 Z63 65)⟩,⟨Z952,(R Z4943 u78 78),Z952,Z952⟩,⟨(R Z1814 u100 100),Z5410,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2707 116),Z6727,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4124,Z7497,(R u71 Z321 71)⟩,⟨Z1114,(R Z5030 u78 78),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5500,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2911 116),(R Z6878 u111 111),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z519,(R Z4330 u106 106),Z7654,Z519⟩,⟨(R u28 Z1302 28),(R Z5133 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2240 u111 111),(R Z5679 u100 100),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3351,Z6991,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),Z4594,Z7823,(R u71 Z745 71)⟩,⟨Z1592,Z5290,Z1592,Z1592⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R Z5779 u106 106),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3591,Z7179,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3841,Z7377,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z981 28),(R Z4960 u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1844 u52 52),Z5430,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2757,Z6787,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z338 7),Z4175,Z7542,(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5048 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2072,(R Z5530 u100 100),Z2072,Z2072⟩,⟨(R u57 Z3019 57),Z6900,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4390,(R Z7702 u111 111),(R u76 Z583 76)⟩,⟨Z1384,Z5160,Z1384,Z1384⟩,⟨(R Z2268 u12 12),(R Z5705 u100 100),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3410,(R Z7028 u111 111),Z3410,Z3410⟩⟩,⟨⟨(R u65 Z849 65),Z4663,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z5323,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z5799,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z7221,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7264,(R u1 Z18 1)⟩,⟨Z901,(R (R Z4909 u78 78) u100 100),Z901,Z901⟩,⟨Z1720,(R Z5376 u106 106),Z1720,Z1720⟩,⟨(R Z2637 u52 52),Z5837,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z247,(R Z4052 u78 78),Z7454,Z247⟩,⟨Z1046,(R (R Z4997 u78 78) u100 100),Z1046,Z1046⟩,⟨Z1925,(R Z5468 u106 106),Z1925,Z1925⟩,⟨Z2850,Z6825,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z392 1),(R Z4267 u100 100),Z7599,(R u1 Z392 1)⟩,⟨Z1212,Z5079,Z1212,Z1212⟩,⟨(R u46 Z2143 46),Z5578,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3069,Z6934,Z3069,Z3069⟩⟩,⟨⟨Z644,(R Z4501 u100 100),Z7770,Z644⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5212 u106 106),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5745,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3471,Z7089,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3783,(R Z7284 u111 111),Z35⟩,⟨Z924,(R (R Z4927 u78 78) u106 106),Z924,Z924⟩,⟨Z1771,Z5394,Z1771,Z1771⟩,⟨Z2657,Z5868,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z305 7),(R Z4094 u78 78),Z7473,(R u7 Z305 7)⟩,⟨Z1082,(R (R Z5014 u78 78) u106 106),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z5485,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2872,Z6858,Z2872,Z2872⟩⟩,⟨⟨Z460,Z4292,Z7622,Z460⟩,⟨(R u121 Z1265 121),Z5098,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2213,(R (R Z5667 u100 100) u106 106),Z2213,Z2213⟩,⟨(R (R Z3263 u111 111) u125 125),Z6971,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4570 u106 106),(R Z7791 u111 111),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5266,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2423,(R Z5767 u106 106),Z2423,Z2423⟩,⟨Z3524,Z7145,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,Z7336,(R u65 Z67 65)⟩,⟨Z964,(R Z4947 u78 78),Z964,Z964⟩,⟨Z1819,Z5415,Z1819,Z1819⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6753,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4135,Z7513,(R u71 Z326 71)⟩,⟨Z1129,(R Z5035 u78 78),Z1129,Z1129⟩,⟨Z2036,Z5504,Z2036,Z2036⟩,⟨(R u57 Z2939 57),Z6886,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4342,Z7668,(R u76 Z525 76)⟩,⟨(R u94 Z1331 94),Z5139,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2244,(R Z5688 u100 100),Z2244,Z2244⟩,⟨Z3357,Z7008,Z3357,Z3357⟩⟩,⟨⟨Z773,Z4614,Z7829,Z773⟩,⟨Z1598,Z5305,Z1598,Z1598⟩,⟨Z2507,(R Z5783 u106 106),Z2507,Z2507⟩,⟨Z3610,Z7191,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3860,Z7384,(R Z162 u12 12)⟩,⟨Z997,(R Z4964 u78 78),Z997,Z997⟩,⟨Z1893,(R Z5447 u100 100),Z1893,Z1893⟩,⟨(R (R Z2766 u118 118) u125 125),Z6795,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4184,Z7551,(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5052 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u100 100),Z5541,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3029 57),Z6906,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4411,Z7707,(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1388 u92 92),Z5165,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u76 Z2287 76),(R Z5709 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3418,Z7049,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z856 65),Z4683,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1674 1),(R Z5328 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2560,Z5810,Z2560,Z2560⟩,⟨Z3653,Z7232,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,Z7268,(R u65 Z22 65)⟩,⟨Z905,(R Z4913 u78 78),Z905,Z905⟩,⟨Z1729,(R Z5380 u106 106),Z1729,Z1729⟩,⟨(R u116 Z2642 116),Z5845,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z270,(R Z4063 u78 78),(R Z7458 u111 111),Z270⟩,⟨Z1053,(R (R Z5002 u78 78) u106 106),Z1053,Z1053⟩,⟨Z1951,(R Z5472 u106 106),Z1951,Z1951⟩,⟨Z2854,Z6834,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z415 65),Z4272,Z7605,(R u65 Z415 65)⟩,⟨Z1224,Z5083,Z1224,Z1224⟩,⟨(R u46 Z2154 46),Z5582,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6939,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4516 u106 106),Z7776,(R Z650 u78 78)⟩,⟨Z1464,Z5221,Z1464,Z1464⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5754 u106 106),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3491,Z7112,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,Z7293,(R u1 Z39 1)⟩,⟨Z941,(R Z4932 u78 78),Z941,Z941⟩,⟨Z1787,Z5398,Z1787,Z1787⟩,⟨(R u116 Z2693 116),Z5872,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4100 u78 78),Z7478,(R u7 Z312 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5018 u78 78) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2876,Z6865,Z2876,Z2876⟩⟩,⟨⟨(R u76 Z469 76),Z4303,Z7634,(R u76 Z469 76)⟩,⟨(R u121 Z1274 121),Z5108,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,(R (R Z5671 u100 100) u106 106),Z2224,Z2224⟩,⟨Z3320,Z6978,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z722 7),(R Z4580 u106 106),Z7799,(R u7 Z722 7)⟩,⟨Z1553,(R Z5271 u106 106),Z1553,Z1553⟩,⟨Z2454,(R Z5771 u106 106),Z2454,Z2454⟩,⟨Z3546,Z7153,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,Z7347,(R u65 Z71 65)⟩,⟨Z969,(R Z4951 u78 78),Z969,Z969⟩,⟨Z1825,Z5422,Z1825,Z1825⟩,⟨Z2719,Z6760,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),(R Z4151 u106 106),Z7531,(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5039 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,Z5508,Z2052,Z2052⟩,⟨(R u121 Z2955 121),Z6890,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z535,Z4356,(R Z7675 u111 111),Z535⟩,⟨(R u28 Z1346 28),(R Z5149 u106 106),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2250,(R Z5696 u100 100),Z2250,Z2250⟩,⟨Z3375,Z7016,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z802 76),Z4634,Z7839,(R u76 Z802 76)⟩,⟨(R Z1603 u96 96),(R Z5315 u100 100),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 Z2518 57),(R Z5787 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3617,Z7196,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3866,Z7405,(R Z166 u12 12)⟩,⟨(R u116 Z1003 116),(R Z4972 u78 78),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1899,(R Z5451 u100 100),Z1899,Z1899⟩,⟨(R Z2771 u125 125),Z6802,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4195,Z7556,(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5056 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5546 u106 106),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6912,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4470 u100 100),Z7713,(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1392 u92 92),Z5176,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u46 Z2299 46),(R Z5713 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3427,Z7059,Z3427,Z3427⟩⟩,⟨⟨Z877,Z4706,Z877,Z877⟩,⟨(R u65 Z1692 65),(R Z5356 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5815,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3663,Z7240,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z7247,(R u1 Z7 1)⟩,⟨Z888,Z4726,Z888,Z888⟩,⟨(R u65 Z1701 65),(R Z5362 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5822,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,Z7433,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 Z1015 116),(R Z4978 u78 78),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1911,Z5458,Z1911,Z1911⟩,⟨Z2831,Z6812,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z367 71),Z4248,Z7581,(R u71 Z367 71)⟩,⟨(R u32 Z1193 32),Z5064,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2121 121),Z5557,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3048 121),Z6920,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z615,(R Z4486 u100 100),(R Z7720 u111 111),Z615⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5190,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z5727,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3445,Z7069,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,Z7274,(R u65 Z28 65)⟩,⟨Z911,(R Z4919 u78 78),Z911,Z911⟩,⟨(R (R Z1760 u100 100) u106 106),Z5387,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u116 Z2647 116),Z5851,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4079 u78 78),Z7464,(R Z294 u78 78)⟩,⟨Z1072,(R Z5007 u78 78),Z1072,Z1072⟩,⟨(R Z1973 u118 118),Z5478,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2862,Z6850,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z427 65),Z4280,Z7612,(R u65 Z427 65)⟩,⟨(R Z1232 u96 96),Z5088,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2196,(R Z5655 u100 100),Z2196,Z2196⟩,⟨(R (R Z3233 u61 61) u64 64),Z6945,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z657,(R Z4556 u106 106),Z7782,Z657⟩,⟨(R u94 Z1475 94),Z5233,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2407,(R Z5759 u106 106),Z2407,Z2407⟩,⟨Z3503,Z7123,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3806,Z7300,(R u1 Z44 1)⟩,⟨Z947,(R (R Z4940 u78 78) u100 100),Z947,Z947⟩,⟨Z1802,Z5407,Z1802,Z1802⟩,⟨(R u116 Z2701 116),Z6719,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4115 u78 78),Z7485,(R u71 Z318 71)⟩,⟨Z1108,(R Z5026 u78 78),Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z5497,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6873,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4315,Z7639,(R Z515 u12 12)⟩,⟨Z1288,(R Z5129 u100 100),Z1288,Z1288⟩,⟨(R Z2237 u111 111),(R Z5676 u100 100),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3328,Z6986,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z736 71),(R Z4586 u106 106),(R Z7812 u111 111),(R u71 Z736 71)⟩,⟨Z1579,Z5282,Z1579,Z1579⟩,⟨Z2472,(R Z5776 u106 106),Z2472,Z2472⟩,⟨Z3585,Z7162,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R Z7367 u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z975 28),(R Z4957 u78 78),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1836,Z5427,Z1836,Z1836⟩,⟨(R (R Z2743 u54 54) u61 61),Z6779,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4170,Z7538,(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5045 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,(R Z5527 u100 100),Z2064,Z2064⟩,⟨(R u121 Z2963 121),Z6896,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4367,Z7698,(R u76 Z577 76)⟩,⟨Z1378,(R Z5154 u106 106),Z1378,Z1378⟩,⟨(R Z2264 u12 12),(R Z5702 u100 100),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3386,Z7023,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),Z4652,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1614 32),Z5320,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2542 121),Z5794,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,Z7209,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,Z7260,(R u1 Z15 1)⟩,⟨Z894,(R Z4905 u78 78),Z894,Z894⟩,⟨Z1712,(R Z5373 u106 106),Z1712,Z1712⟩,⟨Z2633,Z5831,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,Z7440,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1030,(R (R Z4994 u78 78) u100 100),Z1030,Z1030⟩,⟨Z1921,(R Z5465 u106 106),Z1921,Z1921⟩,⟨Z2839,Z6817,Z2839,Z2839⟩⟩,⟨⟨Z386,Z4258,Z7587,Z386⟩,⟨(R u32 Z1202 32),(R Z5076 u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2128 121),Z5571,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3058 121),Z6926,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z625,(R Z4494 u100 100),(R Z7727 u111 111),Z625⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5206,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5740,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3467,Z7075,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,Z7279,(R u65 Z32 65)⟩,⟨Z915,(R Z4923 u78 78),Z915,Z915⟩,⟨(R (R Z1764 u100 100) u106 106),Z5391,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2652,Z5862,Z2652,Z2652⟩⟩,⟨⟨(R Z298 u78 78),(R Z4087 u78 78),Z7469,(R Z298 u78 78)⟩,⟨Z1076,(R Z5011 u78 78),Z1076,Z1076⟩,⟨Z1977,Z5482,Z1977,Z1977⟩,⟨Z2866,Z6855,Z2866,Z2866⟩⟩,⟨⟨Z436,Z4288,Z7618,Z436⟩,⟨(R u57 Z1239 57),Z5094,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R (R Z5664 u100 100) u106 106),Z2207,Z2207⟩,⟨(R (R Z3259 u125 125) u128 128),Z6953,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4562 u106 106),Z7787,(R u7 Z707 7)⟩,⟨Z1485,(R Z5256 u100 100),Z1485,Z1485⟩,⟨Z2417,(R Z5763 u106 106),Z2417,Z2417⟩,⟨Z3519,Z7139,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3822,Z7314,(R u65 Z64 65)⟩,⟨Z954,(R Z4944 u78 78),Z954,Z954⟩,⟨(R Z1815 u100 100),Z5411,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2710 116),Z6732,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4128,Z7503,(R u71 Z322 71)⟩,⟨(R u94 Z1116 94),(R Z5031 u78 78),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2022 71),Z5501,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,Z6880,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z520 76),(R Z4331 u106 106),Z7656,(R u76 Z520 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5136 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2241 u111 111),(R Z5682 u100 100),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3352,Z7001,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),Z4595,(R Z7824 u111 111),(R u71 Z748 71)⟩,⟨Z1594,Z5293,Z1594,Z1594⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R Z5780 u106 106),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3593,Z7182,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,Z7378,(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R Z4961 u78 78),Z982,Z982⟩,⟨Z1871,(R (R Z5444 u100 100) u106 106),Z1871,Z1871⟩,⟨Z2758,Z6788,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z339 7),Z4176,(R Z7543 u111 111),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5049 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2076,(R Z5531 u100 100),Z2076,Z2076⟩,⟨(R u57 Z3020 57),Z6902,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4392,Z7704,(R u76 Z585 76)⟩,⟨Z1385,Z5162,Z1385,Z1385⟩,⟨Z2274,(R Z5706 u100 100),Z2274,Z2274⟩,⟨Z3412,(R Z7031 u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z851 65),Z4668,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z5324,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z5800,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3647,Z7223,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,Z7265,(R u65 Z19 65)⟩,⟨Z902,(R Z4910 u78 78),Z902,Z902⟩,⟨Z1723,(R Z5377 u106 106),Z1723,Z1723⟩,⟨(R Z2638 u52 52),Z5841,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z267,(R Z4058 u78 78),Z7455,Z267⟩,⟨Z1047,(R (R Z4998 u78 78) u100 100),Z1047,Z1047⟩,⟨Z1928,(R Z5469 u106 106),Z1928,Z1928⟩,⟨Z2851,Z6831,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z398 1),(R Z4268 u100 100),Z7601,(R u1 Z398 1)⟩,⟨Z1215,Z5080,Z1215,Z1215⟩,⟨(R u46 Z2147 46),Z5579,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3071,Z6935,Z3071,Z3071⟩⟩,⟨⟨(R Z646 u78 78),(R Z4502 u100 100),Z7771,(R Z646 u78 78)⟩,⟨Z1447,Z5214,Z1447,Z1447⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5750,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3472,Z7101,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,Z7286,(R u1 Z36 1)⟩,⟨Z935,(R Z4929 u78 78),Z935,Z935⟩,⟨Z1773,Z5395,Z1773,Z1773⟩,⟨Z2658,Z5869,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),(R Z4095 u78 78),Z7474,(R u7 Z306 7)⟩,⟨Z1088,(R (R Z5015 u78 78) u106 106),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z5486,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2873,Z6859,Z2873,Z2873⟩⟩,⟨⟨(R Z461 u12 12),Z4294,Z7623,(R Z461 u12 12)⟩,⟨(R u121 Z1268 121),Z5099,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,(R (R Z5668 u100 100) u106 106),Z2217,Z2217⟩,⟨Z3317,Z6973,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),(R Z4571 u106 106),Z7793,(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5268 u106 106),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2425,(R Z5768 u106 106),Z2425,Z2425⟩,⟨Z3528,Z7146,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,Z7337,(R u65 Z68 65)⟩,⟨Z966,(R Z4948 u78 78),Z966,Z966⟩,⟨Z1820,Z5417,Z1820,Z1820⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6755,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4136,Z7515,(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5036 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,Z5505,Z2042,Z2042⟩,⟨(R u57 Z2941 57),Z6887,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4346,Z7672,(R u76 Z526 76)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5142,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2245,(R Z5690 u100 100),Z2245,Z2245⟩,⟨Z3359,Z7009,Z3359,Z3359⟩⟩,⟨⟨(R u32 Z774 32),Z4616,(R Z7831 u111 111),(R u32 Z774 32)⟩,⟨(R Z1600 u96 96),Z5310,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2509 57),(R Z5784 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z7193,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3861,(R Z7385 u111 111),(R Z163 u12 12)⟩,⟨Z999,(R Z4965 u78 78),Z999,Z999⟩,⟨Z1894,(R Z5448 u100 100),Z1894,Z1894⟩,⟨(R (R Z2767 u118 118) u125 125),Z6799,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4186,Z7552,(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z5053 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2080,(R Z5543 u106 106),Z2080,Z2080⟩,⟨(R u57 Z3030 57),Z6909,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4412,Z7708,(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1389 u92 92),Z5167,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5710 u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3422,Z7054,Z3422,Z3422⟩⟩,⟨⟨Z859,Z4688,Z859,Z859⟩,⟨(R u1 Z1675 1),Z5338,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2570,Z5812,Z2570,Z2570⟩,⟨Z3656,Z7234,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R Z7269 u111 111),(R u65 Z23 65)⟩,⟨Z906,(R Z4914 u78 78),Z906,Z906⟩,⟨Z1735,(R Z5381 u106 106),Z1735,Z1735⟩,⟨(R u116 Z2643 116),Z5846,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z272,(R Z4064 u78 78),Z7460,Z272⟩,⟨Z1056,(R Z5003 u78 78),Z1056,Z1056⟩,⟨Z1954,Z5473,Z1954,Z1954⟩,⟨Z2855,Z6835,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z418 65),(R Z4274 u106 106),Z7606,(R u65 Z418 65)⟩,⟨Z1227,Z5084,Z1227,Z1227⟩,⟨(R Z2160 u58 58),Z5584,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3211,Z6940,Z3211,Z3211⟩⟩,⟨⟨Z651,Z4524,Z7777,Z651⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5223 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5755 u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3495,Z7117,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3791,Z7294,(R u1 Z40 1)⟩,⟨Z942,(R Z4934 u78 78),Z942,Z942⟩,⟨Z1788,Z5400,Z1788,Z1788⟩,⟨(R u116 Z2694 116),Z6713,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4103 u78 78),Z7479,(R u7 Z314 7)⟩,⟨Z1103,(R (R Z5019 u78 78) u106 106),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z5493,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2877,(R Z6866 u111 111),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z480 76),Z4306,Z7635,(R u76 Z480 76)⟩,⟨(R u121 Z1276 121),Z5113,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,(R Z5672 u100 100),Z2225,Z2225⟩,⟨Z3321,Z6981,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),(R Z4581 u106 106),Z7802,(R u7 Z723 7)⟩,⟨(R u32 Z1554 32),(R Z5272 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2456 46),(R Z5772 u106 106),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3550,Z7154,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z87,Z3830,Z7349,Z87⟩,⟨Z970,(R Z4952 u78 78),Z970,Z970⟩,⟨Z1827,Z5423,Z1827,Z1827⟩,⟨Z2735,(R Z6761 u111 111),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),Z4154,Z7532,(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5040 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,(R Z5521 u100 100),Z2053,Z2053⟩,⟨(R u121 Z2956 121),Z6892,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z545,Z4358,Z7677,Z545⟩,⟨(R u28 Z1347 28),(R Z5150 u106 106),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2253,(R Z5698 u100 100),Z2253,Z2253⟩,⟨Z3378,Z7017,Z3378,Z3378⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4636,(R Z7843 u111 111),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1604 u96 96),Z5316,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u57 Z2521 57),(R Z5788 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3619,Z7197,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3868,Z7414,(R u76 Z181 76)⟩,⟨(R u116 Z1006 116),(R Z4973 u78 78),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1900,(R Z5452 u100 100),Z1900,Z1900⟩,⟨Z2825,Z6806,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),(R Z4208 u100 100),(R Z7561 u111 111),(R u71 Z363 71)⟩,⟨Z1177,Z5057,Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R Z5548 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z6913,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,(R Z4472 u100 100),Z7714,Z599⟩,⟨Z1393,Z5178,Z1393,Z1393⟩,⟨Z2310,(R Z5714 u106 106),Z2310,Z2310⟩,⟨Z3428,Z7060,Z3428,Z3428⟩⟩,⟨⟨Z879,Z4711,Z879,Z879⟩,⟨(R u65 Z1694 65),(R Z5357 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2589 116),Z5816,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3665,Z7241,Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39113 ok39113)
