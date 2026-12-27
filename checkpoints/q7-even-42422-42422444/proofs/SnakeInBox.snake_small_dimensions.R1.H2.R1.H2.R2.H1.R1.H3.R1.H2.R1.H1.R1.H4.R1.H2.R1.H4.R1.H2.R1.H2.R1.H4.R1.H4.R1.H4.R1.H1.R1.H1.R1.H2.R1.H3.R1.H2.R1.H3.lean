import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s39134 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 6272631656766815633428) (lf 90117)) (node (lf 15235113123) (lf 116558433779736) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 4295442476) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621465828) (lf 9150539935839179931724) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9740205143286557491204) (lf 3342703) (lf 7453250300183650320406) (lf 9740205143286557491204)) (node (lf 12819226791) (lf 136347495268380) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 1080990361923141676) (lf 14295916739) (lf 14295916739)) (node (lf 9372026984762365821102) (lf 9150666049822886068324) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11879587985) (lf 131950455947292) (lf 107764488863812) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 1053967664244621340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489179290) (lf 123151745351738) (lf 122060489179290) (lf 122060489179290)) (node (lf 206716307161204) (lf 855771899257929736) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12416393365) (lf 131950455947322) (lf 8560199070791429079082) (lf 12416393365)) (node (lf 125907840311491) (lf 14227767368) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 1117012562409111616) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 8559955859918876213260) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597573) (lf 3211601) (lf 7231889370199221420052) (lf 1597573)) (node (lf 127005875298467) (lf 9371765728147973521432) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 125351036977196) (lf 7449731147) (lf 7449731147)) (node (lf 131407411962027) (lf 9371972922318135263308) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1155085) (lf 3187075) (lf 8560226081394077073430) (lf 1155085)) (node (lf 16107577488) (lf 126450682773532) (lf 16107577488) (lf 16107577488)) (node (lf 14295916693) (lf 1144014369366425654) (lf 14295916693) (lf 14295916693)) (node (lf 132506789224625) (lf 12349341813) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013723795) (lf 589835) (lf 909835987118014534) (lf 12013723795)) (node (lf 35738356244511) (lf 589868) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034719) (lf 1080980466318344250) (lf 53332690034719) (lf 53332690034719)) (node (lf 14093884496544902529086) (lf 7674593206973476683784) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 119857371897994) (lf 119856096297032) (lf 1044939579503476798) (lf 119857371897994)) (node (lf 98531217785703672605851654) (lf 139651667968076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365639) (lf 1008918473160097864) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490077) (lf 882793497290637324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 7305793440084505690132) (lf 1409392645)) (node (lf 128654538793098) (lf 9150539907251877609496) (lf 128654538793098) (lf 128654538793098)) (node (lf 53331750395977) (lf 954875276826345516) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315693613) (lf 9150611997831264501844) (lf 7315693613) (lf 7315693613))) (node (node (lf 647199) (lf 83571943604235) (lf 891813891624452122) (lf 647199)) (node (lf 1515669) (lf 116553870278684) (lf 1515669) (lf 1515669)) (node (lf 16577716375) (lf 1035927976699035702) (lf 16577716375) (lf 16577716375)) (node (lf 679987) (lf 6272523563778688778248) (lf 679987) (lf 679987))) (node (node (lf 10268876933) (lf 16644104312) (lf 8560081973902582349860) (lf 10268876933)) (node (lf 1144019320927797406) (lf 119858981978166) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114587343) (lf 1080990361923141690) (lf 17114587343) (lf 17114587343)) (node (lf 3252619) (lf 7231979435594699227144) (lf 3252619) (lf 3252619))) (node (node (lf 10805829783) (lf 1117004867103031372) (lf 1071971072872398928) (lf 10805829783)) (node (lf 57729796874249) (lf 125359358771296) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143526599) (lf 1026940568519524424) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326251) (lf 8560081960708442816524) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7231862348606289805445) (lf 3539301) (lf 792721505414152214) (lf 7231862348606289805445)) (node (lf 3288719399) (lf 15301640220) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 1026940568519524396) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192090831) (lf 8855464095949909688410) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695919) (lf 1053925884748972056) (lf 882796797167697958) (lf 1695919)) (node (lf 105015777091735) (lf 1008922871206674460) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398278171) (lf 8855491097756464660534) (lf 51133398278171) (lf 51133398278171)) (node (lf 8523800679) (lf 8781316786604770230280) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282224791) (lf 126453166161964) (lf 8560145025396877279270) (lf 12282224791)) (node (lf 14161633475) (lf 15704342586) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 139646433034304) (lf 7181475939) (lf 7181475939)) (node (lf 3178765) (lf 8560289124092278980616) (lf 3178765) (lf 3178765))) (node (node (lf 123156108083344) (lf 1080990363466727526) (lf 8781587035567761784900) (lf 123156108083344)) (node (lf 129207314768067) (lf 136355146301546) (lf 129207314768067) (lf 129207314768067)) (node (lf 57731273498697) (lf 1053968763756265544) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522875) (lf 8191029990041315360788) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3408201) (lf 7305649324896429572116) (lf 155655)) (node (lf 1315106069256880132) (lf 126454038577176) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114362968260804) (lf 119852807700524) (lf 114362968260804) (lf 114362968260804)) (node (lf 136355549880550) (lf 8486484170782192386124) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 79174032212100) (lf 3359091) (lf 882806692101259286) (lf 79174032212100)) (node (lf 1450033) (lf 954863182198259740) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 1144046255204073516) (lf 1728659) (lf 1728659)) (node (lf 62129856913489) (lf 9372063008604333998182) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 1138732) (lf 122058140024926) (lf 1204243)) (node (lf 16711622809) (lf 1053968763756265500) (lf 16711622809) (lf 16711622809)) (node (lf 6241869909) (lf 131948912115770) (lf 6241869909) (lf 6241869909)) (node (lf 16712016057) (lf 936836692550746120) (lf 16712016057) (lf 16712016057))) (node (node (lf 12416393353) (lf 9060286528) (lf 882806693846089776) (lf 12416393353)) (node (lf 125907840311429) (lf 15435874376) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425509) (lf 1053967664244621376) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293463) (lf 6272568601973985820684) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3342675) (lf 7305703368091958116372) (lf 1204363)) (node (lf 1035927981061849222) (lf 1053925882802421784) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 136347495432236) (lf 14027448523) (lf 14027448523)) (node (lf 130857656139946) (lf 9150666036628746534988) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 855771900465889306) (lf 81000834017446539126980612)) (node (lf 1499315) (lf 139646432919580) (lf 1499315) (lf 1499315)) (node (lf 1827027) (lf 981884780365217846) (lf 1827027) (lf 1827027)) (node (lf 132507124760752) (lf 101166210834470) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7748434236364146507923) (lf 14630838362) (lf 936859783905542218) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 15033172012) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664121374) (lf 1035947767908483130) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204310388927) (lf 8560054936911655288840) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1279072873654468628) (lf 126452897726536) (lf 936856486981271620) (lf 1279072873654468628)) (node (lf 15503777987) (lf 126458065109076) (lf 15503777987) (lf 15503777987)) (node (lf 65427854647335) (lf 1080976068271767624) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195173) (lf 999887087602483212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 8781532965983954173972) (lf 4630683653)) (node (lf 26941055131661) (lf 9371972893730832941080) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 1053954470104891436) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574827) (lf 9150621005030519259220) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187975) (lf 116557292929035) (lf 8560172040397571784730) (lf 1187975)) (node (lf 1499191) (lf 126450682888220) (lf 1499191) (lf 1499191)) (node (lf 2040021) (lf 1144014369366540342) (lf 2040021) (lf 2040021)) (node (lf 2023603) (lf 5682263782215928414216) (lf 2023603) (lf 2023603))) (node (node (lf 954846693886673028) (lf 17046757502) (lf 828755801064947750) (lf 954846693886673028)) (node (lf 21475369008) (lf 128655075131446) (lf 21475369008) (lf 21475369008)) (node (lf 1585320401457348688) (lf 1144042956669141050) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 8781505937789120135176) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 1117009265149542484) (lf 8560172060188781084734) (lf 12819095707)) (node (lf 50033081294923) (lf 136354475212896) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805726941351) (lf 1117012562409111624) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178801) (lf 909828289194442764) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3309929) (lf 936836693490270230) (lf 319495)) (node (lf 4228243499) (lf 16643981340) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 1144034160575987756) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507192058031) (lf 9150621008329054142554) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 229387) (lf 792727003643379754) (lf 3288473613)) (node (lf 135802102669463) (lf 1080980466318344220) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 4832362554) (lf 52232909840411) (lf 52232909840411)) (node (lf 16712130791) (lf 7674521149379438624776) (lf 16712130791) (lf 16712130791))) (node (node (lf 153933305790472) (lf 131950724382764) (lf 8560226090190170095654) (lf 153933305790472)) (node (lf 55530236715075) (lf 589888) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181459523) (lf 1080976068271767616) (lf 7181459523) (lf 7181459523)) (node (lf 3293453) (lf 720657313635139596) (lf 3293453) (lf 3293453))) (node (node (lf 2886000675) (lf 1080992562758418538) (lf 8191264204709729747014) (lf 2886000675)) (node (lf 8634058123378647646346) (lf 139654620758136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642341) (lf 1080992560946430024) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 747685509006147604) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 828753600833699860) (lf 286739)) (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (node (lf 114362968211596) (lf 131948912001068) (lf 114362968211596) (lf 114362968211596)) (node (lf 61030211084331) (lf 9371927886321861476428) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 106507) (lf 3252619) (lf 999900282413105174) (lf 106507)) (node (lf 11216124826914795126800) (lf 1144014369366392860) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 51132995625029) (lf 918834384642457654) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129454063665) (lf 87970057986056) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422740499) (lf 1105978) (lf 891817190561988670) (lf 3422740499)) (node (lf 32439015923739) (lf 1080992560946429980) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321741) (lf 1008918473160097850) (lf 6510321741) (lf 6510321741)) (node (lf 1007707) (lf 6125057697579801018376) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 131948912050187) (lf 8560145030894435418160) (lf 50031738740763)) (node (lf 1026932878448541828) (lf 17046683720) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127558718603428) (lf 1053968763756265536) (lf 127558718603428) (lf 127558718603428)) (node (lf 3162395) (lf 828747003226963980) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3473749) (lf 891813891221798932) (lf 1597587)) (node (lf 58827831877675) (lf 981868287690801176) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 119852807815212) (lf 13893198023) (lf 13893198023)) (node (lf 7584194667) (lf 8486484175180238897236) (lf 7584194667) (lf 7584194667))) (node (node (lf 112159649513604) (lf 3539325) (lf 1044923084815794202) (lf 112159649513604)) (node (lf 12282388627) (lf 119852807749660) (lf 12282388627) (lf 12282388627)) (node (lf 2023647) (lf 1080963973643763766) (lf 2023647) (lf 2023647)) (node (lf 1007735) (lf 108864000139334) (lf 1007735) (lf 1007735))) (node (node (lf 46730922074117) (lf 15301640203) (lf 1071984265401319528) (lf 46730922074117)) (node (lf 96114251522628260181950494) (lf 16107044908) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862875) (lf 1144034160575987770) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204243271870) (lf 855785093397463048) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1302559) (lf 131948912115723) (lf 936857586492899398) (lf 1302559)) (node (lf 57729259987013) (lf 139652204838996) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643271) (lf 1008922871206674504) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260711) (lf 8560027917512914272268) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 7674755343157132083220) (lf 11074084997)) (node (lf 26941055082509) (lf 12214255644) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 981901273039798316) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 61030076833839) (lf 9371999948313946046548) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302667) (lf 10201653272) (lf 792723705108496420) (lf 1302667)) (node (lf 65425170161703) (lf 139646433034268) (lf 65425170161703) (lf 65425170161703)) (node (lf 2039961) (lf 9371927874227233570870) (lf 2039961) (lf 2039961)) (node (lf 135255098540210) (lf 6493920521460625080328) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10256524826167014998022) (lf 9328656428) (lf 882806693175001126) (lf 10256524826167014998022)) (node (lf 5033746499) (lf 524346) (lf 5033746499) (lf 5033746499)) (node (lf 193520556802128) (lf 112155286896704) (lf 193520556802128) (lf 193520556802128)) (node (lf 3547567) (lf 8560172030501967134728) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 1035951068658057312) (lf 8560226103384309628990) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 131956697071716) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266394278) (lf 1053965465221333064) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359031) (lf 7453367388276404027404) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3441003) (lf 828752501456273430) (lf 1368199)) (node (lf 7449600047) (lf 4295327772) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1117015860944044076) (lf 1728595) (lf 1728595)) (node (lf 131407411994799) (lf 9150666044325327929434) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5436219409) (lf 4295196679) (lf 1044928582776586282) (lf 5436219409)) (node (lf 105015642742935) (lf 1035947767908483100) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357895706) (lf 123151745286202) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089207) (lf 7231817306008113594376) (lf 2089207) (lf 2089207))) (node (node (lf 101715631349911) (lf 1008906381149601846) (lf 7010555475006696325162) (lf 101715631349911)) (node (lf 55530505183301) (lf 15033172032) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 1026937269984591936) (lf 15369789603) (lf 15369789603)) (node (lf 3244303) (lf 6493920523659648335884) (lf 3244303) (lf 3244303))) (node (node (lf 11208532131) (lf 1144046255204073483) (lf 8560289158177139441734) (lf 11208532131)) (node (lf 44535388921869) (lf 954863182198259756) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205487820872) (lf 1144046255204073544) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473729) (lf 855771900063236116) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 7674593213570546450452) (lf 1106053)) (node (lf 10847144912192639614982) (lf 1116976278525018136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6376005711) (lf 112155286831148) (lf 6376005711) (lf 6376005711)) (node (lf 109412288176133265261412394) (lf 9371954907919625748556) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1155211) (lf 3449251) (lf 7305766419586253045782) (lf 1155211)) (node (lf 16107577518) (lf 116553870163996) (lf 16107577518) (lf 16107577518)) (node (lf 12544308434414017740820) (lf 1026920777309962294) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13577312604388730732592) (lf 936830094205911060) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094675) (lf 524299) (lf 936856485370658884) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 1144050653250650140) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241755165) (lf 981901273039798330) (lf 6241755165) (lf 6241755165)) (node (lf 1711434936395595868) (lf 8560027915313891016712) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 85232590957989897410068490) (lf 116557292929096) (lf 8781695110963702595632) (lf 85232590957989897410068490)) (node (lf 1630279) (lf 126457528238156) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1117024657037197376) (lf 1892455) (lf 1892455)) (node (lf 3293467) (lf 765699906978791436) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3391835) (lf 1071957876316946452) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1008889885857742872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 128649974579244) (lf 16040714439) (lf 16040714439)) (node (lf 7584194661) (lf 9150593983432754987092) (lf 7584194661) (lf 7584194661))) (node (node (lf 253963) (lf 3441023) (lf 7010528444612839030810) (lf 253963)) (node (lf 1466533) (lf 131948912050204) (lf 1466533) (lf 1466533)) (node (lf 2023575) (lf 954863182198407222) (lf 2023575) (lf 2023575)) (node (lf 1007715) (lf 1044942873944719428) (lf 1007715) (lf 1007715))) (node (node (lf 10182981046450943836164) (lf 15436177510) (lf 8560054952304818077732) (lf 10182981046450943836164)) (node (lf 139650796011694) (lf 12214337590) (lf 139650796011694) (lf 139650796011694)) (node (lf 140202833862815) (lf 1053967664244621370) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162371) (lf 936849886690279432) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 954875280517398604) (lf 936859785516154954) (lf 4228112407)) (node (lf 57729259986953) (lf 128657491050586) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777063) (lf 1080980466318344264) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195179) (lf 7453250294686092181516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3391845) (lf 828747003898052630) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 13690830876) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 132505178595533) (lf 1080980466318344236) (lf 132505178595533) (lf 132505178595533)) (node (lf 110621361578709332299202606) (lf 8634085152666482901082) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433735) (lf 981868290710913048) (lf 1044925284241702948) (lf 1433735)) (node (lf 11437512780695877238806) (lf 1053954470104891420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711950489) (lf 9150611981338590085174) (lf 16711950489) (lf 16711950489)) (node (lf 2023543) (lf 7453151213295266594824) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 123151745122315) (lf 999900283486847014) (lf 10268893331)) (node (lf 15235326147) (lf 14630469690) (lf 15235326147) (lf 15235326147)) (node (lf 15101206689) (lf 125351037042752) (lf 15101206689) (lf 15101206689)) (node (lf 3227913) (lf 8560181037701221892104) (lf 3227913) (lf 3227913))) (node (node (lf 1008894837821472912) (lf 1144037459715145824) (lf 8560181070686570725444) (lf 1008894837821472912)) (node (lf 120410416455883) (lf 131956831289446) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870067985174806694) (lf 1035953265466703944) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 828744804740546580) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852274697) (lf 3244399) (lf 7010510428015306260502) (lf 40133852274697)) (node (lf 16040468655) (lf 119852807585820) (lf 16040468655) (lf 16040468655)) (node (lf 6107586627) (lf 1080989262411497516) (lf 6107586627) (lf 6107586627)) (node (lf 140203773452463) (lf 9150666047623862812768) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940557) (lf 116557561364508) (lf 891809493980594224) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 1144034160575987740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 136347495432250) (lf 122610245001371) (lf 122610245001371)) (node (lf 2023607) (lf 747685508200841224) (lf 2023607) (lf 2023607))) (node (node (lf 12416393367) (lf 9328721978) (lf 936849888971980842) (lf 12416393367)) (node (lf 55530505150469) (lf 16107044928) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772442819) (lf 1008926169741606976) (lf 15772442819) (lf 15772442819)) (node (lf 3178773) (lf 7305577262904345001996) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 10201022488) (lf 8781695128555888640080) (lf 11476983971)) (node (lf 100344827939109294114947140) (lf 1035927976698888236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404901) (lf 8412670172889455689804) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195205) (lf 936836693356052500) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 6493992585651732906004) (lf 155653)) (node (lf 8338730055520019054755) (lf 119856968712216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 4832313388) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621465828) (lf 9371900864724097204300) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9740205143287027277830) (lf 3408241) (lf 828759098526138390) (lf 9740205143287027277830)) (node (lf 16040452263) (lf 100059450884124) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 1080992560946429996) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762097385646) (lf 8855491124144743727206) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14027071633) (lf 136348502523932) (lf 108864000491590) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 1080989262411497500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410617757850) (lf 125351037042746) (lf 120410617757850) (lf 120410617757850)) (node (lf 206716307144808) (lf 882793497022201864) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 101715631349897) (lf 131948912001035) (lf 8560226092389193351210) (lf 101715631349897)) (node (lf 125908377182403) (lf 14630469704) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280644) (lf 1144034160575987776) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 8781316788803793485836) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3244369) (lf 7305676346494193844244) (lf 1204359)) (node (lf 127005875364007) (lf 83567179153432) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989319) (lf 126450682822700) (lf 6375989319) (lf 6375989319)) (node (lf 131407411765419) (lf 8855473095452583051340) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 42334217805837) (lf 3219847) (lf 738678310154043418) (lf 42334217805837)) (node (lf 1466419) (lf 128649974464540) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 100060390490166) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507124957392) (lf 12349341819) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14161207443) (lf 1138760) (lf 936857584882286662) (lf 14161207443)) (node (lf 69823350956091) (lf 13690830892) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701903) (lf 1144030862041055290) (lf 69825498701903) (lf 69825498701903)) (node (lf 14093884496544902398014) (lf 8560036922513145774088) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 119857170497674) (lf 123154362794056) (lf 1071961177267748926) (lf 119857170497674)) (node (lf 12027736542807803314182) (lf 119860995244116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 56631493189671) (lf 1026932871938015304) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522845) (lf 891800696545394700) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 7453367392674450538516) (lf 2483134469)) (node (lf 128654337392778) (lf 9150566928849641881624) (lf 128654337392778) (lf 128654337392778)) (node (lf 62127843418185) (lf 981896874993221676) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315497005) (lf 9371972926716181774420) (lf 7315497005) (lf 7315497005))) (node (node (lf 647215) (lf 1105931) (lf 909828290133966874) (lf 647215)) (node (lf 12416491669) (lf 119852807815196) (lf 12416491669) (lf 12416491669)) (node (lf 16577519767) (lf 1053942375476953142) (lf 16577519767) (lf 16577519767)) (node (lf 111830139851395718072385586) (lf 6493884492663606050824) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108257235077) (lf 16643981323) (lf 891813892295540772) (lf 117108257235077)) (node (lf 175926223028272) (lf 123157516910646) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587295) (lf 1144040757645852730) (lf 17114587295) (lf 17114587295)) (node (lf 3260675) (lf 7305766411889671651336) (lf 3260675) (lf 3260675))) (node (node (lf 12819112095) (lf 1008922874092453972) (lf 1071984267011932264) (lf 12819112095)) (node (lf 12101532530700077023300) (lf 126458870415456) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407143526567) (lf 1035947767908483144) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391789) (lf 855785093665898508) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3457383) (lf 101165808402454) (lf 1105927)) (node (lf 4228259887) (lf 15435874332) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 1035947767908483116) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192090799) (lf 9150612001129799385178) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7600842271574581133446) (lf 1116976279532273688) (lf 891803996422455334) (lf 7600842271574581133446)) (node (lf 135802505339063) (lf 1026937269984591900) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133398212635) (lf 9150666024534118629430) (lf 51133398212635) (lf 51133398212635)) (node (lf 8523800631) (lf 720658412878348296) (lf 8523800631) (lf 8523800631))) (node (node (lf 6715326495144419672198) (lf 128651921014828) (lf 7674728331454972461094) (lf 6715326495144419672198)) (node (lf 15235375299) (lf 16107044922) (lf 15235375299) (lf 15235375299)) (node (lf 6778806339) (lf 954875276826345536) (lf 6778806339) (lf 6778806339)) (node (lf 3195149) (lf 8781695088973470040072) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 1080990363735162982) (lf 8560289157077627813956) (lf 1335331)) (node (lf 8043708269824413548682) (lf 139653681234026) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642343) (lf 1080990361923141704) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244351) (lf 720660612706942996) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 7674584206371291693076) (lf 155659)) (node (lf 15369281699) (lf 128653061865496) (lf 15369281699) (lf 15369281699)) (node (lf 936861435992506508) (lf 125351036928044) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136355549880548) (lf 8634058123372137234508) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 83572078723204) (lf 3391859) (lf 891813891356016662) (lf 83572078723204)) (node (lf 62126769446957) (lf 981884780365135900) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 1144050653250650156) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913457) (lf 9150666053121420951658) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675923) (lf 12214919222) (lf 127555698163816) (lf 1543675923)) (node (lf 136351858475160) (lf 1080990361923141660) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241869901) (lf 136347495497786) (lf 6241869901) (lf 6241869901)) (node (lf 136905708339384) (lf 999887087334047752) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6789122479188201341064) (lf 112159514787904) (lf 891813893100847152) (lf 6789122479188201341064)) (node (lf 125908377182341) (lf 15704342600) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 1080989262411497536) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326231) (lf 6493929530858903093260) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3375445) (lf 7674638249566820237332) (lf 1335435)) (node (lf 1035927981531652230) (lf 1080947480969297944) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448519) (lf 139646432968748) (lf 14027448519) (lf 14027448519)) (node (lf 130857655943338) (lf 9372026965513663807564) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 79174300680324) (lf 3441021) (lf 882793498230161434) (lf 79174300680324)) (node (lf 1466531) (lf 4832362524) (lf 1466531) (lf 1466531)) (node (lf 1728711) (lf 1008906378532094006) (lf 1728711) (lf 1728711)) (node (lf 132506722107568) (lf 855775196517744678) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1220629) (lf 14630871130) (lf 1044946174962630730) (lf 1220629)) (node (lf 69823350956079) (lf 15301640236) (lf 69823350956079) (lf 69823350956079)) (node (lf 12913288357932668928030) (lf 1053962166686400570) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 140204310257855) (lf 8781415865796572561416) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1279072873654468620) (lf 126453166161992) (lf 1044942878038360132) (lf 1279072873654468620)) (node (lf 15503843527) (lf 128657088397396) (lf 15503843527) (lf 15503843527)) (node (lf 108203214782563847118798918) (lf 1117004865827602504) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 1044923083876270092) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 7674737328758622568468) (lf 4630814725)) (node (lf 59926672416811) (lf 9150620972045170425880) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750363153) (lf 1080976068271767596) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856929871) (lf 9371981933915436531796) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302673) (lf 119855827861515) (lf 8560199061995336056858) (lf 1302673)) (node (lf 34638307680295) (lf 128649974579228) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745049) (lf 9371900852629469298742) (lf 1745049) (lf 1745049)) (node (lf 1859795) (lf 720657313366704136) (lf 1859795) (lf 1859795))) (node (node (lf 30238247673875) (lf 17046683659) (lf 7453250308979743342630) (lf 30238247673875)) (node (lf 1597507) (lf 131953610063926) (lf 1597507) (lf 1597507)) (node (lf 193520556818524) (lf 1117024657037197370) (lf 193520556818524) (lf 193520556818524)) (node (lf 3449251) (lf 7305793433487435923464) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 1008926172627337306) (lf 7674737351848366751806) (lf 14966579355)) (node (lf 58829979623499) (lf 139653010145376) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143297191) (lf 1144034160575987784) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211569) (lf 936849886958714892) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3342697) (lf 1044923084547358742) (lf 581639)) (node (lf 7449468971) (lf 17046683676) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906966672) (lf 1026943867054456876) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203907735759) (lf 8855491117547673960538) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5435957261) (lf 1138716) (lf 101166479573034) (lf 5435957261)) (node (lf 105015642841255) (lf 1117009263874179100) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033349713947) (lf 112155286831162) (lf 50033349713947) (lf 50033349713947)) (node (lf 2040055) (lf 8559964864919107715080) (lf 2040055) (lf 2040055))) (node (node (lf 153933305774088) (lf 136348770959404) (lf 8560289140584953397286) (lf 153933305774088)) (node (lf 46734412128323) (lf 13690830912) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504023779) (lf 1144026463994478656) (lf 15504023779) (lf 15504023779)) (node (lf 3326221) (lf 6051198665889813790732) (lf 3326221) (lf 3326221))) (node (node (lf 3422871587) (lf 1117021359777448042) (lf 8781560015069509140550) (lf 3422871587)) (node (lf 8634058124478159274122) (lf 100059450884140) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129454227529) (lf 1117021358502264904) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375425) (lf 765699907515662356) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3260747) (lf 7010510426915794632724) (lf 548883)) (node (lf 56628540137507) (lf 83566776385560) (lf 56628540137507) (lf 56628540137507)) (node (lf 1695823) (lf 136347495383084) (lf 1695823) (lf 1695823)) (node (lf 61030076604459) (lf 8412724216084984234060) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 221195) (lf 3375481) (lf 1044936278686892054) (lf 221195)) (node (lf 91882494649641645491191824) (lf 4295442460) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 46734814781461) (lf 954863182198292534) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312605488510992464) (lf 87970058035208) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5570224147) (lf 475147) (lf 909831589071503422) (lf 5570224147)) (node (lf 11585104751532957909034) (lf 1117021358502264860) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321693) (lf 1026932871938015290) (lf 6510321693) (lf 6510321693)) (node (lf 1007675) (lf 6272631650169745866760) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707987) (lf 136348770959424) (lf 8560172052492199690288) (lf 50031738707987)) (node (lf 1026937276495052932) (lf 116561923440716) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1044961022799544484) (lf 1080990361923141696) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3195163) (lf 8559982881516640485388) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3490133) (lf 909828289731313684) (lf 1597603)) (node (lf 58827831894059) (lf 1026904284635594776) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 123151745351724) (lf 14966972619) (lf 14966972619)) (node (lf 7315742821) (lf 8855419056655101018196) (lf 7315742821) (lf 7315742821))) (node (node (lf 139275) (lf 3359103) (lf 828752501724708890) (lf 139275)) (node (lf 1515699) (lf 123151745286172) (lf 1515699) (lf 1515699)) (node (lf 1826967) (lf 1116992771199598646) (lf 1826967) (lf 1826967)) (node (lf 974947) (lf 114361558327376) (lf 974947) (lf 974947))) (node (node (lf 10182728842672787832836) (lf 15301959780) (lf 828753601907441700) (lf 10182728842672787832836)) (node (lf 140200551833775) (lf 16643981356) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321423) (lf 1035951066443415610) (lf 15101321423) (lf 15101321423)) (node (lf 140204243140798) (lf 882806691161735176) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2080595991) (lf 136348770959432) (lf 999907981276201030) (lf 2080595991)) (node (lf 40136939708425) (lf 123159932829786) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643239) (lf 1026937269984591944) (lf 128108608643239) (lf 128108608643239)) (node (lf 3309863) (lf 828753600296828940) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 8191291198819703324692) (lf 13221568645)) (node (lf 59926672416781) (lf 475164) (lf 59926672416781) (lf 59926672416781)) (node (lf 101553901350691461298487312) (lf 1026937269984591916) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826438324303) (lf 9150666041026793046100) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433739) (lf 10201686040) (lf 855774099891798052) (lf 1433739)) (node (lf 65424633159703) (lf 954875276826345500) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950549) (lf 8412724203990356328502) (lf 16711950549) (lf 16711950549)) (node (lf 991349) (lf 828743704423596040) (lf 991349) (lf 991349))) (node (node (lf 10256632912558071889926) (lf 9328721964) (lf 891813892429758502) (lf 10256632912558071889926)) (node (lf 13356277955) (lf 589882) (lf 13356277955) (lf 13356277955)) (node (lf 15101321425) (lf 116553870278720) (lf 15101321425) (lf 15101321425)) (node (lf 3383707) (lf 8781532959386884407304) (lf 3383707) (lf 3383707))) (node (node (lf 123705863954585) (lf 1053965467167572064) (lf 8781695118660283990078) (lf 123705863954585)) (node (lf 99740291233317385855918090) (lf 136354743648356) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8781695141208057757862) (lf 1080987063388209224) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408183) (lf 7453376395475658784780) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 3457387) (lf 7010501420816051503126) (lf 1630343)) (node (lf 11879702699) (lf 4832198684) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1144037459110920236) (lf 6107603027) (lf 6107603027)) (node (lf 140203773485263) (lf 9372026973210245202010) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9731940489) (lf 9328656412) (lf 101166882226224) (lf 9731940489)) (node (lf 135802505322663) (lf 1053962166686400540) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584816600607743361050) (lf 125351036977210) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783927) (lf 7674539163777948139528) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805780631) (lf 1080963973643681803) (lf 8560081977201117233194) (lf 10805780631)) (node (lf 55531042054213) (lf 15301640256) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772475619) (lf 1053958868151468096) (lf 15772475619) (lf 15772475619)) (node (lf 3260687) (lf 828743704692031500) (lf 3260687) (lf 3260687))) (node (node (lf 11476967587) (lf 10200776728) (lf 8781650087062056714310) (lf 11476967587)) (node (lf 59928551710789) (lf 981884780365135916) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040712) (lf 1144050653250650184) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506497) (lf 882793497827508244) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 8781397857995132813332) (lf 1138821)) (node (lf 10847144912193109417990) (lf 819738698957897752) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449747535) (lf 116553870213164) (lf 7449747535) (lf 7449747535)) (node (lf 109412288167125515646877738) (lf 8634103159368411021388) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1269899) (lf 3473785) (lf 8560145016600784257046) (lf 1269899)) (node (lf 131953275027600) (lf 119852807700508) (lf 131953275027600) (lf 131953275027600)) (node (lf 102762974726246480931749908) (lf 1035927976698921014) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074449) (lf 936830094608564244) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 1138752) (lf 999906880153960516) (lf 12013707411)) (node (lf 1564735) (lf 12214255660) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1008922871206674490) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 6272640657369000624136) (lf 2089087) (lf 2089087))) (node (node (lf 120407194820755) (lf 116553870278667) (lf 882809992917844030) (lf 120407194820755)) (node (lf 56629748359235) (lf 128656551526476) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029942616135) (lf 1144050653250650176) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375389) (lf 792721504743063564) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 7231979442191768993812) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 1116976278525247512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 131948912115756) (lf 16040845519) (lf 16040845519)) (node (lf 7584194637) (lf 9371954912317672259668) (lf 7584194637) (lf 7584194637))) (node (node (lf 385035) (lf 3473791) (lf 7453250302382673575962) (lf 385035)) (node (lf 1466517) (lf 136347495432220) (lf 1466517) (lf 1466517)) (node (lf 14967005383) (lf 981884780365283382) (lf 14967005383) (lf 14967005383)) (node (lf 1007699) (lf 5460866824533992112136) (lf 1007699) (lf 1007699))) (node (node (lf 10268876947) (lf 15704612970) (lf 828759099465662500) (lf 10268876947)) (node (lf 139650796011678) (lf 12214403126) (lf 139650796011678) (lf 139650796011678)) (node (lf 14967070927) (lf 1080989262411497530) (lf 14967070927) (lf 14967070927)) (node (lf 3187075) (lf 999900281473581064) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 981896878281670732) (lf 1044946176573243466) (lf 6375596055)) (node (lf 57729796874309) (lf 131956025983066) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805324288199) (lf 1117009263874179144) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244331) (lf 8560054939110678544396) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3424613) (lf 738678309885607958) (lf 11074183301)) (node (lf 11068532859376786243596) (lf 14227767324) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 132506252353743) (lf 1117009263874179116) (lf 132506252353743) (lf 132506252353743)) (node (lf 110621361574202983892762670) (lf 8855446081551400173658) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695879) (lf 1008889888475185176) (lf 765703206855852070) (lf 1695879)) (node (lf 101717107957927) (lf 1080976068271767580) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354475966616) (lf 9371972910223507357750) (lf 136354475966616) (lf 136354475966616)) (node (lf 8523817079) (lf 7674512142180183867400) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615985504407) (lf 125353386082348) (lf 1044936279760633894) (lf 100615985504407)) (node (lf 13624729795) (lf 15033172026) (lf 13624729795) (lf 13624729795)) (node (lf 123709957996704) (lf 126450682888256) (lf 123709957996704) (lf 123709957996704)) (node (lf 3260681) (lf 7674755336560062316552) (lf 3260681) (lf 3260681))) (node (node (lf 123156108132504) (lf 1035953267681312868) (lf 8560199085085080240196) (lf 123156108132504)) (node (lf 120410282221763) (lf 136354877866086) (lf 120410282221763) (lf 120410282221763)) (node (lf 1908841) (lf 1053967664244621384) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 7231799298206673846292) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9739988966106397196292) (lf 3260783) (lf 8560036930209727168534) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 125351036813340) (lf 11745452199) (lf 11745452199)) (node (lf 12470404363979179180050) (lf 1117018059967332396) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 9372026984762366017742) (lf 8855491123045232099428) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805715081) (lf 119856096296988) (lf 936845490254381104) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 1026943867054456860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 112155286896698) (lf 120410684874907) (lf 120410684874907)) (node (lf 2039929) (lf 765699906710355976) (lf 2039929) (lf 2039929))) (node (node (lf 10805780629) (lf 125351036928011) (lf 1044936280029069354) (lf 10805780629)) (node (lf 55531042021381) (lf 16643981376) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442787) (lf 1026940568519524416) (lf 15772442787) (lf 15772442787)) (node (lf 3195157) (lf 7453151215494289850380) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 10201071640) (lf 8781695136252470034526) (lf 12013854883)) (node (lf 100344827939109294114947084) (lf 1080963973643681836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835916005) (lf 8486457149184428113996) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227973) (lf 999887088139354132) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 828752501322055700) (lf 286725)) (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 112155286781996) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957033582820) (lf 8265123241897275113548) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 684626317392527492) (lf 3457393) (lf 7305703369191469744150) (lf 684626317392527492)) (node (lf 16040583343) (lf 100059853537308) (lf 16040583343) (lf 16040583343)) (node (lf 1794259) (lf 1117021358502264876) (lf 1794259) (lf 1794259)) (node (lf 9372022478413690945710) (lf 9150639029324633423974) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14027202705) (lf 136348770959388) (lf 111063023747146) (lf 14027202705)) (node (lf 12416639129) (lf 1117018059967332380) (lf 12416639129) (lf 12416639129)) (node (lf 999919527894007962) (lf 126450682888250) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16712130793) (lf 891800696276959240) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805780617) (lf 131950724382778) (lf 8781695107665167712298) (lf 10805780617)) (node (lf 125908377247941) (lf 15033172040) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280612) (lf 1026943867054456896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 720658413146783756) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3293521) (lf 828759098391920660) (lf 1335431)) (node (lf 819750800901554310) (lf 83567716024344) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 128649974513708) (lf 7449731143) (lf 7449731143)) (node (lf 129207851638955) (lf 8855491109851092566092) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 765699907918315546) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 131948912001052) (lf 3959873587) (lf 3959873587)) (node (lf 14295802005) (lf 918834384642506806) (lf 14295802005) (lf 14295802005)) (node (lf 132507124957360) (lf 114359947665488) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 12013756563) (lf 14228185172) (lf 999907979665588294) (lf 12013756563)) (node (lf 35738356211759) (lf 14227767340) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701855) (lf 1008926169741606970) (lf 69825498701855) (lf 69825498701855)) (node (lf 14093884496544365527102) (lf 6494019600652427411464) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 981871590588432522) (lf 123154631229512) (lf 891820490707484740) (lf 981871590588432522)) (node (lf 12027736546106405347334) (lf 123159530176596) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 65428391780423) (lf 1035940071326974024) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391779) (lf 909815095054909452) (lf 3391779) (lf 3391779)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 7674728321559367811092) (lf 4630618117)) (node (lf 1053937981793255562) (lf 8855464059666025971736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192781) (lf 1008918473160097836) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 8634112170965712289876) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 100064618266635) (lf 936849887898239002) (lf 81605370723245044590002182)) (node (lf 1351829) (lf 123151745351708) (lf 1351829) (lf 1351829)) (node (lf 1108007568218308758) (lf 1080963973643829302) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2023651) (lf 828739306377019400) (lf 2023651) (lf 2023651))) (node (node (lf 14295441557) (lf 16644137080) (lf 936849888569327652) (lf 14295441557)) (node (lf 21475369022) (lf 125356540198966) (lf 21475369022) (lf 21475369022)) (node (lf 9371954918371161129118) (lf 1080992560946430010) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3318163) (lf 7674701293364533772296) (lf 3318163) (lf 3318163))) (node (node (lf 14966595743) (lf 1035944471588290644) (lf 7305793463174249873470) (lf 14966595743)) (node (lf 12101532530700077006856) (lf 128657893703776) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 127008828350631) (lf 1053962166686400584) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457325) (lf 882806691430170636) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3178857) (lf 882793497961725974) (lf 73735)) (node (lf 7449485359) (lf 15704342556) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670284) (lf 1080983764853276716) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203907735783) (lf 8634112174264247173210) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187857) (lf 1143997877296545816) (lf 936839992696242214) (lf 1187857)) (node (lf 101717107859607) (lf 1035944469373550620) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905995) (lf 9372026953419035902006) (lf 52232909905995) (lf 52232909905995)) (node (lf 7986798647) (lf 828744803935240200) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 128652189450284) (lf 8560172046994641551398) (lf 1253401)) (node (lf 1613893) (lf 16643981370) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 981896874993221696) (lf 7181492323) (lf 7181492323)) (node (lf 3244301) (lf 5534689831825006821388) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 1117019160485757030) (lf 8781695121958818873412) (lf 2617548835)) (node (lf 8634004080183119200394) (lf 136355548954736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129454243913) (lf 1117019159478976584) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277119) (lf 828747003763834900) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3162443) (lf 6272640663966070390804) (lf 286731)) (node (lf 15369281669) (lf 131951596797976) (lf 15369281669) (lf 15369281669)) (node (lf 114362968260748) (lf 126450682773548) (lf 114362968260748) (lf 114362968260748)) (node (lf 1925227) (lf 8855419052257054507084) (lf 1925227) (lf 1925227))) (node (node (lf 83572548509830) (lf 3424627) (lf 909828289865531414) (lf 83572548509830)) (node (lf 62126769446929) (lf 1008906378532012060) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569875) (lf 100059853570102) (lf 14698569875) (lf 14698569875)) (node (lf 62129856716849) (lf 9372063010803357253738) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 12214255627) (lf 130854233047150) (lf 1812111379)) (node (lf 34638576115739) (lf 1117019159478976540) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869853) (lf 139646433034298) (lf 6241869853) (lf 6241869853)) (node (lf 1040507) (lf 1044923083607834632) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 119856096297024) (lf 936849889374634032) (lf 1269787)) (node (lf 1026937276964839618) (lf 16107044936) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108474179749) (lf 1117018059967332416) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424537) (lf 828744804203675660) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3391829) (lf 855785094202769428) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1143997876692008984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 112155286896684) (lf 14966989007) (lf 14966989007)) (node (lf 129207784521898) (lf 8265123246295321624660) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 918813498284261508) (lf 3473789) (lf 891800697484918810) (lf 918813498284261508)) (node (lf 1466515) (lf 112155286831132) (lf 1466515) (lf 1466515)) (node (lf 1728663) (lf 1026920777310011446) (lf 1728663) (lf 1728663)) (node (lf 974965) (lf 855780694075883568) (lf 974965) (lf 974965))) (node (node (lf 46731190509587) (lf 15033491552) (lf 1044949473497514064) (lf 46731190509587)) (node (lf 69823350956063) (lf 15435874348) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357382577569822) (lf 1080983764853276730) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 140203773386943) (lf 828759097586614280) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10478164980977407000588) (lf 128652189450312) (lf 1071964475802632260) (lf 10478164980977407000588)) (node (lf 1035941177349128326) (lf 131955623329876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118798886) (lf 1144026463994478664) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211559) (lf 828752500785184780) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 8191246162823429537812) (lf 9463472261)) (node (lf 24741897609229) (lf 9150666008041444212760) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843385361) (lf 1117004865827602476) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574823) (lf 8855491114249139077204) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433745) (lf 126452897726475) (lf 8560226083593100328986) (lf 1433745)) (node (lf 34638307680279) (lf 131948912115740) (lf 34638307680279) (lf 34638307680279)) (node (lf 2040033) (lf 8265123229802647207990) (lf 2040033) (lf 2040033)) (node (lf 1859763) (lf 6051198663690790535176) (lf 1859763) (lf 1859763))) (node (node (lf 30238650343447) (lf 17046790270) (lf 828759099599880230) (lf 30238650343447)) (node (lf 4765294659) (lf 136351656640566) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457348688) (lf 1144046255204073530) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3482023) (lf 7674728314962298044424) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 1117012563684425818) (lf 8560181067388035842110) (lf 12819095703)) (node (lf 58829979639883) (lf 126459138850916) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805189808295) (lf 1026943867054456904) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244337) (lf 1044936278015803404) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3359083) (lf 6272631657866327261206) (lf 1122439)) (node (lf 4228243495) (lf 100059182366748) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670224) (lf 1053965465221333036) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203907735727) (lf 9150639022727563657306) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288473609) (lf 100059182235655) (lf 855777398426681386) (lf 3288473609)) (node (lf 105015642841239) (lf 1144030862041055260) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357961290) (lf 116553870213178) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130743) (lf 720660611901636616) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893333) (lf 139646432804875) (lf 8781650069469870669862) (lf 10268893333)) (node (lf 55530505150531) (lf 14227767360) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772459235) (lf 981901273039798336) (lf 15772459235) (lf 15772459235)) (node (lf 3162383) (lf 6124985642184786214924) (lf 3162383) (lf 3162383))) (node (node (lf 6644097059) (lf 1144042956669141003) (lf 8191291226307494019142) (lf 6644097059)) (node (lf 1679437) (lf 100059853537324) (lf 1679437) (lf 1679437)) (node (lf 66527500738633) (lf 1144042956669141064) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408193) (lf 792721505279934484) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3293515) (lf 7231871355800711905300) (lf 548899)) (node (lf 10846928735012479320070) (lf 1026904284635430936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465227) (lf 139646432919596) (lf 5436465227) (lf 5436465227)) (node (lf 109412288176133265261609034) (lf 8634085144969901506636) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 352267) (lf 3408249) (lf 1071957876451164182) (lf 352267)) (node (lf 11216124835161333678096) (lf 4832313372) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12544308438262509879364) (lf 981884780365168694) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13577312605488510992432) (lf 666609718516678668) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5570256915) (lf 1138746) (lf 1044939577892864062) (lf 5570256915)) (node (lf 11585104751532957909018) (lf 1117024657037197340) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820749) (lf 1053954470104891450) (lf 6241820749) (lf 6241820749)) (node (lf 1007725) (lf 6493992579054663139336) (lf 1007725) (lf 1007725))) (node (node (lf 85231410240267290920763402) (lf 112159514787912) (lf 7453376415266868084784) (lf 85231410240267290920763402)) (node (lf 8412670172895966150788) (lf 123158993305676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909249589412) (lf 1144040757645852736) (lf 125909249589412) (lf 125909249589412)) (node (lf 3244315) (lf 738678309214519308) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 936849887495585812) (lf 7158066364012550996100)) (node (lf 58827831861283) (lf 1116976278525181976) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 125351037042732) (lf 16040714443) (lf 16040714443)) (node (lf 7315742797) (lf 9150566961834990714964) (lf 7315742797) (lf 7315742797))) (node (node (lf 253969) (lf 3383707) (lf 828753601236353050) (lf 253969)) (node (lf 12416606373) (lf 125351036977180) (lf 12416606373) (lf 12416606373)) (node (lf 2023623) (lf 1144014369366474806) (lf 2023623) (lf 2023623)) (node (lf 974931) (lf 891817187676307518) (lf 974931) (lf 974931))) (node (node (lf 83418980732527781374738436) (lf 15436144742) (lf 828755800930730020) (lf 83418980732527781374738436)) (node (lf 140200551833759) (lf 17046683692) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114603743) (lf 1117015860944044090) (lf 17114603743) (lf 17114603743)) (node (lf 140203706269886) (lf 891813890416492552) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4228112411) (lf 139647037456456) (lf 1044943977549987910) (lf 4228112411)) (node (lf 57729796874311) (lf 125358956118106) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726957799) (lf 1035944469373550664) (lf 135805726957799) (lf 135805726957799)) (node (lf 3326247) (lf 828755799320117260) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 8560226080294565445652) (lf 10000375941)) (node (lf 11068532859376786292772) (lf 524316) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 101553901350691461298454544) (lf 1035944469373550636) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 110620845065368920025317422) (lf 9372026969911710318676) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 83572212203544) (lf 891802896910827556) (lf 1695883)) (node (lf 11437512784544503578662) (lf 981896874993221660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101239449) (lf 9371954895824997842998) (lf 15101239449) (lf 15101239449)) (node (lf 958565) (lf 7231790284410349322248) (lf 958565) (lf 958565))) (node (node (lf 10256632915856673923078) (lf 116557292929068) (lf 909828290939273254) (lf 10256632915856673923078)) (node (lf 13624713411) (lf 13690830906) (lf 13624713411) (lf 13624713411)) (node (lf 15101321377) (lf 119852807815232) (lf 15101321377) (lf 15101321377)) (node (lf 3178761) (lf 7453376393276635529224) (lf 3178761) (lf 3178761))) (node (node (lf 123705863905425) (lf 1117015861950873696) (lf 7674737355146901635140) (lf 123705863905425)) (node (lf 99740291233317385788735498) (lf 139653278580836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076843046387410583718) (lf 1117015860944044104) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522871) (lf 8560199054298754662412) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3506539) (lf 7305649325995941199894) (lf 1122313)) (node (lf 11879702695) (lf 112155286667292) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 1035953265466703916) (lf 5704933443) (lf 5704933443)) (node (lf 140203773485231) (lf 8634103170363527299168) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805715085) (lf 9328721948) (lf 855780696961564720) (lf 10805715085)) (node (lf 135802505322647) (lf 1080983764853276700) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 126450682822714) (lf 122610245066955) (lf 122610245066955)) (node (lf 2023655) (lf 8559982879317617229832) (lf 2023655) (lf 2023655))) (node (node (lf 101715094462601) (lf 1116992772475125814) (lf 882806693443436586) (lf 101715094462601)) (node (lf 46734143692805) (lf 15435874368) (lf 46734143692805) (lf 46734143692805)) (node (lf 15504007363) (lf 1117009263874179136) (lf 15504007363) (lf 15504007363)) (node (lf 3293455) (lf 7010429357724455305228) (lf 3293455) (lf 3293455))) (node (node (lf 12013838499) (lf 10200907800) (lf 8191291228506517274698) (lf 12013838499)) (node (lf 42336231399437) (lf 1008906378532012076) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196226605860044872) (lf 8043735291414593568844) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522881) (lf 891800697082265620) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 6494019607249497178132) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 819738699360550936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 119852807749676) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176132714901618730) (lf 8855464088253328293964) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1400971) (lf 3506553) (lf 7674728322658879438870) (lf 1400971)) (node (lf 131953275027600) (lf 123151745237020) (lf 131953275027600) (lf 131953275027600)) (node (lf 12544308438262509764628) (lf 1080963973643714614) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192074417) (lf 96767761621040) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 589831) (lf 1044942876427747396) (lf 14161191059)) (node (lf 35738356244535) (lf 475180) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034767) (lf 1035944469373550650) (lf 53332690034767) (lf 53332690034767)) (node (lf 69826438225983) (lf 828753600028393480) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86871821664394) (lf 116557561364552) (lf 891817192172601406) (lf 86871821664394)) (node (lf 56630151028807) (lf 131955086458956) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029942616103) (lf 954875276826345544) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391773) (lf 101165808320524) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 7305766418486741418004) (lf 2483101701)) (node (lf 95668988559498) (lf 1143997876692123672) (lf 95668988559498) (lf 95668988559498)) (node (lf 1712209) (lf 136347495497772) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 8634103163766457532500) (lf 7584194605) (lf 7584194605))) (node (node (lf 647179) (lf 3506559) (lf 8560054946807259938842) (lf 647179)) (node (lf 12013838485) (lf 139646432968732) (lf 12013838485) (lf 12013838485)) (node (lf 14161600663) (lf 1008906378532159542) (lf 14161600663) (lf 14161600663)) (node (lf 811091) (lf 720652915320127496) (lf 811091) (lf 811091))) (node (node (lf 117108257235091) (lf 16107233392) (lf 7010555471708161441828) (lf 117108257235091)) (node (lf 139650795946142) (lf 112162400469046) (lf 139650795946142) (lf 139650795946142)) (node (lf 17114587355) (lf 1117018059967332410) (lf 17114587355) (lf 17114587355)) (node (lf 3195139) (lf 1044936277747367944) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 1026932874555457612) (lf 999913478834339920) (lf 6375858207)) (node (lf 44535120437257) (lf 136354072559706) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288167) (lf 1144030862041055304) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260715) (lf 828759097855049740) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3457381) (lf 747685509140365334) (lf 13221666949)) (node (lf 1433647) (lf 14630469660) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 1144030862041055276) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090855) (lf 9150593986731289870426) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433759) (lf 1026904286984699928) (lf 792724804620124198) (lf 1433759)) (node (lf 101717107957911) (lf 1117004865827602460) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 8855473083357955145782) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 8191020976244990836744) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282175639) (lf 125351036813323) (lf 1071957877524906022) (lf 12282175639)) (node (lf 14161600707) (lf 15301640250) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 131948912115776) (lf 1859683) (lf 1859683)) (node (lf 3293449) (lf 8191291192222633558024) (lf 3293449) (lf 3293449))) (node (node (lf 123156108132496) (lf 1117018061242564708) (lf 8191291225207982391364) (lf 123156108132496)) (node (lf 129206375243971) (lf 139653412798566) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454243941) (lf 1080989262411497544) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473723) (lf 7305586274501646270484) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 6494019608349008805910) (lf 79791760533807327459983364)) (node (lf 12819226795) (lf 128649974349852) (lf 12819226795) (lf 12819226795)) (node (lf 1745107) (lf 1144039658134208556) (lf 1745107) (lf 1745107)) (node (lf 9372026984762366017710) (lf 9150639028225121796196) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879456905) (lf 123154631229468) (lf 1044931881311469616) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 1117015860944044060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489244874) (lf 116553870278714) (lf 122060489244874) (lf 122060489244874)) (node (lf 1693419988264583272) (lf 792721504474628104) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 101715094446217) (lf 128649974464523) (lf 7453340383171314171946) (lf 101715094446217)) (node (lf 97926681079912863791333380) (lf 17046683712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8634112179769926238370) (lf 1053962166686400576) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227925) (lf 7674512144379207122956) (lf 3227925) (lf 3227925))) (node (node (lf 15235080355) (lf 10201137176) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939107644646129676) (lf 1116992771199516716) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803303) (lf 8634031101774372962380) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162439) (lf 1044923084413141012) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 7010501419716539875348) (lf 548869)) (node (lf 10773348923200854310916) (lf 125354526933016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724033677) (lf 116553870164012) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355080093924) (lf 8412697194487219961932) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 684626317392527492) (lf 3482023) (lf 855785094336987158) (lf 684626317392527492)) (node (lf 8781505959783715651750) (lf 100060390408220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728707) (lf 1117024657037197356) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 9150666050922397696102) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 139647037456412) (lf 114361558630480) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 1144039658134208540) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 128649974579258) (lf 6510321755) (lf 6510321755)) (node (lf 16712130745) (lf 909815094786473992) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416458905) (lf 136348770959418) (lf 855785096081817648) (lf 12416458905)) (node (lf 117111747289221) (lf 15301640264) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425541) (lf 1144037459110920256) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277079) (lf 6051207673089068548108) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3342673) (lf 7231916391796985692180) (lf 1597575)) (node (lf 1035923583015338118) (lf 981868287690752024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 131948912050220) (lf 7449862223) (lf 7449862223)) (node (lf 130857656139978) (lf 9150639015030982262860) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 101165808435226) (lf 81000833945388945089052676)) (node (lf 3691405347) (lf 136347495383068) (lf 3691405347) (lf 3691405347)) (node (lf 117112082825364) (lf 954863182198341686) (lf 117112082825364) (lf 117112082825364)) (node (lf 1085498367650955440) (lf 127554087198824) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161240211) (lf 14227767307) (lf 1044943975939375174) (lf 14161240211)) (node (lf 35738356211743) (lf 14630469676) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756454942) (lf 1026940568519524410) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 140204310388959) (lf 7674611221371986198536) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15944730714125) (lf 125353654517832) (lf 909834889216999492) (lf 15944730714125)) (node (lf 12027736546106338197510) (lf 125358553464916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 1053954470104891464) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178789) (lf 936836692819181580) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 8560172037099036901396) (lf 2483200005)) (node (lf 26941055131685) (lf 9150611964845915668504) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418129) (lf 1026932871938015276) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856929895) (lf 8855473099850629562452) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187979) (lf 112159246352395) (lf 999900282681540634) (lf 1187979)) (node (lf 101167016476820) (lf 125351037042716) (lf 101167016476820) (lf 101167016476820)) (node (lf 1843413) (lf 1116992771199664182) (lf 1843413) (lf 1843413)) (node (lf 2023635) (lf 5534689829625983565832) (lf 2023635) (lf 2023635))) (node (node (lf 14295408773) (lf 17046683655) (lf 8781695104366632828964) (lf 14295408773)) (node (lf 175926223028272) (lf 126456051843126) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 1117021358502264890) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 8560145008904202862600) (lf 3326211) (lf 3326211))) (node (node (lf 10671579287) (lf 1080980468130512980) (lf 7674728344649111994430) (lf 10671579287)) (node (lf 1663051) (lf 131956428636256) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 1080983764853276744) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522861) (lf 891813890684928012) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3228009) (lf 891800697216483350) (lf 188423)) (node (lf 3154468903) (lf 16107044892) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 1117012562409111596) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507192058063) (lf 8855473103149164445786) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1140957193) (lf 1105948) (lf 1044926383753330726) (lf 1140957193)) (node (lf 135802102669479) (lf 1053958868151468060) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905947) (lf 9372062982216054931510) (lf 52232909905947) (lf 52232909905947)) (node (lf 17114800375) (lf 7231799291609604079624) (lf 17114800375) (lf 17114800375))) (node (node (lf 13745439023113) (lf 131950455947308) (lf 8191246172719034187814) (lf 13745439023113)) (node (lf 46734143692867) (lf 17046683706) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913024035) (lf 1026932871938015296) (lf 6913024035) (lf 6913024035)) (node (lf 3260685) (lf 5682263784414951669772) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 1080992562489983082) (lf 7674755370644922777670) (lf 2885984291)) (node (lf 8634058124478226456714) (lf 139654083887216) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66527500755017) (lf 1144040757645852744) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309887) (lf 738678309751390228) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3195211) (lf 6494001592850987663380) (lf 548875)) (node (lf 125355399856260) (lf 136349643374616) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713499443340) (lf 128649974464556) (lf 112713499443340) (lf 112713499443340)) (node (lf 61030211084363) (lf 9150566957436944203852) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1138699) (lf 3506547) (lf 936849887629803542) (lf 1138699)) (node (lf 11215908654132681342992) (lf 1080963973643681820) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 100060390441014) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 9372063014101892137072) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812127763) (lf 12214951990) (lf 882809991307231294) (lf 1812127763)) (node (lf 34638576050203) (lf 1144040757645852700) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 981896874993221690) (lf 6510321749) (lf 6510321749)) (node (lf 1007723) (lf 1071944681372106760) (lf 1007723) (lf 1007723))) (node (node (lf 50031738724379) (lf 128652189450304) (lf 1044936280431722544) (lf 50031738724379)) (node (lf 954875284410613892) (lf 16643981384) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127558718603460) (lf 1144039658134208576) (lf 127558718603460) (lf 127558718603460)) (node (lf 3490073) (lf 6272586616372495335436) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3424597) (lf 882806691967041556) (lf 1335443)) (node (lf 1400875) (lf 83567716073496) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 116553870278700) (lf 16040730831) (lf 16040730831)) (node (lf 1071985919098699946) (lf 8412697198885266473044) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112159850864778) (lf 3506557) (lf 936836693758705690) (lf 112159850864778)) (node (lf 12282388643) (lf 116553870213148) (lf 12282388643) (lf 12282388643)) (node (lf 1827015) (lf 1035927976698970166) (lf 1827015) (lf 1827015)) (node (lf 958563) (lf 1044931878828441648) (lf 958563) (lf 958563))) (node (node (lf 46731190542357) (lf 15033171979) (lf 1044957170078908510) (lf 46731190542357)) (node (lf 69823216705591) (lf 15704342572) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321435) (lf 1117012562409111610) (lf 15101321435) (lf 15101321435)) (node (lf 140204243271902) (lf 8560081958509419560968) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1279072873654419468) (lf 131948912115719) (lf 909835988728627270) (lf 1279072873654419468)) (node (lf 44535120453701) (lf 136353669906516) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777123) (lf 981901273039798344) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227943) (lf 7010501415318493364236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 8560181044298291658772) (lf 10000343173)) (node (lf 59926403964965) (lf 360476) (lf 59926403964965) (lf 59926403964965)) (node (lf 101553310987325458780586000) (lf 1144026463994478636) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438324327) (lf 9150639019429028773972) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695889) (lf 83571943637016) (lf 747687708834709540) (lf 1695889)) (node (lf 34638307581975) (lf 136347495497756) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843353) (lf 8855419040162426601526) (lf 1843353) (lf 1843353)) (node (lf 1728691) (lf 6124985639985762959368) (lf 1728691) (lf 1728691))) (node (node (lf 84022336846697872777953286) (lf 3892674571) (lf 855785095410728998) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 139650191573046) (lf 5033730115) (lf 5033730115)) (node (lf 193520556818512) (lf 1144050653250650170) (lf 193520556818512) (lf 193520556818512)) (node (lf 3514795) (lf 8191237149027105013768) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 1026943869403299936) (lf 8781541996272953114686) (lf 14966579351)) (node (lf 99739700883462732043010058) (lf 128658162139236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394310) (lf 1035951066443415624) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 7674701295563557027852) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3391851) (lf 6493992586751244533782) (lf 1237127)) (node (lf 7449468967) (lf 3892674588) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898653840) (lf 1080987063388209196) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140203773485287) (lf 9371999951612480929882) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5435957257) (lf 3892543495) (lf 891806195445710890) (lf 5435957257)) (node (lf 100617327796375) (lf 1008926169741606940) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 119852807749690) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114783975) (lf 828747002958528520) (lf 17114783975) (lf 17114783975))) (node (node (lf 88520954929289) (lf 100064618414134) (lf 828759099868315690) (lf 88520954929289)) (node (lf 46734412161093) (lf 14630469696) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 1008922871206674496) (lf 15369789635) (lf 15369789635)) (node (lf 3211535) (lf 6272559594774731063308) (lf 3211535) (lf 3211535))) (node (node (lf 87650737709102135901454371) (lf 1117024658043895920) (lf 8560226107782356140102) (lf 87650737709102135901454371)) (node (lf 44535388921925) (lf 100060390408236) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642313) (lf 1117024657037197384) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440961) (lf 101165808386068) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 7453232284685629177876) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 1080947480969183256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 4832362540) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176133265261609002) (lf 9150593979034708475980) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 614411) (lf 3424633) (lf 7231979443291280621590) (lf 614411)) (node (lf 11879694480) (lf 112155286781980) (lf 11879694480) (lf 11879694480)) (node (lf 12544308438262509879316) (lf 1008906378532044854) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13577312605488510795824) (lf 666609718919331852) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10134659219) (lf 1105984) (lf 891820489096872004) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 1144046255204073500) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820701) (lf 1080976068271767610) (lf 6241820701) (lf 6241820701)) (node (lf 893021) (lf 828752500516749320) (lf 893021) (lf 893021))) (node (node (lf 85232590831888008332066826) (lf 116553870278663) (lf 8781541988576371720240) (lf 85232590831888008332066826)) (node (lf 1026937276964839556) (lf 125358016593996) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 127558718357668) (lf 1080992560946430016) (lf 127558718357668) (lf 127558718357668)) (node (lf 3277083) (lf 747685508469276684) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1044936278552674324) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 1143997876692058136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 126450682888236) (lf 14966972615) (lf 14966972615)) (node (lf 7315742765) (lf 9371927890719907987540) (lf 7315742765) (lf 7315742765))) (node (node (lf 647185) (lf 3408255) (lf 6494019610548032061466) (lf 647185)) (node (lf 12416606357) (lf 126450682822684) (lf 12416606357) (lf 12416606357)) (node (lf 1630359) (lf 918834384642572342) (lf 1630359) (lf 1630359)) (node (lf 974899) (lf 1044939575007182910) (lf 974899) (lf 974899))) (node (node (lf 10182981044251920580612) (lf 15435874315) (lf 7010528450110397169700) (lf 10182981044251920580612)) (node (lf 105015575691422) (lf 12214288438) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321375) (lf 1144037459110920250) (lf 15101321375) (lf 15101321375)) (node (lf 1148553160883421374) (lf 909828288926007304) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375596059) (lf 139647305891912) (lf 1071965575314260038) (lf 6375596059)) (node (lf 44535120453641) (lf 126458467762266) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777095) (lf 1053958868151468104) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162411) (lf 7010528436916257636364) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3375461) (lf 720660612841160726) (lf 11074117765)) (node (lf 11068532859376786292748) (lf 589852) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123709085573325) (lf 1053958868151468076) (lf 123709085573325) (lf 123709085573325)) (node (lf 110621361578709332567638062) (lf 8486511200076538052698) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302663) (lf 954846692946640920) (lf 936838893184614436) (lf 1302663)) (node (lf 11437512784544503578646) (lf 1026932871938015260) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711852185) (lf 8486529194683838267446) (lf 16711852185) (lf 16711852185)) (node (lf 958549) (lf 7305577260705321746440) (lf 958549) (lf 958549))) (node (node (lf 10256632915856606773254) (lf 119852807585803) (lf 936849888703545382) (lf 10256632915856606773254)) (node (lf 14161584323) (lf 14227767354) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 123151745351744) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211529) (lf 7674737322161552801800) (lf 3211529) (lf 3211529))) (node (node (lf 88521290481808) (lf 1117015862219309152) (lf 8191246189211708604484) (lf 88521290481808)) (node (lf 113813212455107) (lf 128658296356966) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870068535266164902) (lf 1144037459110920264) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 720658413683654676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852209157) (lf 3162479) (lf 828753600967917590) (lf 40133852209157)) (node (lf 12819243183) (lf 116553870049308) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 1053967664244621356) (lf 5704933395) (lf 5704933395)) (node (lf 140203773452495) (lf 8855464099248444571744) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456909) (lf 112159514787868) (lf 882802294725836848) (lf 11879456909)) (node (lf 135801968320663) (lf 1117012562409111580) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 131948912050234) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577781943) (lf 738678308946083848) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893321) (lf 9328656442) (lf 891813892698193962) (lf 10268893321)) (node (lf 55531042086981) (lf 15704342592) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1144030862041055296) (lf 15504007331) (lf 15504007331)) (node (lf 3326223) (lf 7231790286609372577804) (lf 3326223) (lf 3326223))) (node (node (lf 15235063971) (lf 100065759117336) (lf 8560289163674697580624) (lf 15235063971)) (node (lf 44535388872717) (lf 1026920777309929516) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196226605860028488) (lf 8265096220299510841420) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3547567) (lf 909815095591780372) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 828755799856988180) (lf 1335429)) (node (lf 127005338427555) (lf 819738699897421848) (lf 127005338427555) (lf 127005338427555)) (node (lf 6375989323) (lf 123151745286188) (lf 6375989323) (lf 6375989323)) (node (lf 131407411962059) (lf 9150611993433217990732) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1663115) (lf 3539321) (lf 8560172038198548529174) (lf 1663115)) (node (lf 131953275027600) (lf 125351036928028) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916741) (lf 1116992771199549494) (lf 14295916741) (lf 14295916741)) (node (lf 132507191877809) (lf 96767761670192) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 1105992) (lf 1071964474192019524) (lf 10403111059)) (node (lf 35738356244527) (lf 524332) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825498701915) (lf 1053958868151468090) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902529118) (lf 7231871349203642138632) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 981871590588432522) (lf 119855827861576) (lf 936853188446388286) (lf 981871590588432522)) (node (lf 12027628456416746422278) (lf 136353133035596) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273252903) (lf 981896874993221704) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440925) (lf 855771899526365196) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 8560145015501272629268) (lf 4630585349)) (node (lf 1053937981793255562) (lf 9150503878454858579992) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750412361) (lf 139646433034284) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315693645) (lf 8855464092651374805076) (lf 7315693645) (lf 7315693645))) (node (node (lf 385055) (lf 3539327) (lf 828759098794573850) (lf 385055)) (node (lf 1515685) (lf 112155286896668) (lf 1515685) (lf 1515685)) (node (lf 14966907031) (lf 1026920777310076982) (lf 14966907031) (lf 14966907031)) (node (lf 811059) (lf 6051162634893771505672) (lf 811059) (lf 811059))) (node (node (lf 14295408787) (lf 16107266160) (lf 7305703376888051138596) (lf 14295408787)) (node (lf 1144019320927797406) (lf 116560447045686) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14967070879) (lf 1144039658134208570) (lf 14967070879) (lf 14967070879)) (node (lf 3227907) (lf 1071957875511640072) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 1053954472319729740) (lf 1044949475108126800) (lf 10805829787)) (node (lf 57729259970569) (lf 139652607492186) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608413863) (lf 1008926169741606984) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309867) (lf 7010555458514021908492) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3506533) (lf 765699907649880086) (lf 13221798021)) (node (lf 3288719403) (lf 15033171996) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 1008926169741606956) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735787) (lf 9371954915616207143002) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1695903) (lf 1035911486239457304) (lf 101166211137574) (lf 1695903)) (node (lf 105015777091751) (lf 981901273039798300) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189211) (lf 9371981917422762115126) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147447) (lf 8559955857719852957704) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 125353654517804) (lf 7305766428382346068006) (lf 12282159251)) (node (lf 15235342531) (lf 15435874362) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 136347495497792) (lf 6913040483) (lf 6913040483)) (node (lf 3326217) (lf 8560226073697495678984) (lf 3326217) (lf 3326217))) (node (node (lf 1008894837821472912) (lf 1144039658134208523) (lf 8560226106682844512324) (lf 1008894837821472912)) (node (lf 129207314784459) (lf 131957099724906) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500755045) (lf 1117018059967332424) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506491) (lf 7674521155976508391444) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 828755799991205910) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 131948911886364) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 1053968763756265516) (lf 14698586323) (lf 14698586323)) (node (lf 8855513644349823500462) (lf 9371999957110039068772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940553) (lf 126452897726492) (lf 104465953980478) (lf 14026940553)) (node (lf 9076626847213796245654) (lf 1144037459110920220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489244826) (lf 119852807815226) (lf 122060489244826) (lf 122060489244826)) (node (lf 1693419988264583272) (lf 101165808287752) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10268876937) (lf 128652189450298) (lf 8560172049193664806954) (lf 10268876937)) (node (lf 117111747289283) (lf 13690830920) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 1080983764853276736) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 8191020978444014092300) (lf 3277077) (lf 3277077))) (node (node (lf 12013887651) (lf 112160387203096) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114897932) (lf 1144014369366392876) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803301) (lf 8855392030659290234956) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211591) (lf 1071944682177413140) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p39134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa3bbc77701894d8638e8330a6bf0b0c17e535d894a05b426d535b8c260f529acc2c904494d5e3ac8822a6ab0ee43a0c0650e814aee3b680c491174aec10b47b39152222c36147698ed21eca59bc323166d4d4e032803d00f54d463ac87cca69f0c1417e534d80ca00fc1df807ca697032c06e871d0cb24bce343829ea593019497988450f660854008800525914bce032875d0f124bca970d2e104354d261918c948fcb21f43f253478d420a6a968c017018a4b4439e47bf908a1efa122c09d04894d1613c86848ff722443fd48078fd2201a9a1c69d053d4b7696e80c48edf1dbc062534184f21a8a3bdc77b02654cfe9958348a5b707c496d533d80ca039c052807d26771d643b25339821e053a11bc30f046d4abe03892aea66f072413b833ca66b025411b53238da64c8a999c32306854cc645b87d991521f623dec87d0f791dae41387e90ed54cbe3df8769908a1da2996c0f7052d4c0e04c80f726054cae44b87ee8e8b1d14413532984ea089237fc6ff264f1c6444a88a9114d1c0636984730a121c023a7c74f10654abe13a92aea64b11bc2a553238db61bfa41cc8a910714a6e97287ba8faf1f5c45a929a912f226444b47758eea0312416c8a910591d4e1a187530fad4c8622e86a8a63f0a941978314a63b03d495948b3916a22cc949477b8ef6228c3ab531b885e038a98cc43b0a891eae07987aaa62f01bc0e682e102c54c5607d81d68f73031496887b88f6f22843db531380a24982988c1e90b4e0872987c8910f5d1d664488758a61301a498452e380ce03149718156a61b22d43eb530b820615640ef52eb8f724bac1485309807601ea3b1c8a30ec54c1e3e48290a4431b0c38c922111114c16369929325831c6491088b290af1b0c9608856a607015c05552f7812a01a40f492f704721eb4980c8a30f714b8697087aea5ff01a497b52dd8eda22843b047ab813201340554749900e1d1606287490eed1cee3d587b30e761d143aa880525b920063b880c48e8303143b687710e761d043aa880125bb4b7403f52fd869a03141d0877125f7224440052f98f66211440252f783d2085a97ac351074d4bce03d8003029d4bc60289238a5df029414792ed8ec64bae45187caa5d3027c21480e2a5cf4b8c06252dfa5be0312972c8910f094b8e3c292e191221dc296fc77324aa053a3e7c7450f9d4b7600383a0a5670264959478191421e02966c06725994ad603d80c5256a1d5296dc28100e20b7c11252d990fa1e5a962d2c50f554b5e0d9814ea5ab22843d5408580da02123c9c8a30f2509160f982448ffb22843fe52d3818a1e4c968c8a30edd4afe95f87748343026c0d052cf81960a5a966c10f259703143b887410f0a05423c3c78710fa1ec2964c14f00f64b1e3c092c591421d52961c8a30ef54b0645a8888a573027495c524b813e492a95fc215257b1d143d9486f915221ba95dc7b3018a1d143ba52b984fa09020d2c09b03494ade0f48214834b047c0d247c9818a1f2495ac8a10ed94ace02a80aaa563032c0668340a55f07c411252ad860e1c2a955c071050207c411348858d2a1d363a68884a5531b6c39092a7a41e1bf2952c053245d4a8e21e8408a423026c0d2433b8db6484219cc33b01ba0ce2950c0df06791f5633287308ea31d443ea529f83f607f43684701892e20cc380874f8e9e227294ec5130a954a6e3f58344a533057417f52978dba179c37e5295831e06a2949c6db250d49ee93d87d68e97225c3a587ef06854a461448342a513040c0ee454d8e32153494488a6a51f21443a787f306894a3692680348ea71d4c3f547238dc61c8a3e8c8b50fa14a2e41692899152212a943c70d0e454a1621e86a2a5071b4c380488d911a1b0a3cfc79f105f226441752818dce1cc23c7c74f0f1d49fe41f88530fbd49f64158837916a20da93dc8b5112549e60808296a4ef1b0c41d8899111949d601780310af949ce100827f047d49c613e823ca4df09ec11f526d870a1022935c3df081111be44b88991099119623280cf08dd49a600e8031071d499e0f9823ca4cb12fc25d8128a4c701b407e8084a4c301b4045523586b648d292fc09f08620d6c1f5525d8f5622843e4525b819e037c0ec525980e61bd41d652579006495643e8786a4a70eb42ddc5b10b761b42928c0d501b600d2927c71910b62264455524d83ea07dc368524b88660faa924c709030e136a923c0fb038205bc0eb52458d461aac13c92438876038a920c0fb038205bc0ec408781f601b40c28086a47f05ec26d41e18192035c0ee41db83c2032c0ed523d8aae10b4236523b81ba0772044c06d01fa022291cc06d011148de080829ea46b027c21883e2a457027c1aa922aa46710ac918c07306a60eb2917c06d01fe0222916c06d01fe021a915c40108520f8a914c7190686229c45487eca44f08341058034a44b142c38883cb0c6a488e2768719106e488645a88a4a43f09fc120521d83f208f290dc89510b322a442c52198e321f1444388aca42f1c4428583cb09e548562e591fea427141c27752118dfe1c84907c893241b22d4459419f824e067a905c6cb0d8e17542e782830449482636986df0e01481e240848300694816598863717bd480e31e828b0d31480638982a5063a0c4a8ffc1f904f608b28fec63b0a220fe212ac28b0c7a095237ec6d30df9) (ReplayFast.packedGroup 6 0x4fde0b881d6a7eb0d4c1c753f380660e429f7c8530eee1d5440393eea7e3493410753ef80fe4fb6003839ea7d71e043bc536590a64d929f4c8450cad4f5e9eb8336a7cf1cb419c53e58a324e1a9f1d2d527874f0c10a4797832a1e5c11d53e18eb201fa9efc43924614f760288084a7b71cb419e53d986720cdc37893d7850a1cba9eac34d07414f4e2ab81dca7a31bc439753cf8366043c0a853cd8fea1c629e5c43901c54f260c281d6a5d7097c9758238a78f1cb4142833ea78b16341c953c385920cda9e0c0a5277f1d943be8132a72f03e420380aca7230d4c1c953878e324df63fa8344a6eb0d641ab86d0a6e306dc42952c780f64b1c96b536d8386075a9b5c6f126cf14d4397535b809e0212977c26101d2010c12892eea6ab040c233534b903a229299ec7b124aa055a98fd30f04294c4607c80aaa60b1c2430443018df20bea17cc2f90d920c0297bc10f02ad1dc60388770a5eb109c9a552ef81224bba96ec09125b9222e034888aa5c301a4970525380e6494a95dc0f127214aa604b9354a42709849b34749883a1d2239dc06b0e751ebe03487ae846f025411b51fd81de4dd245ac09726b522c604b9386915f109c9be48ad84da4dc2455c06b262122a620f92f4914f1c3498248a381224cf219dc70d0675228603993969133105c9b5489181224db2447c26725ed2236389931e910f1c3495447238e1a1c8a03fc06500fd01ee032807a81030194040407d80ca01f2041c06501051876387861c8c331c3c30c461b8e1e186a30bc70f0c2d1856387861489e31c4427844ed8e2213b20cac093032908560348214815302440544239812a08e20cbc093032d06660498198874701ac1d143a180d60e82052c09101490f4604b83d0873f01ac1cf43a780d60e9a1d2c06b074908660348218843b01a410e421780d2085a10dc0690435055e033815682a3019c0a8415380ce054a0aac06702a9053e033814e879f025c1e743d3812e0f4a053c091014d220622291fc89331b5c24c449d8dae127224dc6d70935125e36b84968477025411d43d5812e0f5238fc70d0e3d0c4e389831289e71c4427944ef8e2213ba43fc71124250c663898318862f1c4c18b43158e260c52381c6d30e05125636b84948e431c3439047258e1a1c922c1c6d50b05161636a858490ef2264446478d91321e3242dc89910b521ce454888e83df22a40f74819915220623e1c8a90f851e76454879c8e7f224439f48679122219a3bec8910ef9214e45092ba8e73228439c480d914221da3fbc8a110191fd63fb87f48fc31fdc3f047c78fee1f1a3d1c7f70f4521464298850907f214c41f483390a620ca40ec85310391e8642987a090db221c4394863910e218a40dc8871035202e443880a90bb221c42e4747916a1d1a3f4c8b510d911ee3f4847a90fb1fa4440486b8fd221aa423c7e9108d209e3f48826908b211443f4869908a21a2421c87d10851cf6451873c8ff3228c3fc47a991461ea238cc8b10e3122964578718911f229c38c4889914a1c62414c8ad0e311e9645587188d87223c361474791121b0a23dc82908f507be3d281ee802f1d1c00b47438e86005a39fc73f002d1cf639e80168e731ce400b538580d24e1296bc10f00ce4b5a9dec0f3009a0212994c071265149ce04e9272a4df02749375271813a49c2933c09d24cd48f6081923c87c7027c1f140b1813202c290ac07124290896038822487cb027c1f243e9813e0fa2116c071045908a60388228844f01c4113422b80e208aa11ec09d047908fe04e823e84830274120521d813a4872121c09d04850eb603983ac82c701bc0b1408d80da0232056c099015902be04c80ae833f026c0cf419d813606720d1c09b034502260288088a77703fc978408780a6021a8ffc07123fd4ee6142931aa76f01bc0e0817102c54ed6384830aa61315e401a477b807603b43bd93088f8b221c3e253b381da4c229d8c1c103ad02ae04c80aa82fb01bc0e0816f02c5022e036817d01151e1604981b5061e043c034826d03d20b3c3c25339836a01a41679338a75f015c9d6c09901ea02aa9d5c69b2753156423653a7838a15540ec53a58ab2076a3c2c23b0f7622443c28156a74705949d0c55503b54e7e2a287bd890a140a3cbc7bd0f2d4ade08184688fcf21143f347af84da06d418792b706621ebc44887e2902f1fa440b526380a2498a3c8c8a10f214e7604880e904a2010c052539b8382038a9ccc1f1041d1ee63dc823aa45b091c9c6521f813a487a3b9c053245913ae27584e3244103163b980c4a72f041421580e2a72b04149c9c42d01c54b7696e80a8a6b32a0c1948a928eff21f43bf477180ca0314032877111221e149ac814ea7230edc9c7c68d08a14e3658f8b1d06462cd29c5c09525c54e263fe87548e93019404b874926d14e1e1a8935aa5c34b84062538584ce4ada9c1c7ff101f228c4075381813a09cc07143e7813e0f9a3b6c065018a1db4450875500fe0014445537f820207629bec71d0a594dee178834087d7027c1f5537997ae2f643248bdca6ef01c413a80e2a6eb0ef42275371836a024c9b85373859e4b229b8c10f26df0b3c971536d807202a29aac0ed083a4d529b4c41500ca0d449b4536b80ca4da61db83a0a6cf03b4211859f26a94d8e9b180c4a6cb207c22852bfa57e03129b1c7710eb2)) (q (ReplayFast.packedGroup 6 0x26c8525493883a524aad9c5650c6e08c4a59d4b30c2d56c69608720937f20a43a68696937b26fca0489bcab5f027c04d84850a7a1412ad6c09f013a50c2ad5d5ab13d218f44b255ab8c6218dc4b450a98e2656427f8c09901361d468548ff1034e3e7a16bc2d70ea2227aad4c46d0819569e28f84eeab4b027c04d87bcab471d3c24b54cba9961e92ad0d4ff0929567e32f86a8ab3b1b4c37e889510b221cc35c8584ab3705e40b1559984f607e4113559784ea562aacacba717260dc45c055938e1a18dc3278873116e55f2ac8c637046222249868312ab1f07fc10086d0ab1b025412f8774ab1707c41135589883a0d441d3938307a91ce603481e50e71561e21083510b4e0e9aac2d50d07d5560e13681bd100156060748ebcaaff183411f557d8dc21c82abdc1012af3070c07155778d420a62abac1012ae70714071557184e6499aab7d10323164674ab6c1c32a6155ae08781b325c555a607d93dcaacf18e4a8955658bc6179c2ef8ddc916722cc4495563a4361bf2ab0c05f281d4d9e9b3830aaabf1b4c9939208aabb0a2c914555b8d2a55663a6889aaaaf20bc43853678dd64d9aaaac4390e5d554e08180f51ef9554620b83b7291f523c1d2554f895e0d7c39785c10759553630992eaaa9700e41f880a6aa930edc1d2532f849202949979334aa8f172c116536783860cdc9b380cd03bd55169ab8450aa870a0419b5541a6760292a9fc851114954f60778415259554ee3098656aa73027413e80e2aa6f18a492f5535824a484429e8338aa67042c0878f66aa6309dc19b552985921b24a9481c326ce0772a97c125242154b60e18336aa571cf43ab552983860b24a93c0cd066d4b2e03392caaa4b017c01a5367866e0ce41429366aa4714d419c55218aea547e37b86d0aa3b097c0f382470471546e212859b07414bb69768290aa3303840678227003e48e27f0c68d05290e5e21883969fbb3f842578fdca5cf4b9c0aa5517839209f419b55158a1e1524425884d105a225c24e849707621ad437e42a1898e0e3a14cc2a1019a0a62a89c55f0b0954462a58851117922e641788b8aa1f1bb42ff870aaa1b121427f550b84fe499a1cbc35b07590e361c68021072d5426414874d0d31541e07c80acaa0b0d541c755038bfe52baa80c2bf0b2153fe41988a4a9fb147c283854aa9f70f7ca3a54ad8c6652b2a7cc82d10b2160c35e8494a9b318c4a6c54f788fe129aa7ac323062d53a636d856d07be13f4a748626a9e70e1425354f19032212aa77c15d29db1be426254eb8df20bf2a74c6450a361c7aa73c82910da186aa72c6cb0b22163c02f8357071d538e15482c6a9c30e142ca54df82320672a6ec6f902ba0bf2a6dc51b09fd53663248618a9af20bc3ed54d58ada189aa69c3df09f953463d088a4a99f15bc2c754cd8ae200d2a65c82f092d532636d9282a98f09f419e43fb888a18ec1fd54c58ae215bc01a54a98a2652a2a61c47f09f953060e4819ca94b1424a5254bf8cda038aa5ed32b068952ee1458256a9730a1433f54b7a64e4a0aa5ac365081152ce4368828a9631c643589282a95f15b42c854ad812e0254a5354ab912e21c2a54c093012206aaa53c5610c35529623984f2a9471bc439b54a180d2201497d92bd1002003410b549f812e1084429549d813203d4071549b80b202b2a4cc30f0661525e1f383eb06aa10429e9c10327a552563b187fea9270d441dc94918742523e9c4807ea72707140819392a91b019c454925702ad1d863c08760a91700fc07683bf00fd52262b98626a90f03a41fa80450151013602680aca90b047c0be54838046484229dc53b2903121427e44f7838e047c0ce419f89ee067aa3fc6890b361952a3ec125033951ee07e947980a648e2a3bc1b9059e053aa3ac4850a5e13f2a39c1bf033951c6075804507ee02a2a37c19d0342049c27e52eb848e079c975546d82024fda95fc09300d209b40da92bea8d703f404654698d3e11b2984c57b261147d613c945ca3cf47d420c842323cd47d68fa841723d1171e2e085c70da1519e0e19460a8cb15f4368546382ca518608081d6a8bf03740eb545d8d3e0a7aa2dc10103ae037414b435d86be0d743685459812a09a43dc8777002a515e403839e8f730254134830f0f714b169628216a6730b3c99c878704295156167810b270a1e1c0a75453908614aaa28c18703bd513e9ba838ea89b10ac1d6483b90ee20ec276544ba53608eaa24c66b0e5d511e06e92cea88b07949a992c50429510e07e8296a68f04149a3544180de0734071543f8de214d4399543d80720ef41fb807d28774cec05353f783824fdaa1cc6730e5d50de3438654a86b006405554338ada163aa18c65f0c554f0e13381e9012a01a4400930f278550be0279238a85b09e414b542b84f24d0a9cdc06f273550a613b9278a84f09ac4005425852e508e0708466a843074419b541f861e06d40ca539584ee07449ca524383a2490aa0ec5730c59506e1a6839ea8331984071541784ee0a5aa0ac87d0f69504e02f838ea773073403793b8a82316641d6540fa6ea0e4aa06c2f505db0bb4368540b84c216743458654a4870a1492154098ada18b2a03c5890da14fae9f581328117013c04554058d0e1812a01c04f24c150061fb80a6a7ff0ad436853fd82a249543a153fb830e075a9fcc42b08cd) (q (ReplayFast.packedGroup 6 0x129406b80c900da008c00c80ab033a45b676589999d7a069c77648c780da024404b88c71d8a101479b4989a596132c460493d84de098479f869d1e5904c642a81310e12247c49684c900e601b4013801913123cd449e9618931301b40138019076e0ebc799893d927a0e4a4b7d6191e6904c642a80d7019201cc038806f2c3e05940ef86eb099256444b7962513462664b14850f10962124416920d278e03bc4c4916d0a7a267cae08167026241ac833905d0b3e55424c4c9b513121c8a9e3c16501ae03240ef807300e201bc036960d1e1a3be47828ee30b3e0b3c9e389a8ac4b035c064816503be5892b16c07300da3cd41da8f3cac5701cc036962a92df035c064816503be25bcb12d6252c4158ae76f83b51dad58a6287854aac4f00540029490a78f4f1c780562580e60f04b11c3b7224d5886039806d1e1a0ed4782561f91a20c24b0a561d8dce1c2ab0dc0732c360edc1de9040ac3701cc0368ed7075e3b520a5c14d02964b42b0cc3b7077a4692b0bc63921655856375870a927b17fc48f84491279564637683072b214d469a88290a78f4f1c2eb561381b603242ff846cac1b035c064806d02ca077c7854855ac1a0594264916b10aa583cb08c06f267a01b477f560f804600640a4533d9fde059c83151fba67a08728b6c073225e45b489251f180da3c2a8b6c3b9123d45ae06b80c903bd459e8f8916b22ce166c8b651f1a3f647c42ce91f2a3f7167c2d391faac1b13444684989936a0ca44c4560b86521c8cb01c3432ba31fd445f491780e601c433285d692234f8446e490b86364a0242ac92d0a9e21543fa8917060e242c1a2831d1221517606c80c928b9573e0399102ab2301c403782a905fd4f86039807126f715ac2ea536180320094107532f81b60324ae852f78eb6200c1db839f000e01f2735c2612941399e130888a8e771cec10b4e2384de085a6cbc44f27c2208a6c9c05324c11fee3fd88109a8b49441d64d4188720eb268bc5730c5d33de140937a99c31cb43424cdd86aa0f8a515c10113d315540ee4197821a069c0cb49e78de61cc24f1c26501d220024c0d29f044920561e88655108a20523ccc30f04921e640ca8003002226023ccc79925b21efc3b38237000a02924f0c4e9033126160de827126c1260612f932e92d306cc97b496780ce06ec3ba47ef890e0d8c36847dd84ce087229dc1b902ad0f661ec853a85db52f438141d58dba1b7c35a86d3287e4dac29a831b050a0bb42638d41130a260464e8cf71a4219dc337833501c6351468487ef1a2e117c2ad81d5154a28ac28b87dc8fdf1ad435885150c6a573a3eec12f068a125c1f9c82f0fdd0bb636e8969161650fc9b582850dba25a44f186df05da337419a89e11d0619cc0718ce11cce1f7418d85350d6e1ad435886d3031e0c543ed87df0fc220bc41f871909e60f1c2638e4707e6259c7114969a87e1b7c36e936b05da337419a8ce10fba0c6c35b86b50d621b4c33b866f1cd62c440c783150fb61f7c3f0882f107e1c6427983c7287e4dac14289e713d2038c29a86b5098e39341f98e2512cf117c2ad949d08190fce1f9849485db1f74a1f831b0dbe1adc35886d32b222feca1f86b70da61ac418d87dd2b224dac36e82ed0cee3202176d43f0d6e1b4c358831b0fba56444b486d9287e14d49b5828519c2183419a867f05da1adc36986b106361f74ac8864512ce3194b018c4a92cf364c22f896701c5364e2ad840d12ce5272176c3eb24be15d424382ed098933863ee943f063614d435b86b10da654340c683150fb21fb46709591068a309a670d36b0dba582c6c94cdd99ba19bc6704d939b2619bc6cb560ba87e57fe18d83448fbb50fc18d85350dba1adc3598717098e2ba4a86818d062a1f743ec886d0fda0d14aff56098da238ce21a861f06c60f92574ce330a1214345744e339c66145c57a5607890a581635b86b309fe13f40c683c7062a56e430a56038d621acc1e586352c0320a44368614907b21b441e55ffa6d619146c9866f1b2e33dc30b8231184d57f603882270056038aafdc89510b2160aafcc6652bef1bbc39755f58dba1bf2af9c47d2be31be436855ef86e657b62b08582abd7121427e8397098957a631c850f0bd60dcca7c550b8ada5024a858626abcf0f7c20755058b22163c02f9504a697190c051882910360ffa440c51126962202af2c6470aca1852af1c1af0f3e126aaf0c3290689577e02c80b0a83b027c04e941ca35b46b479f83b3236d577678e91510766454aaedd14922aa184c8ae52c5a58a01fa3eac6ef0fa9576618d8730abaf143c36b95d5854a0cbc8544fb584a23ed2ae9c6e90e15574634d846cab9f0dbcad050b3aa7e152a7c8cf91049a42caae6d20d0e41571604f809d28120264016801b2b891b0e36195cb90661252ae4c515296d26f632189bcab8f197435255c58726103a4afc09f013a18fc31a895f281225924ddc5190a1a26ea89ec659108a1dd219dc6d3065e0cea7dfc24d048e3efa7d7cfaf049244f2ae1c09f0132117420655b58ac216127ccc231013a56d47cc81a71fd53e6604c809d1f3126f604f809d0c6e19044de55c188e6125a8a5c09f01365702840c231079645f484082cf2295570623f8502ab7f16bc36855bd887a56ee414874d0d2556e643687dc910b221441455b7905221742c155b5813a) (ReplayFast.packedGroup 6 0xebc0c0904d1e9d446606c80c9053d168e1048ffb2042405c03685550b460ebc88c81811dfd446603682c1209a3cca2d1c209204201b42d150538a125702821c4c72c1d409e311823ea02f40840368073202e3cd2810cffb0412410c26383b3077a0d9403990210aa6409c8d9502180e6008c00c90212a29410e7fd82092086154c2aa8073209240e4827d107076e440a824d117076e4462821d043076e406c824904d894a583a824c18102f6442280dd01b23b9410e03991d7236640e625290278302583a810c1810291407e2528148a037156488d5017858208224e9cf3d07623cca104c209125a274c039904d0aaa3fd2805c895105a12727fdc2091259274e10489d312593b7689f900a93a7274c1db8edd20a615647fd4edd8aa615547fc49d3841201b476e806d125a155476541ed80da01c476780d9019209bc1308ee126863b420f5c1ed03d61d1a4e7c6fd0e8e224a426c2b30da1175e1b2855d0b0e15cc4e789d30c66160a104c06d0a8e175c104884d1da5244640192fb24aa20040058150909b01b47ff8eca8413151c104478d87623d322a7c8e325064a5c38186d911be176c2f689108413175c104806d0a9e21343c6816b11a206040bd8efea02b15ac2c849db8bce17b44ed45a981b2032414b45a385823ce2089c60b0c1215ac2ca411184c2018c3b787751cce1cf495e85a90b46044408982150e8e052c44986fd11c5403e27c9210a01b3ffc88c4f538abe160a4b1c26d26e5175e7a982c11ea6258c2eb83b91fef3ffc7fe4ef186a2107406d80d70b32245c2a284dd1de20e9a2ebc963041204c406d80c900e6009c00c904b209e11b41df90410bae24d4b128393099645ac7fa45d78bce25022e9c5d70d8a174a4b1c2090bb604c44a08703113a21442a7476981b60324233846d265e258c03890152092169c137842507da1a1c06c80250ed2410c1a888150c1a184c11f90208ed301c480a86a1204e03b4824826f07da036401284031eee08f4810824925fe1da4448496387da1a843438401080e258c7fb8fff830e45aa4b1c071201e3db4038901b202e0364012823d0c564034124861312c53fde7ff8ff70b4e09bc21280d9004a0d4440a860d0c2608fc7f54f538412036c06c80c900e601c40128f53206a40c4808846d08ce0ecc1dc868707da40bc81b8401265e40cc81c841d06a209bc2d388150c1a184c11f901e9ea73d4cb17c17b22d556469e991b29ea704c47a981652b9e0ecc26d84a522013d4e104813100e63d4c26d88e3094a54d42ed8703113a2144a418548aa6b54d41df83b3236954d68d283b9235554568d89445876646a27a9c4cb1ea6573a9e2c02700324f127a9c20902622504a8a89249cd739ac00783a69457035ca6f4209826201cc038806d004e006422588c91ea63cd48a983c12c3246d45159031094a136c1c981650afe16348a1803d041128ae7a98073119201b479a9619078246cc037908b00e2454c220844b02ce042ca2287550eae1e043b19477233a28ac83a8fc6945701b40398f3501ae0094448910324e228ac8bbd1770492462aa22c06d00e63cd4037908b02ce46d49a99143286b16349b0513f8b1a083a86ac7650eb201ea83ac0c928693f760ce8fa3a15a069c7d14f5392020ef4464813100e63f740b2907522d63d4c88b50759fba059448088c901ae03240ec900980e601bc83381671fe93f7648083bd119210fc2258073004e0064ac888d109963f741c990089fbb3f741de80732013061c88b4fdd878201cc7ee8187224d3f760398071030e438c2c685870afe01cc03790091fba41d401d820983ca4d4c3ab87a90411408e4618852a013435406c80c900e6408c3aa935320124ecc14b913ea04701cc03180250f0205440aa800b02160b3c429903d04ce49c481150d5830e035c03980bf037206cc88890d5215a449425884a9288a1b441649534a9e711f4a7956258bf2587e37a93e091c31c5c287850711ae236423e84a7070a23742c1855d0ac2157c47088df0cba58361ef8626ab2324041e081310302238c381889d10a2152ca41c513119d2406464806d00e624040c38f0493df13e4465490180e6232403680d70192076478248c9889223241da813113de1c0c44e8851253a2402966c1e51ccd23261db83b500da23249668f3ca78f45acb1052cd876e035c06494512c413d4e0c08f1f894a136a48bc6ef122d3bc69c183ce9dcf0c8c94948c9875e0edc21f844b0892036c06b806d004623247998f4f259a4f1c2a28ef10e3601b40378ee700e23c7c0318093036622b47a0872d1ea609bc2d3913ca78f11fc973c2c1094d4b3603683af076e4924781527786a20f3a778d2111de13bbe2d3865891930edc21f8441089604c4038806f00da4f1c26d816525ce232478e8f3b1dca231c49e853d11963bbc466c1b3259923269e381310896110421f83b725ce1bc426d8165004e00641c985f90b0e49248f884a90a7a1b4415188cb00e201bc0368ef91dc63bb446481b3115a4b34780826f0e5a3c3a465c0d72905232604b8093119a232446594a50b4616a436b871108e649da973c06d25ce3cec9248f0aa5cf04c401380190726161c06c80d7095212c4368833d09b60594159807100de01b40318f1d1dca231c798893d03720b3c973555181b2035c19f53c7876e239c06b80c903ba)))) (q (q (ReplayFast.packedGroup 6 0x69c09a4ecf81ae008c0ce4ecd81ae03240eb4ecb9016226c38189409d37163c2d1c6cb094d11361c2849880ef11342d1807700da3ffc1608eca93a7136c104c47d094d01de06d85a301923a6c236844d00ee0824039807100de01b40318f351e3a3b94799842313a606ec1a6932f0d4246b479685a7074e201c7688ecc9d37113403b807300da3a6c79a8f33075e3ce274dc077089a3a6a764c07300da3c0c78483af1e0925563c68f51075e3d7a2d1c44d00ee0824039806d1d9e3b24036895500da0ec474d85591e1a168c77e87698d4244622d1c06d1d361564765851b058641d42d187689d370b0474d4ed18122098407487769d9f113403b807300da3cd47998eff075e156479c4ecda0ea3b12764c2c11dad3b1e03980710dea17523c6c3b50f193a6e036961b1db5256e22e811292ab0b0476a4769925a131c2ca895506e6256a226c44d0ed23a6c2ac80731fea0b048814e9b889a3a6c0398fff05823fd274dc44d00e640c4b1791028ed31da41de844d00e646c4160904a9cd71bd4262491184a202a23b4c07300ee11348d282c120811d3e2ed85e70bda237c46e84998ad6163a23bc89b0e05113603b807307660edc23b844d0ffe5452226c477089a05941db83b300ee3a6c23b83b300ee15641608ff288ef11341dc83b7076601dc3b4816522d64402226c3b9076e0ecc104842300ee036c064807300e201b4031891103761134a8a953522a211dc236932f0d4246b48c485a701da39ac9b944778846133c23b444d80ee0ecc1db83b9089a0604267874e889b01dc1d983b70772113424c876908ba3a6e82190448ed30b043a7d0450ed2411a24cc20900ee0ecc1db83b91222108c06d80c908ee11b4822807707660edc1dc80db01920824211891108ee11b48ef851b0e9e4c1223bc1bb0a8e133426388e311ae1c0c44a882d093211dc2398e9982a222a629388470f151d3e496807300e201bc37a84c50baa128438488a90e9e238a488c06f21120b047ed48a98302235c15b892d0dea126423886d08fff1564880444d8ffe0edc1d9807701b6032403988a9089a060426784672a2922a681790450ed215647f9444d876e0ecc03b844d2352410c806444d81b6032422647ff87720edc1d9807701b603240399535208e477c0c0844da086119a03bc0db0192009c00c8fd900ee0e3c252844d11520edc1dc87ff20a922a6036802700320e3c25280db019258ac76d87ff8542119a226c027003201dc1c784cb0412146c039806f004e006403b838f093e131437c93b5122101de488903900ed07b6038806d1df101de7ec81ed089a01dc3ff83b920aa15647fe47ff80da1ffa03bc1ed089a01b403b87ff9db61564765407792221c241048fd903da113445481bb084601c42d487ff1d8e101c20290191d363a648159051012e0d4403b4ec79efa15647b447ff87da22a40dd87090b521ffc22e855901ce00e40dd807100c6182c2c68fed1fd23d747f347ff8ffe40aa454c06f1fbe15647eb444d83da08247ec842312220d94038806f089a0ee47fb87090ed23f7c80c8e9b1d3206ec4548f7d080a41441a885a92056025c03bc26101da0ee403193731002059403b92fb02220e9c008821325c522a61b2876907da1ffc2d4902a8fff039c01c80712032018c00c80251eba3b72226c06d07da108c038806f00c63b6c7638ecf2066100420381bb1db23aec1a8844d1dbe167c45487ff101e0f3c26e84e911963b22226c0db019211b403680711d9e018c99786a11dc23b44ac392fb13c507b61048fd90846244403683b7076a3b7c805838503da151c9248eca83db01b4819858d1d9a07b40378ec703760fb406c80c900c611343a280f1052e3b423a2c74508a511362269024a067024404b8ebb080a3b62812c06d00e23b3c0f281ed00de3b1c0dd80630eee211c295888b0e361a1c06d80d900da166432686831dc1402e7ec83b71222009c00c839300da3b2c802c4c71ffd3f664888fd900e63fd47f2c0d701924fea7ecd03912213b4e1189200945719342d5474f8e9e1c0a496c07300de1b2c36284c492531934194957c9223082403980270032573cb12838f080224448188a2b00e646bc28d8929218124460368ed30412108cae78027003258941c784070802036c064807100de018c1dc8fd9125a46ec849915b1f9a025c0dd80e71fca11b4488918f26e60594826491180e2456c0379093004e00641c784012376018c34f91c32c1e09bcac38165122124b67ec83b92b9e009c00c962507260d947f2892c925314042748928925b584c4928941125a1c0c287900a9fcb133cb074fd98772573c01380192c4a0e3c203840107da01b410480db019201c403780631fb240448198f73206e06ec01c80e7278a40147ae90250d4211b42ac818b2c2251d446588d909d23f92b12d5cf094a3fbc2ac84cb22d5573eae790352c4a441aae7d5cf00da0edc769ced32c4a3bfaae7c0732062573cb12c17b2099570636786c909894dce076826110a64b2c3aa800300f54d0e0f4888aa3af099c97f50d581b2035c19b502184a24354448501791664c8a7fdc251260d3d7613081e504a24b74054839d0eca4c3c10b45a381b201b4012823d0b463afc1238ec08b4709241288f1284133fec104806d2042168c2a982c11e75168e810820900da405c2d18f5d1e76) (q (ReplayFast.packedGroup 6 0x25260368949076225c421284231e1a3c3c7858553265d25260368f029283053c05f893d0b5207840c3816500ee25044a4841d12e3042c038806d00c63be477e8f0104c206e416792df20ea56024a4c06d1e0d25064a081e0804b01c40368063101e1cf41e8860d004a25240f481e71e212526038806d1e360794789402581b2009411f4941860a435242ac06d00e23be477e8eed2b0209840d98854927b024404a80d900da009483a823d1d81233e05f81e1030e3b22463c78302a12316164951690ab042c96547ff81b201b478183b1268e3c3205fd0750ffe053c1dc83b300ee00ec0f0818702ca01c405f90e721c23e5ca1a88c901ce433c1f687692042437205fc5a90ffe07840c3814f00ee215405f80e701da3e6a05fc8c908020fb40c381650216036c06480bf27661d543c08edb118a231c7d486870aa611b2464c0db0192009c00c846709aa0e3a462d3b30eae1d8c01d88c5015102fe1dc803b02163e6c87e80bf286a4342463c3b90076042c9d982610eaa1d5c3ae92c30f9e0a444628fab1f4a04dc04b83510e723e52462c10b27661d543c094770eae4b0c3b183b90076008c01280bf014e09240d388c5026e445493890f0918b434ca6090a290ab1ffc0a783b9076601dc0f0818702ca042c06d80c9223a43dc38493b304c21d543c0880d12823b6ca3b90172236443c4a485530e5a11b488f8687084a3bba3ffc14f00ee07840c3816507660edc1dc803b021601cc038904921ca44b43ff8fa7286a02fc86b47ff80e2439401d87ff21ae04dc3bf85a90eb64ecc87d47ff80e2439401d806303ca3f7c20285a9225243ec04b83512a564eca05fc1e50122039c9a987550f024b5439c8151073602fc10b45d7905a12521e7c16711a10b4e0368999119d0a7642887f283c3078403b812b2c22059476641e1829e01dc0368019004a0f3c42a8f39075e58b479981e1008e44fc78b41e183c2231c03683cf00ee01bc772810b10aa3ce40a78417075e3ccc16981bb0bae3cb446287830ffe58b40388f1d01b2032403188c9278a3c5c0f2873d06a23cdc2028ec501d64b2c49e829c9193035c06484c703b9078603683cf10aa3ce40a783af1e661ffc06b80c9004e00641c781e109aa075a463c3cf00da053c42a8f39075e3ccc04888c71d8a0fb47ef45d780da01bc77280711e3a009c00c826101e24b2c4c488c707da0e3a169c7ff079e01b40a788551e720ebc799962d076a01c478e807300de3cec2aa88c902622754169897105f20c6c80b89d90e5a1cac79f82ff0b4e1b342ec89d085a704c44ea806d1e7601bc77280711e3a01cc16782d31e62405c37e89d9112a1cb439588591e7e169c4e885d70bb123163ff83cf00da053c42a8f39075e3cccb1683b500ee01bc772810b00e23c7403994771e623b6c79d8555119204c44ea901713b21cb43958f3f0b4e27442ec86cd0bae0bfc42e897111360b4c37e4855918a1ffe03683cf1dfd1dee050840e879f053c06d80c900e60edc1dc83cf01ce1deca9a91bf1f9a442c20387f78ab2119a3bdc3cf01da039c0a783b707661dec8c691891fba3ef23bdc3cf01ce053c1d980db01921dec350846908da1fdc20387fe8fef15647ce477b879e039c0a783b7019200640558fca879f01dc01d807b029e0ee41db80770076036c06c80c900e601c40378063004a1d543ab87f7079e54d48ad9093237e21542ac810b08ce0fb420091bb083a0d441e88ed90c1a08fc8bd43cf8eaa1e040a783b700ee01bc42a83cf211e042c0f085551db646f21e7c77b10aa1d54406814f01b60364064807100de00941e790770ab2119c236932f08021a1c3509095211a420c21285a704ca1954309860d047e41fa1e7c7550f0201dc01d814f01b60324085855908ce10040a88153017203040d983cf1d9e430a1e7c3ed0eaa1fdc3fe875700e2018c1a883cf074e1cf426e8213119642d242ac855029e0edc88348e18216054242ac06d00ee04ac037818b029e0ee41db83b301b603247f3846708da236c8318fdb0a3621542a78895113a216442888e10a913f9e037855320c63f6e03b87550f02042c8848edb837605423bdc14f076e0ecc8d487ff029e0ecc0389151076e46a43aa880d25aa036c06c80c900e601b4012846d265e1a1c35091ad231210942d3826525fe1954abf9174829f035c06480731db61dec7ed814f2c3246c42ac81dc829f3b6c0398fdb0ef6053c8da83c1236223162ac81e0829f01dc03780731fb6422c0858edb02ce1dec01d8fe7236203bc0a787550ef24d4c09b9142829f3f6c76d807700de01cc8458167021600ec3bd8fe7236203bc7f48555236606ec20c88c506361e040a782c92ade01cc038915300c609848114fe983c21dea462c06f00e6422c038915300c60be48ce826d059e231496f4fe780de01cc84580db01ae032403185591fba119c236932f1f8e100435091b70122039c8d7807b23160994210875510a606ecac84fdf819200640564137a78a123c09b4fdd80324e5a7edcfe50ef53f6614583489faf15647ff4ee19dc20ef41df91ee9dc347541e091d89dbf1b2c3144edd8372258a3bdc0730ef616a487c477b80ee01cc76d80d700463b74039806f20ce042c095900900e21dec8714edda0ea3f7276dc07300da3cd47f28f049db302540f4873c9daf1be41814ed58082) (ReplayFast.packedGroup 6 0x9c10484db0e124472013c0bf00ee00640b388c1029e0ee41d980250aa6009a031c54700ee00640b3814f07720ecc05f810b08463b6c263878b099a235c42388e30a4e052c381402780e2018c88d90e1223a06ec211876926e643da00cc025017e01dc08581e1029e01b400c802703da07ac169843d0ab2154c78187ff125a0ec477e81510222541c22e860b057e1652088c06d0ab20442169c025017e3b3476441119d7a560408841ed80da1c244aa843d1fae05441d88f0283d704ac4e9806d0e12132409889550a3610f44968ec705a5009e01280bf03c201dc01381ed09b604c40f5851b125907b6095820883d701b438484c91d8e235c46f858f11ba0dcc2f08f50804f02fc01384cd11c5009e05f80250e9e01dc085814f098e235c3818895105a009c1d7841705c6151c03688d90a5e3d3c0dd8e98804f02fc012874f0e06226c405889300ee131c46b86d31182042c0a7807100da018c1e2834d0092124c1b988dd03da239436d81eb1e42154c01341eb8e1a48340f5874324aa3b6ca3b928683db02fc26388d706e623740128535004f24b40f68594804b02fc03b83cf03c2009c38485db004a0d9476583c485c714242398494822301b40388ef904c2024403185470aa647c40dd84231da24b8c42382c9059e14ac780871b2aa1009e01280bf03c2053c03b80db019201c4036811102ce054417184c9004e401477c8f090b3e27944ed8385098e119a013c0270032114c1c8856b2a01114e0b382e3093e036c064807300de01b41f686f5098e13148b58f09080211b47788f0685c7009c00c83932c3e0b4e038806d02a20b4c2cf8f211fae3be2169c9c5025e23fa0a8c06d1ebe3f5c7864111822213240f081110e0e00941b280bf00e601bc46b84cd11b604c4287851b098a11c424a882d026f212c2a84111817e2304012836500ee042c0f0814f004e006447186d305c60e4c1c784db11ae04dc94188951136224c416880b0222239438682d327c2237c1cd839d0bce0f1401d8151037606e480b41518a8e01c403181510f061e2c423873d08a63f5c200855321ce44bc89581eb09ca149a229c07300e201bc8b4912d03d6155423884c485a7009c00c82e307261b1416942e3817e009426388db0a9e227442894830aa10b4e2c881ed857e07820a5c8950a1211cc2eb41378db21b749f088de822301cc03786f10a6a4f8426295eb08e22364284849481af1c7c9079282804b053c1db80bf00ee0784095806d01ae00947ff96211d7a1c242d484db1dfa3f7c1f6840529e63c1c04b835102224d8477b4111829e0edc03680711df203c40f096210e123a4474983b5082e02fc03b810b008e079439c860b0222207c34381bb1202114a012c0d7029e078403b80251fca0782012c3b7019201b400c8ebd015a0edc0369621004a011ca1a8ef6804b01b41db8ebd080a3c1c1a8809707da01c477c96210e1216a477e826101e2105c21e810b00c60094936858d1dee0794307873d02961eb410a4025812e01b42d48efd01e2151c305868708a620849b0802481af053c05f807702160784020813701ae131c013801903da028421e840c81af01dc0a781e1017e04dc0758041076e01c403680d705a60fb41c2916b1df2588438485a926c23bf477b826105c60944488868725d90b8e1db860b2c410b4e06b802700ee053c05f8041021600640f6c3910afe02441db807100da45ac77c96210b1a16a477b8efd03ca098412882070f4e4b5439c839b042d035e0a780bf076e035c05f8ecd00ee053c0f080bf026e134c01380db076e01b400c81ed07220f8c2c68ef7029e0edc03680711df203ac03b80a101220ed420b843d0ab616a428d84f90a623bf44cc8eed04c2240c48392ef2ad60ca480b41ed876e01b40388ef9026e03ac02080a1087a018c1f683850ab616a477e93611dee07b44f782d283db079413089111eba1d940a6931e826f0edc21e802700320e4c09b81ed0b0e3b342ad84a9096221320f6c3b701af035c06481d72c4104de26d8709278d02fe0f080bf030e01c40368ef9029e01dc0f080bf05c604dc0f6818702ca132c30748158e961c0a307c02700320e3c1f684170216036c06c806d00c63c1cb10809706a24f142d48ef71dfa011c0f280f104c2005c9658807102e06ec0dc9587074e0f447858f011e1e16643068ce083db009c00c81ed09960e4a0f6c18700da3c24465818702ca01cc038806d11920fb41c288c70ed24464343869f08ba174c0f68e931d223c1c7868f0f083a0d442cf826f138a274440a850f0c1e233ea9f8550918f01c40368ef9014201b477e8f072b02098420e88c7036606e47768f0100465302463c06300820284048810b00da008c96f88c7059e1d8c78080a729822662465c18700da232c7ee8ebc9197061c0368f08826f0b8c0138019026e132c1c748558cba174a09bc5a905c610141f68855017e07840c38165029e01dc0368f091dfa3af420b962101e204dc0dd81b31e1627bc7764137808201b40388ef904c2042c03188c725ba4b0c12881371ded215620088c885c702fc0f0818702ca01dc0a785a9119e24f44a08949021601c403680191df23c0c77e826107620b8c2a98f0b0376108c96595810806541a171c06d1e1a036c06c80d70192119c99784031e1e109442a88cb21aa13e419e82e30e5d))) (q (ReplayFast.packedGroup 6 0x2bda9b0c8712697225c85153398d961b1c99c53458bda2da29a0c50714b94cfe558850715654ce611085d88dff1b4c37f53318bce239488d532f8ad617e42c7532d8dea1b4298fc6330c6e29ea936c63324d9385e70b8add0a222bf270bc5190a26385a57dcafb0a22144c56b4e138a32297a57dce130a322bea98bc47f00be016c25353059c62142c6fd52ff9c6e142c7014ae1a5fe141c2868ae0a5ff38b42898ade8e971d2c37e52f78c66558caf652ef8c8221ca976d5ed25bb572c42f4aef8a2e2bba703c5090a2a381a95dc8451009435686a83e6a54f0dcc24a4aef8a12143c577526f885249ba708c5090a2a384294ac05f07254a4623991aea4fb0ddca7c4e058a1214542878e04a4e714242878e5ea4df11741f3526d8c6e3082826d1f12099425684a885ea493165c2c883892999487618d9290a3e34d0435551d5ac06402a8ddd3450d5546ce37b82fea35f1b5cad051ad88ba156a8c4c5fd0e1545ee22e86a2a2eb1b9c397516b8c8a58028a1c6450c2944ae86a83e4a253015c058511f8bfe1a8a86bc63321ad435607080cf21a9446e2b2864f0c2943ee35190f78d4a09d4872c105052d4386144843d0d55386e70d86410c7e312270dcc770c86386a86bc6370c6a311a86ac29721150ff640e83fca1a30e3c2ca50c395d6146470050c186524e1a851c5df2be94256419849ca127422c1f2508d8ad617e42c8508b885210d4354508388520f9283ad4ff093941a637a85cea0bb0d6c21883e4a0ab193cabe504d886a1a12825d37d117d273e23989ce934700644d150498e1e15843199047a49e1612822c70f0ac218ccb0050438d361cba820c6f10da140e637485d8a06f179c5e650338dea1762818c18f158d40be38688cea0570fac2148410a04b17a42f58deaa0470c7479f502186523cfa80dc1130b2d40660e4833c853b0a741a44fe18c723f82807d33f2505403631994a6a0171b8c1948720a0130d8c1f549cf8e1e159436e89ce9fef10d413f8ff6a00b1bbc2ec4fff86c60d542c74ff7847e00cc1f54fe98bc657d27f3c3650b1d06960e381a49fcb040c23648e58db623944384fe18bd23f7e4398fdd912a1c0a7edc7ef07d53f5e2fd856b1fad39362af85dd0c7256da24cc5fb093139167228e4c9faf1ba42e74e458c9a39127e6c6490c9e378a723c6490c9e391a7dfc4890da13ebe37394489f5711cca52927d09293ea6244815f29d93e960789364909320dc4244701825e1c027cdc0dd03bd11be23787029c97191c725468f90a21fd42a8868f069122ce45992829f2f1594327861c9f2b21dc438861a8ed31da46f44f5d81b200d27a7c649110d3cfea5e92089e771934abe4f37837e038a796c70f29cd3c6e3868873112a4c8a78bc6311d013c4644a86fc9e1f52aca6c4ee58daa3b92785c27f0d493c1e37387329de306fc0ee4d339a66193c69b4eefa6621c82772c70f0c661584a734ed99d1618e473e4ed58a2e578a6cbc0ef1b2d1e6613187989da314649a54ecd896a553a3dcc1b50f71009e2ef802694571b845154ecb81de4bda764cfbf1f5d278e04889e29d8f03c47f04e9980d2560a749c1bb29193a4613494989c471094a3f4ce1837251524f7c26d2671279620d92ba8e9303bc3a447ff887a1ffa488c10d1da9010e021891093c301a476c478d87721e324edc1b713c1276631995ee93ab03aca0049d184ee55ea4e2c0eb287908de1348236916b108445a48b1883a22c2457c1bd115d22ae13588aa914700e445148d783f6235a4ccc18503d907ae0e581ea9313072c8074971839a33da4afc6312bc925562ee956692930a0caa3494186521c8a49ec1c527a522460738890822316cc088492d84fa499a492c64312bd067e0e5819e920f1884939490384f64872480c17324b523fe2d3873a91cf11142a448e5912e1bf2471c5fb11bf12bc2e748dd83e2089246dc2750455236613a932c91af0b6c11448d183e208a210cd6270431232e36685d48d331a64aac8702919303e4057473bac4e1cea3eec1e90fb9231e29e950c9017142440548c19182231c31d86391c35231e4608e7b0c7e3892460c6310c6a18cc70e480b8a2e145456a47078bd61c1a3ffc3b71dc11e9e3b48de70c8e37b23b4c64d0c9237823a7c6f70ad6173a39ecb8f0bc62e2239ccb870e0f17bc5e9467d86ee0dcc5bf42098072082233dc78702a90136079804c8c1f07cc10745a988fe13fa2a7c1cb29bd13962869294892715dc01a44538db64a9c38f43cf8b6e35021e2c1f924dd0b4e02f820e8413039caa0807a83db03ec04641eb886613e42a241e1823e4c5a0a8c57907ba189a0a7c03b01da01ea0a5c67b01c219f2088c6c50d964a7c06dc275044d02fe02c80aa80ef014c04240638c7e160a013c6dd0abe57ec37e40258b4e388a00cc025003207840a78fff004e0ecc036806f1dc5009e0f080251ffe01bc0368019029e01dc7718fff00de0edc83483b9007601bc06d80c900e211b42338fd70d0e0fb40138fdd20ba41ac7c28769286a039c830905b04a209849768910804f01bc7eb9064804b01dc26788d1098e249409788e68033053c039802500320ecc1db8027017e41242aa901b0376018a05fc1e1029e00641d983b70772009401391df0e1201dc05f812b13a5009e0f08fd7017e01dc00c814f07720ecc01281e10256) (q (ReplayFast.packedGroup 6 0x5b4489a533da67a3bfa6a4c7130e1e3522943c7110e2634c268ac6430c6e34528b8c65d0c5145be4ea86a6a26f1adc94351358d465094b414fbf8dea3efa7dbd6a92d853ed60e1969903bd3b2611796b89c7745bc7da91349c333b248b88fb704a244da701ce031c76145470c56c9813e5b225f5c32906462faab75c32306295ba6b4095f0adcf143c2a856e5818e034c14b56e38bce2f72b70c273048157c624295f0adbf4e7c28049d581c22752b6ec27304f218a2b6dc56d211a1974ab88628adb309cc11e56d784620c4ab01c0cb2c055a0eb4196850d495b5602f858eab8f17e4ae356d3ad32505aa12c10528495b46b42942c93ab033c14b4045808a2752b67c1f304855b360e3811f02c55b2e0e49210ad930d5401a56c78a36405ab62c3e90ade0d542ca56c3a9aa15b4b4590d1803e00cc86856c1883e479ab5fc27d047d5af61b083e2ad775a9caf7d68d2bdd5ae63228628ad6f0bec0bc8302ad6b057494c94eb2d670a0411356b1886e0eb2b49d69319155abe6a7831d19cd5ab63698fdead570c8c1a256a98ada535431681f32d155a9e15495f0a09f413c77f56a5891204a2b51d08b07cd5a863218ba0ad071aacb4186a485af1b6c16b94c8ad3f2e3c5e48441173d59d637b96810da159a6b349674ad3b5a24368569b8646323ab4bc6d72d2d59f65a78b67063a2df259bd67d166e2ce2b0fc2432d165352939d61f24e55a6606680cb06795a5e1919592ad2b18dc8d756939d1a08c46a75691876a0f0479a568f895212c4926568d8df23efa4e7c6d3139d5a2e316866304795a2615582ad00695a061579680a72f01649cb42dd85ba1b42b43c4b9095a1b42b42c0cd019e1a12b41c42f08cd5a061588034acff10b4233567d86520cbc5a8491f8032247ab3dc283044d583e36d960e81af1b6c06b537380d24dcab3cc6b5092959de2889672aceb33e41978cb2ace711042a84e038a1e144470156718df2122415886d0acdf146c22952998df24a62b36c6cf05f553bea7784da9ddf0c8c7778316a58f059c963566b86460c4a516c31d14594afe0f292be994f33b41978ca6acd30ca41918c9eaccf0584a76566582360474368566383860cf2b30c73d1719597e38491a8acbb07a43dc565b86463ceab2bc4432cad596629b81610989595e31d9508ab931b4cae452ff8e521b42708ce1125fd0a6e139829a87af1034a4b83d72495595623985092b51594e37a85d08413094410456518ac21852b27c5ed0bd22e32b26d52b0df9592e28d8940ac9309dc19f56478dee1742b22c3290685590e36a8fe0ac770ddcb1d56418a6a57e2ad4d5a9111158feae88720ac7b58f4284850b1c0158f671a85151c1d58ee1b98daa88bf0ddc1b98d9e88af117c22b80e2a91b1c3c285948cac731bd436884938aea124ab1bd37d006958d61bf84a6ac6711f4253963180be0e44b17c033041d22ce36d88b288ef11dc2c255638a36558aadac6332b6958b602f93f0ac570f1c2764c858c8218cc642474b8bd20a2c3a556278cca57e435293950d4511de42e8476ac4b15043974c578c8218cc62b55b58dfa486cada562186ee0dcc6d451d5865219248ea4527818a210c2935273a4e638ea4aac85b12a9587e28785071c6d4626a88928698ef1bb4183918890c331dc31886370c6631e23e3c70f249e57b212cc2590f8e2182b0dc50f0a0e36bab09c28b2aba21cc9e3c31b11064f1c94056118bd62c82a78c4351fb520f6a52883d0c294f2e03993caa1af53c41fc4e1ba1ae386a824c6d520914bb61bb92ec93030a0c4c043f387e61272b07d283241e1c8234cc4490d31580e06f846691c715ac47156018c8a146c8ba55ef890e489a4dfc6d7119d242e14589bf2452191448555e5890e4102951c3c7254526fe14589beabc70a2c5b755cdab9a20aaae7c43307cd572e24386d0a87b1924a1e488585162212ad4c83709dd569e18d8f06ab430f2c90b84f10d7a146c30a864522e956461b282e2ab071924805558186de4a42abdc28b0d2955be1458b70aad710cc1f255678e1e21caab1c6450e5d55662b585929c0b146c3994df79c0a37daaa8c51b2bf1553eaa786430c6a315aaa7cdfd0c6e3102aa3c47310fd3b5e0ae8ed6aa83007c019838e9c5b11c4a8f4df79bee14442838df49bef37dc2858e2caa7f1ad48d7551f8ad6547aa9ecd9d0a2236c2737c70f1cdd385623995a6988b385431a86371889385670a864318d954d604c809f018e0354ad44fab8a123eaaa95c6db0dbe1b7466f5515886610d48ba54e78aca191c30b54b78da652daa6cc47d2081533604b953ca9631c443878e6ca94f227ca58502ba056103aa4cc273047d52364448837242d520e1aa83e49893312431a86370c62312a712ce250c6e18c46434c4da90618d431b8c4ca90732143218e26a8ff580c39054558ae215ac6a2543daab64c8aa1ac64d0bc61a4aa00d00b0652580a9fdc6490c2a1acc3904e6f8e1a1c4473753e18e224a429e9c8730fda0d229e3c6450d294f161b1858e9c4b3a2c31e8c8498933124712864319054ece1aa83e8989318ec31e8c489cf739ec2f485ef1bb539ee73d85ed1bd131de9d9863d0c7231da9d9ce7b0c82320a580c6dd0dfd06a628981a894fb2c043208a7ca21343fc886871d22114df637b85770da139769be8e5d0a1a2bf29bec5070a26) (ReplayFast.packedGroup 6 0x1bbc2b997beb003034c068833cafff24e449985e112455ff62428504aff70e5ca26840c9a370e142d194e0953b1c3c31a851910e52a6668d8a9d0a1e2a6268dc5130a2e346a81ec03109162ae6281903d09f92ade55c8abd1e762ada6b7cd6f0a262aba57ecaeb0a1e2bf268ccd190a1a142454c4d199536145c68c57f9aff234942898a9aaff314342838a9c9cbf2be42898e5ea67f4cfc289850d1af15fde288851915395fd604e809f28115fce29e93d0ac7f0c8cb1f96aaafe3144c43957ef82163b6a0a9c10b02a54e269c4974a88f74cac851401788f6005a42bc8570b055fb6203949aafd71d8c05357e983722382bf3c6392fcb157cadb572f81de5cbabf1c1f32ead1f1e31987c6afc319ac9b554bd8dbe52f2a24c54128911f2607887c8afbf1bdc18157dd8c16594abedc6e30e1a0cbcad857d98ae618a2be9c65f2fa61a8abebc58f0b220ad402f820b0da24dd42468034afab17fc88f97d3af661a92be8d77f11b61a92be7c3072a1d5f362b9866f0c515f2e18e97c98e2648a2be3c36109ea0faa2a7c5030a9e13f2aecc3430c8a5762b2fd65f23bd5f16a7c8f10af871b442ec82eba53e0baabe0c6452b755efe33785cea7e7007c9f942eb85020bac11257bd80aa02c2471c8e322e95c16b828034ae4319942fc97210d455c5621d9714af7719bc8ba57b98de2150c39957b78dde19bc2e84809890a5af21e1c3c310120b8abdacc2b18463cec61357b3a2ea4e5494047fb869e0f443fd837caf63015ca8357af865e0a9418951718ae645c2bd3d7a71f395eb608c811d09fd5eae22e8408ae371974a44566d813a09fcb8d53fba33a167c8a750bd84da086a6cac6c72cd933d604a8093217932be6ca8cf5065e32ba47fc42511fd4b06073807e917709fc11f46af8e1e18c445d886d0c2a4fec35792c0917722ec41486ad0e411d4e900831d0ea55746ae895e0af531b5c28b8872a15717a43e34fa1a156069c7d057a7834e429abd2d7a517a62f942ee8bdaaf4b5e945e885e317995e962ef85e917b15e8e30989acaf4308ac113979f85ce4a7abcec03901495e6eac7823caf3310cc66e579786b20e42a41d58f24e1426e1a8841d0741426601c807ca12f18f431c8c34a0f310a4a41503f854a0c5281ec1cb03391f2613287c91d8d40ee7ba8f651ece3db43c28f6ea027097c14a5007a026401c81d903d2f2e40fa839d079212e426c84c90732f2f16042cf8bccaf2b03fc046579395a22b1428f8ac2af2315ac2fd8590af1f07e413d8224aea35d44115812301ba058abc6d4a107425e2e0079789802a222abb3c63d0c6e19522c9d7670a0613fc2c9978786aa55aabc2c4270cb50b66033806905b15e0e1ef8502af0314c427f577f850608aabbec517296d4d46076935100fd5dee20a8450aef3144c85957778a2e5dd6097849caee70c1cbb8c6ed0e155dbe2b596bb21195db62ba83a90ba95bbe18282a92dde5ad2acec6d52b3a1acc3589046aed71b6c38694b6aed31b74327871eaecf1b2c27f850306c655aabb2c835105a1fd4425834921c343842a857638de21cbc29e976188660f8abafc5730ba15d7684586610c4d5d6e2868872aeb31b4c28c8f1a9fbf1b4c28c8fdeaeaf017cb6456b5860a5ad2277d27f09dd569e43990b30fda146cad38344aeab169c2ce91b4aea703c49c7536380ca4d8aba8d29f04515d3e2df9230ae9b027413d80e2ae9710741a8839e8403090411e82010c4d262608f8988ae9306ec0ab57478ada18a290ed21d0d515d1632f86a4ae87197c3144809905a2022702c31b1c095d06076807e910318ec44051a3a346169c8ce573f8c460f92473c51111cd4c961d991de80c7493c0315297a64a4a5ab9ec4850a7a131223bc64108ed5cee0b38f0ca437544c90d95f4ab47568c37e5739854a0c7416a57378d9a0c0ab9ac5a30b295cce13f9731ab1e08fab60c5cb2cf53b2e20b8eca9d8f09947634e91836a3a42b28c51b2d812bbe319965095c32bbc5704ff78c463fdaaf6c6332bd9010e0748042a50f1c349434d498e1a3522275c71109d551660da9458a5eb09c497a56178daa585a96fc06725bd238e37488e2a5f3169cac392f904355cbe1de803f00f95cb63d8875b00f6001410b48cd81262332b95c45d0cba0f92977c6d525dd41d636b9074ae53142c3d257278a6a156ab92c05d24d20522b91c6e70e5e0a1478346798dde19e43985721abf219943ea85f9272a1a92b8fc05d071d5c7629c855aae37040c98d5719850a0cdab8bc30903ad54b63978733050a54b2a5ed4bd0df952fe14583468cd719aca5f479f8a1a11cc09784970f3e1392b8ac2792ae95c4e298855aa37746ec35157118a3e1c8a340c0cd019e1a02b87c62912061762b86c099013e103ab85c09b013e140ab84c397289a1022b83c15f05fd5c16b40968cae071b1c3648128ae0315bc1c1858ea84b50946b285151ad91e660748798adff165c2c8856f071d4f8628493e09ebb034c7ae56fd8b921b4224dc4730935286e1918a1a9f6f15b4a828fb6adf7074419e56f9acc6062aa9ed53d0a1e14546d056f78dee17527cdc0cd1f355bd60df9210ade7167c5c456afad5e366a868c57121a1572e37c95caade35a1435456ef83e24a62b76c2a92a415b0e17486d0ad73198cb6e86a8ad0714bca8654258a12142c6b15135ad06))))) (q (q (q (ReplayFast.packedGroup 6 0x59c8034961940a28244fd89ab13f121364b0884d1fea438c877906702ce33824b0c961127324e45c8484d87720ecc88e47858d3e198c216868708c2332c06881d103961e1430f884c8f0b183431686cd0af215ec1818129006a0afc01b8d0d0f0a43d48698d2321d91e163c290e921b63fac82f90a501da0b3c96347859b421e1486e8d23219d3686830905b1a4703b49754785859e1e147f189f69a1b3be47808eed1df61e147714ccb8a8a5b7c07149cb8262154c21680191256272c3524c3f8dd604c487b870b0cc6197425497a0947309d414b49cb820a59fca23854527020f7c31549bf83125e524dbc5530206061c0e281de936b1bac160870a93571c4c4d586e12c7d26ae59a8e0317622e8432189be934f089c18149a581fe4d6a4a8c641245124e6194969a921f332c691831d1aed1ef6b6e86630d4904c626681308e3f1c7c6d0851915891c7e2898511157d04c6098851b0dd6134426487bd0d5624ac38f8dd724e60a2414e8d608e3f1a8c32e8645121e24e451c8dcf1b7e1b8423985090e3e22dc4168497025e2b1249cc6a30cba1914b0d95110e3e1b8437192ad1981243e6da8db10dc21c7c45e8851253a2b023dec4c9127250cc09886a30cba191428d892b0df649aca9e87bd121e26ac4db899d134e265437083770c7e1c7ca7c88b68f7b04c4264893924d614fc35586eb0e1612cc25486a30cba198414491f1003224ac07197a112a21ef214ec29d0a951ef637587bc92c354f44d247bd856658243de4951aa7a191428d81eb2d3225444b089a59ac2354c60b8d51194633a436b86432fb525864b08dd71b7a30fc6d68d0d15a21b5c3218f1492c3582c59d4951ae6e1b44157968a92731a8c33091f10d56006449589a512a2072c26480e301ee13340f58545081a24e24a8c4cd0d461aac1b281310cba1914144851b1256258426489511dc21c7c45e89cb10a226d46d8495192a23b866eb8dbd1b9649cc171882d1096152a4a8c6e11b6a370c17188351ab6254468249cb917a214445b882d05c636fc4dad61b0a9522e645c82e292c31a8c33091f10d5624ac4b04939871a1bac2b697d70e1504c635589cb28f61a8c8f886ab0cba12bc49c89cb1dc23c941dc83b5136a07440e58f4502623bca7a8c323193504c626481311e42167c13682cf12d21e243c592bd100e1f7410e8f27002a188c1d3841d1eb526d6351865d095e24e479283b507721aac4e589a50cc247c400c892b0c1a1324071813101ee3c842cf86eb099a1c2c4da854500be1374a579589071a0f7c7ad4ee1896612bc49c8ee107720ed47744ee1896612bc49c8ee1076e3baa792c0190d4619848f886ab095e24e44e589a52aea3b841db8f0c9dc31aac35180190cc247c44e589a52aea44b24e5c4af1272272c3c68dfb23be0ecc7af4dfb876e0ebc7a849cb8d5612bc49c89cb1bf646fc1d791aa9bf70ec41da91a8939703f44d1c189011924e649c80190d4619848f886ab13463d6477089a52aea449a4dac9b5057e52ba4dac38d07260d5420649a5803600b4bfa84c90725268e49c86ab01fa02340c491b492731aac49c946b28f606248d283bb236124e600c86a30cc247c435588eb2aea24e4782496192c20f7c71984c9133f54141c64961a59e4e7a49cc3c100321a8c33091f10d5623acaba91228263565ca578131045a007c019839282631bb4385822711ae007ca074019899a24ac37581310a36268c039806f003226d428f84c5090a267a495d5ad0cbe5f4c8ba86a30a36154c098491b8a2e14646fd48eb922a246c48485db121e60244758961125615fc06980d1013e027404d980b127218dc11888df129a0cf4191917d2172138c27488a692cb18d4a464961921e179c49148df8ad61994afc86ef11bd24ce23e932c91d7246c4959809121e24cc2f689a50bbe258438886d3013a5ffc8b88889261a245479289cb062e063c4754961813a18cc320896522e225824a8c7f5266523ce479895093975ffc18d83230faa25324ddc30529c526e6152831d215124aead2892a92ff1c4c387897e931f08c41458752931b23ac4848f993015262e239812f092d25de904927b240123ce479898f131a262c4bb88fb8462027c04c809d0136028c7dc8f8f0796063c4bf48f7937226ec47d850b0a0e23da4dcd14b11fb23f428b85190a2626e4ae189c291fb23e428a850f11ef23dcae188fc934b142c28389952b8626924ddc5130a1a26ecae189cab01724ecbfa8932937b0e14b864925937a24945915809921e24fc2f78922b00700a400d8148ae2f60244c356df81aa034404f809b2dbd400e12682492005411636a90449a2f027c04e8d16aabb1b2436685cea7a700e42fb92c110d61d7a8bbc63d2ab90ffe05183fea0af4c349004ff182ce40b27f1cfe302ce415a7d1c5db07723b82487c945300624547d188eb121e246c06980d1063a0cdc8bb93d305863fc29e9c0d1018e5c5a8bbc0d301a20cdc48d890f063a031c14b980b12113e8e2ed96149e2b144c38993d29d8745dc7e34ec19f463fd275fcec11e2a3afc1238ec29e2b09241268f14b01b144c467580b8132027470c5809846225aa465c6c9119516067b585811eed600e3769802b00f027c04e862cb00b12941c958038bb64ab2792c93b121208c448a4f1381a6034419b4ec19d823c4c1288f24af7f) (ReplayFast.packedGroup 6 0x7047b45811896e3de2c07c26f03623da40df81c503863d9c7bf8f7501260b3c10d92e10f6a03b443e92f5a5ea3dc2c05cf6903863dd40e28f7f0e3a1914033980b00f21cd45c8580b83863dd413881c51efe1c7421381bf1ece024c0d880dd018a1ddc3f2887d301619642cc822b2b320b247488f6eb017037c06580dd0d0e48dc7b8868d27523df2c04d3471ef95ffe065942aafaf003c7b783a70b325662be3d78f012a3dba14ac68b05291dc60878093036203743b857a785920892711c26f082610dc21584310cb23dfc7be8f7b078203bc711852508a95bce0779362aa9318a4be34075859201d4035841701de5f5c3aa87590ffa4b54aa496f31eca08647b682df2b323dd4bd38f6e84330ee42cf8218ade701d4beb87550ffa55241dc82e52de63db2bebc3b701de5f4e0b28082aa93105c75d85992a915e9e0dc941481fb03f451c513f806e00f401f8f6b1eee07c489f579982024e6abbdc415069e0f42bb3c18501195d7e1ae83acae6f0efcb6fc3ad06a63ddab6ec30f033147ee7c1868d083603c42cc825d096e3d9403381b9043a3db413d8f6f2b1a211432c871d1f7108760dc8067059e002c40092e3261e004410e400b801600348fd525d8d1a03c412e828104fa3db47b78dd71ed6475c92e90dcad5f02540f48e66ad37097413a82771eda3dd40f482cf2cd308743c38968ac371a347d256099fd63e0aadfc24716411ea67b282f11ee9081e1038ebb01f63da2103c1e7040a172c7bc85b91f02166407280cf007a0ee403f94930eaa1d5c3ae8f7b0f6e54ec3d487cf1ee2097c123951d040e0a4430685810d220d547be840107c954ee0808f68aa4b058c7b25485837606dc7b28f671ed252149398ebaa3ff1ff4867921523fe3de42cc85b9074a0ee47c055119ee64b6c7b554f98b7e54641d6548d80da03f4071546d876e154c7be5415812a09a4400539f82e23dca9a1d3752a494b3e0dc92cd9ee60b947b252c7a5f65d2a962c3af1eee014c8379260a527079413080f1087610d47bf8f7b1ed2025c20b806b21d25d2c40292fb257a200410a81bb036e0b247b294851ecd49ce8748f7101e200f403f87550ffa49cc7b6905f252549ce8748f7101e200f403f875d0f9e1d543fe92730b3249ec949cf83086a5d2c7bd527b9ee203c4132868d2b320a441238f6ea4e74da47bd84350f823e0a8efc0fb2aa63aec87491a5807a43da0fdc1fd03f62faa8bec1831d7543de077807e830703ec04681831ee543be078869108a943a61db83af1d76021c7bb50dd848e0a4286dcdd71eda07c4078887925f62114212806b0f821664acc958b1ede0a04ac68f7503723d9411487cb85ca3dca3e0c3b7084a0e92149c61304be0254a8e82470f824c0443e87cb0ede26d41968292a1a7056c17e50cf85be3dca85cc0690eee222c40b801507a9429604a93429baf417c75d8dd71ee541e62d3842525f64c3c1d09073802a0092837c1891ee5417e078826f20b70edc47f5051880241e2803c1c51efd3fae21284271f723de27f1c2c9067d3ee62578f7e84831a2c2ce82611f3202540068f6f042e09f43da824110fa183432a4f9984c2222c96681e91ed624b47b74f8f837a06d47bf84f91ecd3e2e7b28f87897e3dfa7adc11f29813d46000800d2589388e04b84150ed926267118f75036a06e47b389891ec9388e0d893da99ef105c67b8879101a4bec40f83a12ea60d2c00a834d07da388c7bb4cf784ca1a3407884170caa1964306871b19ee0e8497d882308aa151c0f58f67036a06cc7ba89711ec933de0d8834b249613e47b381b503663dd467b8f649c47099434684172f3255ac27c860d1ece06d40d98f751eca388c7b685a70caa3b1ea0a82169c470bc4453ceed1ee517d67a88ec71ea2166c1da82650d1a03c420b806b1d2a3a5c14888a70742201497d8869108a208c2f985f51c461964bb3975308aa14449778889116e1fa4a568801065a149494948a78d1a09940788f510522166c1da841700d6003c1d2880525f621a44228823100217d432c97672ea6115419685250a22229a7a8c59b076a105c3e68f25a5f60e9277bc1791ee53bb67b493b702e2047c7b381b526ce3dd2771d46d1ed13b860ba8f729c07169c1a68425074d375e0c493129b5b155426245b58b6a56fa686c70f1a19350e320863f189d34febd38fee99bf2ec41918b56995f32bc6a1831d19bd336e66d8d8f063a34fa64ccc99195a0cbc6794c9986520c8c64c4da1995e0ca47a84beb896a12ac3684a37945a2fb4600832f185528b65f58bff063a3052510c84d145a28da426c84d144133c6b3496ae995732ac1978cf09a5734ac12682471f1534ae7c3824920dd348e26186d09a1b1c443898d2a992f325c82883f51ef9325e1fb83ef1ef530fe1a6951a943b00841d64a1b82164b7a410c3ef1396184c410880f07a1272e1f7977a8ed71dac22849b584d654ea4d5c6e912c31974baf48db91b65e3c8b8484d943628723c2c3230652325a098c50f0a26296a00cc6eb0952272c331979b0dd612cc25484d1139604c438589bf187e26dc4da8553085a0064495878508ce5a6409886eb0aa610b4495801909921c2c4da89b7187e26fc4e5865d095e134425484b30f0a119c072869f0c8a10f43068687255a0afc7db8961109a3bf477b92eb1df521361c6884d20e6)) (q (ReplayFast.packedGroup 6 0x276c1878f6f047e188430686d107aa0d442618f78afff3d9cb2e978989fe0faab2ec0690c1a188c99cd65d1edd24064808f7f0846107c7bc8f7b1a474ce46914901897e3de420b8f7d120210747bd490192021184719978589821b4243dc0b71026047c7b381b522fa3db40348093024604841038031018a21ec7bf9785082e12fc7bc5785816e047c7b381b50126081c8be8f6d00d2204c0628029004600dc209972ba8d2038a480c67f0d06187c39386d090f7108c7bc85c71a81204e0118029006e039474b80e3085e3df205bc11f1ece06d48be8f6d040e008c014802f006e3e0cb9580e51d2e038c7be842b085a10a47bc8f7f1ef6169c38e84e9016e21ec4099785116214a6306823f1edd02de74b8f7d085a3dfc2148f7b09d202dc42185290a8e24047b4572b9f06047c7b381b522fa3db40348093040e5cacb99c80125f612dc7bc85a72f120e9ab95c121023e109c2128f7f24ca3de28bec7cb22f917362e285cd0da155feabf83d4adfb55647c184250b32024c37a86d10b663e041dc88a70e8151a6aa98f68a4af00bc1134207a8d2495c0fd82b1040e09c41348f831ede1884b465257a8d209748bec02f0449081ea34825d005e0894a3482071f0609c40fd4971a4ae055a103d46904ba04240178207085e10e421d84351efa3de47bf8f7b12e208b416492c522fa3d94ba49257a4ae5d2a8bec02f28d209744b8822d02460bdc1788f752e6645f2962c3b7258a3aea4b8c2070cee166421a8f7b08763dfc21c8f7928d20974084802f006e08fc7b782691eea0d044b882c92d873a4c7b24207a8d209740118029005e00dc071823f1ede09a47ba8227040e5442aacc5c32df951a67b6826d1eea099c7b7802f24e14df639486210da14ce621a861f2b094c6e0de8eed05c23dd2711c59d04de085c3da882710fa388a97ec2af26724df28bec2691edd3b8e7ba81b91dc63d920efc16503bd42f615881232d8519ee13c931a8b0305cc98542a1875e4bf20e7c2cf0cf642f20d7d2bd0fb900de8be82a1006e3df474b85811ef206bc7b680df077a0f047bb8f81246212bc2cc85b7096e3dfc7c18f65039e6024137821d119a3dd40e48f66854300dc7be82a108325ffa9d5c4af1ef1401e136821c85430a847b4476d904e113a150c0371efa3a5c15081af1eda06c40c181bf03863aec7b38f75012609b43b64e9781de45f2150d17d0b3216047bc81b101be0a841d6839706a63dec7bb8097007e4d8a150c1af05423db22c0c581302927be01f8f7693470ebca0d45818b023da2456c9a31ee5160601b8f7d082e06bc7b68183037e070c75d8f671eea03bc45641cf8846073c7bc4037806e3aec4df8f72806f00dcc0941cf884e107c7c18f7b06b60f3a01bd815006e3e0406f80cb039e60247c193ab1ed1073e0d78f6d006e3e040d880dd12c603b4c074037835e3db47b481c1037e070c7b28f671eea0b3c01b8e9713de1e2492a8005257a1d6c8038599217900de01b8f6901da3dc406f80cb30123e0c2ac9468806f00dc0d78f6d0362073c7bc859f07725e34150c26d3025073e0d78f6d2ab23dfc01b81b1039e3dec04b85811eea3a6498782a12d8312dc7b242a184da0b3c10a801125c5073e1ad81af1eda176c06f80dd072e49642cc81cf1eee00fc1df807f0eaa4b548eb8f6f0542497c2429730854315cc31185d0839f0e5c200960320ba131c2b9899e806f037c0658feb1f0655647bf8423083e3de47bd835b006e0efc1cb8f770802580cb958468806f3fac7c180b72ab23dfc2118f79039e1d5420f8f7b06b601fc01b803f1eee10041509602839f4b5406181af1eda5b042cc91d7042e086c7b781e3039e3d9416798138b023dd20e7c0dd039e3dfc20f980ba04e3deab60d6c12fff55647bf56c1883e54ce1cb8f7aa5eb03b48bed17d1ed10a561328294a0df03b49a9500780f6020407783bf07723df47bb92331ef13a5e0e081bf1eca4b5c7b3458183863da20d7d813302e06ba0fdd0cf1ee9074e0fd85bf044d06be0e98f831eca3aecc0481ae83a73d9406580dd1d2e08942c082c930163aec7b481bf038a070c7b395331efe3dd40e997489d2f032c00f8e9720de021274bcebb1ed2401c0f88f6b007a07e47b780950362032c7b481bf03863d9c7ba830f04d2093cbff91f51f023df41e0877181de10649b1424f9ede3dac7b882471639074e3c1878b2602201c0e981e303e207e47b58f6f046e091c93c8f7083a7089cb6085990b723de47c0842307720e920d7cf6903863dd40e28f7f037e3d9c06e81af044e08942c0859905923e0c96b842704e21e243b8884501da4bd20d7cf6903863dd40df8f671d2a3a5c0f881f91ed63dbc18789f903a62d6c5298513035e1e8c38c824f16396066ab88f6e9dc33b84042581783063da2c07d3471ee1160606e82270b723e04b608f79044a0b242cc81b10196603c2c08ebb077255647bf84230f963d941d2925702a955660e28f688b033e040428d9300a255642c08a06b01f0374112815b1eca3e0416482270b3206c40aa878b24aa201c3ad906f1d760ee404080070745602e0b2808cb0133da47f5980f1f0203740e081bf03863d947b38f7530163db445680ed01de60247b8580f9ee63fac2ed864501ba603c7b6980b1eca0b94112822b03fa12dc834580f8b3a603cc0acf653027) (q (ReplayFast.packedGroup 6 0x81c08483cd1ef60d047b682cf073a200420a841f1ed23df449e8f7e86830d047b38127024a02147b281b900ce00bc2e6844301c2104c21b8439045a56347bf8f8305921f9c4c2444386823d9c09281270b9a14b21e6c3411ece049c092803108620f347b685cd07590f360428f6502120b3c9c287b124aa14ea1ced2e502ad0d060428f6503720c6c1178109031a0e740cc84dd06820f347bd925f0c1a40ea1e6c109010a3d940dc839d0332081c04a84dd06823db416781e925c625a41e6944a8683025410380851eca06e4033822f031a110c06292552b1a211401783411f061ee42cc85c50b7e54dc7c08f7b0d16184c32a47b9810a3d940dc8729840e042401792e30a0b0b2411443418506172c1a04443810a00bc221894909d70ac4b5244439f06109c2108f7f1ef654dc3669264873b02147b281b9012a019c103879525b24b94062824f1eda0e741419608873b104c0428f65004600a4017803701c60d042e58f83083651a21a0c22d059225a2127c795261e07a405bc2cf0429021610381090062047c09081231ece024c05b834108863e0c13c828504fe0a0c7b88f751ede3db497a830f00d202147bc84bf1efe348c7bd89db083e4b4a042c0b708863e0c1418f6d09d609fc7b781e9040e007413c8f71042e167c7c08069023e3d9c1428f75061e4bd409083410126048c084802f049e02140cc92d9018a108c7bf820f0982501a042c01d016e03342218f8305063db413c8f7104fe3dbc2758f7303d2081c10b80851d7601a497a8341023e3d9c04984dd0a0a1d5c3b7841d082e0e747bd8f7d2e8248ac4f7450589ba02dc2218f8304f20a1408f827f1ece3dd47b7830f003a03341418f6d049e13ac7b981e9040e085c2cf8f81010a3aec0708031005e4c043fc823b0c1a083c1f5857f0b1a3dec7bb835107960ecc01f837c810b05d404244eb816e110c7c182831eda01a408f8f67050a3dd413f8f6f061e07a413c8f7125ea0d040708093040e042401887ad261e4c043c988010476066420e860d09d5110e05b84431ee209cc13a8f6f1eda14143d687290b32475a394c5050f5a02dc2218f7104ea3db41398f6f03d21ca40128f788e5302dc070852d80620eb2282c11f1ece02dc2218f7104ee3dd41398f6f061e09d47b681e906820384103810900624c043c9823b0332183430984eb89ba0fac7bd44438246048401784431eda13ac7bc85cd02be08a2275c4431eda4bd42758ebb1ee6047c7b381210246081c01782e52dfa08a2275c0b7019a00747704443a5ea12cc7bf8427068201a408f8f670126081cb9943d5807e5b7a1a0c0b701c2033408f8f67004600a401b81b7036a3dfc7b48f752486060c4e882811f063aec7b88f6d097e3de482f85811ef902de08f8f6708863de405b81b71f0d02de0148023006e0f540718f692aa60d047c197991ee2106c07280b71eea45f47b6811f1ece024c7cc84431ef20f54018941088870d047c18029004600dc1ea80e322fa3db41038f6901ca060caa990e911fe3aea1a0c037016e3dd4221815f0681130e2598f7e888700a4011803707aa038c07280b71eea45f47b68069023e3d9c04981230242081c018871b0e521cb43688f7f036e110c7bd841f09d20314421852c8887187cbc443d5a2fa3db426184431ede047c7b3812309d63de421b843108723dfc2828f7b1f0606dc274861307aa2ee2275c7b91efa45f47b684c308863dbc2098069023e3d9c049820709d63e0c21d84351efe3dec0db92c5258e2002275c1e90826047c7b38207003a00942d387b5214a201c0db84eb1efe0d442198f7a8f73130c2218f6f0826033c05b8f7522fa3db408f8f67040e00a421593b9085a3de47c18f7f0b4e06dc85244c3806e3a5c7be85811ed1110e05b8f7508863dcc1708eec8887104c8be8f6d00d2047c7b38093040e00743ba88010eee4af497d881709863e0c221843108523de47be85a720e613aa294d2f30ca913ae06788991d7605dc0424443823e3d9c0498207082645f47b680690eee205c261802f047e0f567bd8f830826024c10380690eee205c40092fb0eea211430694d507aa13a47bf8437085a3de47be85a706a219541d0844307a10f562098031003a0f541e9834f07da0e447bb44c3882600bc21c843b086a3de47bf8f7b09d20d44abf40b7a2fa3db4034811f1ece024c1038109005e06d405b881310f64b642618413087210ec21a87771ef23dfc7bd881709d2276c1a8830f0a520f52261c87b25b202dc409811f1ece06d48be8f6d0126048c0908207005e130c2cc85c71ef21ee47b7823f09d618343118f7f1ef6108c27490b88f7306d41038109006207a418790a523ae066420e87ad09ba3dec98083eb0c1a08ea275c23f0c425e12261c029004600dc071887b25b202dc409811f1ece06d48be8f6d024604840848031005e240426184eb1ef6597411f924b1ede1374b6e44eb806202dc2618813023e3d9c0498207036a45f47b680690242048c0148023006e038c48087750f7e21ec3f292d9021200bc74a9339047e1a147b7871b0e4e07a41878e91046e1b443dc819905a20b2c2ae863709d54ce6034860d09821b443109338898702dc409811f1ece024c10381b522fa3db403480310242048c0148023006e038c4808777102e21ec96c8109005e3dfcbff8f7b09d2) (ReplayFast.packedGroup 6 0x4941988f79074a1bd41dc82f2849f036c7b383311ef2137427c88b11ef507ee07e82751ee24bd40428f6505023dd40dc827b1ede025439440fd801e3dfc06d8f67024e04940428f65040e04240178037016603f47c195590a0a08b416492e303724f6c7ba40fd849e0cc47bc80851eca042401780fd1d760edc92b8599074a200c92a8225059214ec0fd40fd81b63d9c09383311ef200c400e8023005200bc11282272cea16cc7c080fd0bea3dc2179c6d10b663e02127c00f1efe008c0148f7d27263da2059c023005200dc0728e9701c610b47be400f805e02cc7b6824f05025e9c0598f6d049e0a040428f6503760cc47bc80db1ece049c0928207021200bcba4878b100e0e749718095012e003c7b78f7b074e16641e2822d0c4a0bcc368439d805e110a127c0b31eda00bc127839d25ea3dc413a844388861664113439d9eea0e741988f79021202147b2824f2e921e2c40392e501663db40dd80db1ece04940338207005e4b8ca0a800f1ede0e9c13d859929d608b21cec3311ef204240428f65049e5d243c5880725ca02cc7b681bb00ce081c1ce92e3282a5f5a1cec0db1ece049c97a8f7104ea5e842cc8442849f02cc7b682c9010a0cc428d80db1ece049c0178e6b045102ce7b4824f1ee20cc47bc87e51f06169c1ce80851eca06ec10380370a5a02cc005821d059225a2296c24f1ee20cc47bc87e51f06169c1ce80851eca00dc409852d08850e760428f65021209cc13b8f6f1eea0b3c1ce97489027093c7b880851eca06ec1038109006e518c96547e5849e3dc40428f650376081c084803704f2204c28292e30a5b0b244c24505805e025404b980b1edd13ae2d38198849f4bd40428f6503760cc47bc8207005e06642d3859f1f063e041278095012e3dbc7bd83cd84fe409a127c0851eca081c0dd8f7302124b2c971816505924ed20ccd4a12f160e9a06dc0db09d63e0c0118029006e09e440983cd09d63e0c0428f650366024c1988f7900ce081c2098435085e1ddc7bd8f7d100e0d44962839e81b73dc40428f6501b63db412782cf1eea0b240cc8948849f3dc40cc83311ef2008c014803712023dc497a87e483334bd42758f8301b63db40428f6503660cc47bc8207021200c401b80e1050a09fc7ba8f6f059e0c3c12787e50332108c20e841709ba3dfc7bd8f7d07d619d42a9931889d7036c7b680851eca06cc1988f79040e169c21284eb0a5a3dc497a8505059e24f47ba452d89d60cc47bc80db1eda169c0428f6504e65a6c7b744eb86623de406d8f6d0b4e02147b2803709d614b42218985859e25a619b8f748a5b02147b280db1eda14141678f7509d62522282c33112d23de2275c3311ef2109406d8f6d0b4e02147b281b30126081c16492e108870cc47bc80851eca04240118029006e039474b80e31efa10b42148f7f1d263dea06dc02f088613ac97a80db1ee113ae0c6844309d600bc28287e489d70cc47bc8085005e10947c1828309d608b2221c02f08860a0486782248887110c7c0852d1d2e4bd47be8f7104ea4d1a296c5991eea110c7c085b30b7214b41988f791f0625a621287e5810a3d9404981b30212081c971452d86623de47c18425010a3d940d9809300ce081c0848031005e0b242968f7125ea0894bc7876f0eee03847b78793100e0c3c0cc84dd0c520fac7bd8351074d110e0c683311ef202140118029006e176c3f282830886240620984172e55110e0428331031a176c3f2828310263d940d9809300ce081c0629255088625a23f2d7032aba173c36581288683049409385cc866302147b2833103763ee2198c0851eca0d041988f6d059e3dd448087e50b320b241038037127a0cda4a4c037066d24f613b827d1ee23dbc97a90a4866324043f28341059202147b28067005e172c2df93292f1e08947c18f811ee23dbc140868b25ea3dd40dc83312b1a0c743e7901292030d0416480851eca00bc01b8feb1f0625247b682cf2e323dd244ccf752a723dba3f3c0851eca008c01480370fcd1f9601887e507591f9e9ca81051eea4ddc1678f6c8fcb0d0416480851eca081c084802f01c2104c21b8431085608b47bf8f7b1efa3db40dd80971d2e0b3c7ba8f73259605949b38f68868302147b2820702120d042098437086210ac7bf8f7b1efa06ec04b8e9725c50d0600e87e51efa0d049178eba86830d047b887e51efa00c424483ad010a3d940848037095e3dfc0dd815724aa1f9c43dc165102f4c2c7b447e7a5ea16640428f65040e5cb47b685cd0b9604947c18f67084e23323f2cfb91d2e00c41d68599091202147b28207021206ec20c92e30126002c7b38f6d024a17323f1d74f1f011e1e3c3807e8f735d043c3c00504290d060428f65021200c41a0827504ee09cc7b68f751ede0eb42cc853b073b1e1c3ee4341804600a401b83cc866300a401b83411ee20cc47b6839d0ca754ec9bb452d84ea110e01797a6873b0d047b883311eda09d40428f65037202540338207005e104c21b8431087203143ba8f7f1ef63e0c3f288450c26261438e82c90cb616641164331810a3d940dc809500ce081c1678331082610dc21c80c51efe3e0c3f28984866302147b282cf03d20d047b881b9012a019c1038109004600a401b839d0f761f8c400823b0662194c7c18279079b54ec0714341810a3d940dc809500ce)))) (q (q (ReplayFast.packedGroup 6 0x194139833f1ede0a7c7b982771eea3b8c7929414867f00dc88c938084e7275401b809f26ee3db47bc80231f021a747c18f7d039f09bcc0b8ebb1d2e416a0d7c3b721ed01d60118f8100ea55dc7be407580ea0366139829680eb3a5c0118f8128563e0c03a8f6d0b4e3de42cc83971ef6605c75d8f6f01663ddc4ea92308167184c21e8421007e0ef464b834f0ff620842bf940480eb166401b827513aa57f2011d8171d7623ac011859900ea3db43129597039e3dac01e80b31ef2166c1dc8f8300fe10d43aa8f7b0ffa5d2a059c2750ca501d601188eb006e16742cf8f831ef209e49e54023804624d401180b300ea00dc3fb40758dee01cc03885db119601bc17f85d31ef2605c75d807528ba3df2059c023016601cc03885db0ba6036401b93e7067e57e414f40b3b02e3aec0388f6d00e63de403781cf1eca00dc7ba826d037208644b1841702ca205c7be402380463e0c47585db302e00dc1ea80b31eda174c2e4938101c63dbc0d78277012a475c7ba930f095e3fac74c8f7e81670f540118f8311d6176c01b937707563de4aae85051efa10a42168f7b1efe02cc9578f6b039e20323f3c16502c502cec0b8ebb06a202cc403875f077223ac01b86f70fce02040b287f68a0b605c75d83b911d6003c74b880d1ed64abc0f886f726863ddc282803f100e1d7c87b43d591d60f547b6862504ea565c7b581cf101a194c7bc4813a53e089a406d8171d760ee401e8413291d0f560118f8311d6605c75d803704de17249c080e31ede06bc8eb92d50eaa0f547bc842504310f56c0b8ebb2e6e605c75d83d500fd172613788eb302e3aec01b80e10826073c10c8f7911423df43448e2303d23dbcab881e51ed508661dc873a804723acc0b8ebb006e008c13c8f7d01c63a5c21c84351ef23dec9b48805257a0864a49803d1ed6565c7b691d73031086601b88eb00463df4c0b8ebb086a3dec21c8f7926d2201c3af8805257a4bec04b843b1efe104c1e08e9704f219dc10c8f6d0b921f9c87b47f7a8c23da23f3d8171d76003c001803f007a3ddc7b592af03e24d0c16482ef2d850866c0b8ebb006e3a6410c8fe31ee91f961a9835b1eee3dec1dd89ca8f5348e4a8c8a1c8f0f10d413c948c8a0b105c1d793d483131c240c4830a83073de40678f6d03063dac3d48f8320be22b475d418384c201ac74b84131bae3e0c21a843b1ef63dfc04b8351258a1f94007803703763da47b281831d765d2c4028807257a1d7c041878702ca14123d4c28925263aec9398f6883f30a247c184351ef610ec7bf92c506a2025c0358e97082607c40fc8f6b1ede097c3d487e590024bec1cf47a98cf65212394cf710d224bd421c84311f063dec11381f103f23dacaa68f6e8cf706ec0de87a88ca712acbd08f728c4b00dc329452d85be0cda012d2d50ffa009400a951a8a0b0b240b14443872e51341af8626873b48cc7bb43318ada1652196c17902c60b7625684b905b90bce18489fc852b3e041038f68849f0a0c2dc95fc840f040c34d842f275107ee1a983ce839f3da40e781871ee5073e74b8f7d006e205a0d7cebb1ed24bd47b88e971efa0394070827904ea09cc7c18f6d1ede16748eb87b5100e06bc7bc80b306a20d347bd8f7708021fda0d7d2f51ee209d47b682791f0616741398f6f23ae1ec442182771eea3da40d7939f001e00dc0b184bf05923dfc38e88af0f5e137406d41af9ed23a5c7be80371eca06bc0b2930a835f4bd47b882751eda09dc7ba82791f06167405a81ce81fb0a040d78f6f01fa074c7bc41af8c8a0f1cacc94890789055e42981b329823d9a07ec28106a21ff43db84210c2603f4a8e8f6b02ae562a07ec0fd1ee1055e2cc83a681fb0a04a9d829681b748447b340b38772546a042c03700e25d347b7875d0f9e1d54406806511d6038c9bb828305023dc47c18f7525ea1a2c210949f052a0cb44da4023820a19ea007c03106623de406d8f67024a049c0078413084a108c20e84171f063dfc7bd8f7d09f20fac30f86d10e4e154c0f5400f804600a401b800f1efe055c0d78f830876038ca348f6902ae06bc7c18505001e3dfc05980fd1eda0cc47bc80851eca019c10380230052060cb8a90e91d763dc49f781fb100a201c95e875f0f72053404141fb86623de487481af1f06003c7bf81831d7602147b2820700ce055c059850527de5d2c4c48f7a835f3da40ab800f1efe008c0d78f7100522754aba41af86623de407e8f6d001e3dfc0ab802300523da40c193931d76417c7be415781fa3db41988f79010a3d9410381fb02ae093c7c185a7043a3dd413b827d1ee23dbc92e91d71efa1ed440395871c063dec9158f7682af038407e8f6d001e3dfc1988f79010a3d9408480b51d2e4bd47be8f710fce09e413981571f063dbc3c485a7035d093e07e8f6d010a3d941038109050a09fc7ba8f6f03720b3c9c541fb81fa3db40078f7f01b63d9c0428f65040e042427c8f7b012e07ec1278f83050a3dd40dc936e849f07ec06d8f67001e3dfc27c8f7b09ba03f47b683311ef202147b282070b4e0874ac48f750c2609f47b741fb81c2003c7bf80851eca042405a8e9725ea3df47b887e704f209cc0ab8f831ede1e0c407824e81fb3da40c18ebb03f616640428f6500ce03f413a8f7125ea081c13d8f6f012a0a047ba81b910024bec06d8f67024e) (q (ReplayFast.packedGroup 6 0x3e0a03ac06f1efa008c0018f6d04c2605c75d92f51ee601d42cc80831f060a5410c84231efe3da403789b71ef9020e01180031eda098497a808280eb008c0018f6d04c24bd403a8f8301071094275407580de3df401180031eda0984c0b8ebb006e0a54217859f077224dc95492131ef63dfc7b4855700ea3dbc8eb92d50eaa522c7bb840108cd01d64d4966c80df0e6401180031eda0984c0b8ebb25ea00dc82f8183076e105c7c180751ede027413f80e300de3d9404288c3010502160dc80b31ee901d60018f6d302e3aec011905f1f060e640c180751eea0a1404280b31eca510404d8f67036e130a059c285006e06cc7b3809b1d9e038a042c0031eda025420b98171d760edc011826125ea020e03293ee80eb000c7b681e9012a105cc0b8ebb076e008c13092f500ca4fbc20b98171d760edc01180031eda098403a82150f6a4b543aa9741000e515a03ac1b91eca0b24453400380464bd4c0b8ebb00ca003c038800301a60974141827b05023e0c7b78f75012a02147be841b0d1a02cc7bc83b70bea01d47c08f6b03e2436c07e85990b7a196432a871d0c263dcc7bf8f7b010633dc1508f7681fb008c00182831f0602147be80b31ef217d47c082891ee61c243548608816702147be800304f63dbc1418f8301c2008c97a98171d7603f4ba785bf1eee0e5c0598f7a81fb000c1418f83004602147be868d0512605c75d8f810d4e0f045c64075812a019401e824703ce01fc3aa875d0f6e1f3ca8e933500ea0a3c190864b10a50216001827b1ede0a0c7c1802325ea605c75d80fd1f021a2c0428f6b25d601d430686130f9a3dec3ac905129163dda042c02300060a0c7c180fd1f021a2cc0b8ebb04f63dbc12e807125ea003c0f880852eae3ddc1df948b03a61d740e787cf052208c45a941d3971a45c41cb8b890b363de20e7d8171d7641447bb83bf171502160f88023302e3aec001827b1ede0a0c7c1825d01c2034c038800f1ef6184c042948b1eee017c01a835306b23de431783b9171503f6001827b1ede0a0c7c1802301fa3de42df944d072e0d7c7bd862f0c26073c46895cb11ae3dca0e7c1cf1edd03f6001827b1ede02541408f7505063e0c12e802325ea605c75d8065084a074c07e8f7b20a20d54200922b0c1a5d1c1c88f8f00be1dd47b587bf2a3903f6001827b1ede0a0c7c181d301fa10941408f7501c2034c01192f5302e3aec032800f03be3dac149868703f34ea47b441df80e207c402f858d11a200d4303835906ae1bb415486d083a7605c75d8f77076603f4001827b1ede008c0e988d12b7e3daa0e9d8171d763ddc1d9803f00060a0c7c1842504f63dbc04a82811eea097401192f5302e3aec967936281fb000c1418f83084a09ec07080d300e2008c97a98171d7616642de85b3043e03f47bd81d31eee00fc1a683b32921074e127917120a103f67c18f6f302e3aec1e386130c5e2e2c1d98f7701fa073e7b58247165d03f60078f7301070ad49a1400380e200dc0018f7d25d23dec07e80831ef103f60018f7d00e200dc21580e3005a23ac7c085bf2899020e0018f7d00e200dc1e380831efe10b4ba680e31ede23ac14a8f830c2623ac14a862b1275020e0018f7d0046605c75d800f006e020c1dc82951f0603f433d81bb02233da47b2817302c503f61328351083a025c97a98171d76019440092fb074e099497a98171d760194a4f8755006e1664ac58f6b10f64d4a041c41d012e000c7be807100464bd4c0b8ebb01063e0414a8f8304ca03f43a093630b3200f4ac58f6a81fb605c75d800f006e19ec0de81bb1eea3d9407e81630eaa5f4a041c023302e3aec01b88eb01c610bc7c1859b04ca4aa41a78f72800701c40118289302e3aec01b81111f0223ac1e080e301061ca47bc85f51f0607e421d8435045a3dfc7bd82c90cf64b344b8974b0006201c3af81ae8107605c75d8f810782008c348843d0512020c7bc85cb0d4e2e32041c5990826605c75d83c100464bd401b85f51f0610d47bd936925f6201c411875f21de020c2a381df1ed104460e98f79022216642dc8f83039e605c75d913f035d073ec0b8ebb0eaa1ff43e0411183a63de40118289302e3aec01b958b1ed600f40d7875d0f9e49ec11381f92bf901d612f90dc80473dc40118f81022201d47b682750b7e194a03ac1cf1efa3dc40888073006e0f5403a841b082a3e0c7bd8279013e038a03acf7100463e0403a942b1f0501d67b8807504e63dbc13381cf1efa3a5cc0b8ebb00ca0a7c04a8801261e1f7416483d51ee60444039800f006e0cfc7bd809f01c609dc7ba82cf2b363d9219fcf7100ea09cc7b78267039e3df474b98171d76019414f809510024c3c3ee87750f7e1ddc43e81e9067e184c13b865b04760cbc7ba429f9ee60a7c7b843d584e63dbc13398171d763dcc0e78f7d1d2e3dc4088807500ca03842098437086210e47bf8f7b1f060cfc1a7d31b03763d9219fc613012a1ddc43e852884e703647b841cf9ee2008c0e7424f880211a2088c0230222073eabb8f80822327547bc80231f0200dc7be81111ede02749bb8f6d067e1a740e78f82822308bc1398f7b1ef2605c75d8f7d076e27540118f81006e0d3c7b68111049e4ddc31797a31f050d3e03a98171d76099c3a48f73053f505c77142739ef23df420b98171d760edc74b89d500ea) (ReplayFast.packedGroup 6 0x526a000cf690002000c0808f7104c63dd412f8f6f04ca3e0c1308f6d0186605c75d800523fe1d52002c00302023dc40028f790002098c7ba82611eda477ca8840058002098c7ba825f1ede09947c182611eda433c90a4001800600040028f791ed2554c20c8fb8800b000c20b9468800300047b680110006033401b852d1ee5000601b80011ed6079400180cd002200149f18754800b00047b581e5302e3aec01e8011002a3d9400180e5019e01fc7b495530202036c0d783c11ee23ddc7bc8f81029a0d4c91884ab0b32494c73395290015000600180c9302e3aec0078f692aa601cc3aa80db1eee00043da92bd100e001404a80971ede5f8c7bd4005b02e3aec00180151eca3da4aa980e512ce3dfc2578f79076e4fb40d740018006605c75d806f1ed2554c039875501b63ddc02f8005103e04047b880111ee605940728217042a166416480b3276a00047c08f7904821a443f28d411f050016c0b8ebb01b63ddc00180c9018e003c0f18005006a06bc1a98f7880e70044c0b8ebb002a3d9400180e500ca003c96a8157012a024c0068f6f1ece231410a406f80e63dc400880151eca000c06698171d7600dc037807b03763dfc7b49553029a3de482f93db1f0501ee0398f71002a3d94c0b93731d7501be00a8f6500060394c0b8ebb012a024c05c8f6f1ece2314964401180060394c0b8ebb00ca00547b28f750372020c400930f25ca01bc7b682cf016e004429d406f80de605c75d807b007a3dac0f8800302230334112407b80de00547b28f750372605c75d80650006039404188530eaa04447bb80cd1ed2554c46e807b1ed5044600198171d76036ca34408380de00547b28f7501063db4167890c81075f1c037cf7500de020c7b6407bb02e3aec00180e5019e01fc8ef807a8107020c0498f67001e00dc0ce40fda1de02162a381da810700547b281b900060394c0b8ebb00ca214c3aa80850106036c7bb4085a8d2000a041c0151eca06e4c0b8ebb00ca000c07288530eaa033c06480c7001e10f403981071ee60b6c17380751ed600f48ef936300f73de41e087e280eb07c49a14073aa76000a037c0150422008e37c82a906050056001953b30223dc40378f6d04c201cc3aa87fd25aa008c03a8083042e00541d1407580e61d543fe80231ee201bc7b68261302e000c96a800f1efa041c20b839f002a085416493b71ee5008e039875500de3db4c0b8ebb076e3df404184b300463dfa039c00f006e03f47b8806f1eda0b242618261302e3aec00184231ed2554c87481af0f72001ca2b87b48003000c07298171d7601940cc80831efa0edc000406f801e00dc77b87cb02c500069f78001035d008e21187fd0006605c75d83a5076e51a2001c00300de3de403a8110800701ec7be808500de3de401180031eda0984c0b8ebb25ea01cc7bb803f077a4d8c7a880970b3254ca039c06f1ef20d4c0c18f6f013a01ec7be806f1ef201cc0118037039e0eb4a9c80e31eea09fc8fd41cf83063dbc01b81cf1eea074c38d94c683a7008c0018f6d04c24bd4c0b8ebb00ca02140378f7908623dec04b877710fa01ec7be84391f061a3407081831ede195c30684ab096a5cc20e7c02300063db413092f5302e3aec032808500de3de42188f7b012e1ddc42384371efe10e47c1871d0a563dcc7b48547030e496a0c1c07b1efa02140378f790046000c7b68261302e3aec97a8065006e02540f490a52b1a20042cc87bf108a1d6406d8f7706a60e5c6a083ad1ef63e0c07086130d1a1f2411d865706464f0c7ba40db807e0ef487b407b810a01bc7bc80730046000c7b68261302e3aec97a8065006e10ac03d829511d6038c13f8f6f012a036c40090a50eb21664a45839c81b701ec0378f7900e610ac01b829511d6038c14281ce80f701bc7bc842b00e6605c75d802300063db497a803703a6073ca9c8f6f03be16649198f77007e036c4088759261e01ec059938481b701bc7bc842b03be16641d6834b03063dec7c1803700e6074c0e795391ede184c042800f116a0f4426e83ed27f207e47bf81b701b507e62ab8f6883bf060c7bd8f8300de3de4215803700e6074c0e795391ede184c0018f6d03d202140118261001e475c3d687b52602203c43e823b0caa1a1c23483ed07a613740c880da83a7060c7bd809700de3de4215808500e6008c0018f6d04c24bd401b81df214a074c44c41df8046000c7b6826125ea060c7bd8097302e3aec032808500de3de401b859924663ddc01f887b2569074e042802300063db413098171d764bd4032800f006e222c970800505920b3c95a87e71ec9073e7ba81b9037a3e2a0c1c06f1ef20e5c2cc800300de3de401181831eea02147b6826125ea0874b60418380de3de4215808500e6008c0018f6d25ea00dca9c8f6f072e1664b57814d896e04462578f6503763dfa042c41300de3de403980371fd63e0c0428f7f0832107c7be8f7b25d20e5c33481f8810b01bc9d54075b02201be03780c100e901be0078037010a0b24037811081fb3bdc0b1406f80ea605c75d802300063db4130806f1efa020c97a873b006e06ec7bf8f691ee651b4a2840b38592003c01b8165029a5492042c06f1efa605c75d802325ea000c7b682610106086414a8f830e760ecc7bb821b0f6a21f497c8f7b08524144127860d286d020e2d3859f052a))) (q (ReplayFast.packedGroup 6 0x72477b83ac9f170c8c7c04f89814239927b4c44930192106420883f0fc222f47b44f87863a13ba7c1c28506793e061a2932b26453dfe36686cb1efb057c0944f7ba68a2dca7bcca930a1a33ba338c671291113be28b818f08e613bc81f4f7795224d627bad52327b12a465488abd065e2a127b9cad10bda2c1a7b8c5b124613dbe28993869edb0c749c34f6b8252124a7b4d1372dd5344654c97f704e634442898a969ecf144c2de4f65863a40fa548c323063a2a42770c53d118e1bc43998ebb1dc13d46bd4884b2ce53c967fe973b20d535be36687ca956735bc28b850f15653c6e30882389e2b4ef46c9979508213bde2e683029ddb11743554ee396ba18cc5b04ebb890a14f4bf988c71d7613f421a84f71d9a53b2770c1c90a593b3e19188b29d77121429e88c70de21ccc8208e99839251f274bccdb2bd53a56b41852f28e6156a66dc4b309ee543264ccc9919b53a4e0c694da9d23197cbf94e878d921b3cb984e858a8255520a1c125034504f609e8143006939fe31e957a916b18fc45a498b8a12262a423c6e1108d0b6e2f282da9ce7143c95348df8bf2237a6fdc3b51bf50f6e1ed903c9cd7106cba94917922e1f52732c51303551e660da87989cb7107493b4e59878246924d1c417134506662a381988a570bc4295421f8dea087a72bc05127311e1e04f8786935717f44d54e39820a47d22c0c1c10b01388e2b997b69c2b039c84c4e0380724b026ffc2772cc5375e37a976c9afb1bc4a244d79855257ba695c70d21811b0e36b86c29a4b142cad04d2380d6516267bc63325d9325e36994a6922f245cb134c638df259621fdc51107f5317e2b79454987f142470a4c258bda40da57ec42b0fc922a645488e095e303d4a4d4a3188620e5c25585cd24a6594a511c05b25192886124979c943b01641aa84050721093e214824e93df03a47fd49db839254e24e5c27f0c4609124dbc3b1187d26d60de871d227925be4b791b093530a0411549898daa3c524c2c51106ee5f12237c46f253925c6360831492d31914a5141e18dd614f44638f0703c257aa4b1c8730892212cadd95630a91252636e893d8bbe24ee32086fe926b1ba47eb937b202a0a0c46e49018d1a443246bc2210405232e36b94ca918b14340c795a89187556c37e48b58a2a49f20efc6d703bd22c609795a2915f1b4c78d48ad8c7a1e92453c385265d2266ae8894091170e341c98059081921f6739818f162d21ee43d8e870c9e3a2a43dc6490c9a3a12323ce891d1e191c746484d8c66190461248478aca193c2d64843a8de140212dc0a30a32486412d48218cde522240bc6d50dae36ca406c5730aee08fa3fbc6432fe112361ef854f091a052402e80552bcd1f9e316862704fe1a0a3f2c55926a91f8e02e98048d2b1a546958f888f9f15ac99647cd8bfe16423e5c2fd05fe0a0440947c983b64cf23e0c4f705f91ee615496ba8f6b3a7c9e647b3863608ea3d6c31b0e6d1dde38982a50f651dd629e875d890a534a041c0830d965e0a0b4c06700ca05a23a4d4c9113e1fd4b554741a1ca1a8a39dd3090c591ca6b108db906e237fa03fc56d01060cc4af381f300ae01fa33bc5b92efd194e33b872e8beb17d43298b968d2b0284695906d04a241f233ec0a1049238ea33dc01f005e0522331c28128411966066945e8caf00bc019954124920e4a329d5950bea0dbc5c3462580ba503a2fac67d2b29172602c940e8b7b1c4c4394593acf24a0a29dc6ef0e6514b69eb87328a570734aa14529863a0cbc6b0450580ca098495a44eb8386549c0ee44c3818e03440ee448b8bb61644bd244698f4a1ae42c1443b8c2e56e4189442d85525bb4b1b43d58c7e18d473f43a3a9a213921cec0552a0d0d5e08c96f4815b0154056434fa7fe1c2a19fc48d0916489a190c65f0de21cc2173c2e70bba17945c342e7971217ac5e642db8bc22f42150c5110882435cb39429f806608f4121827f02a10a560bf89a4852700bc00e820e85231c4ca5b428f8cbe1cc213dc31d297909d6331941884e70e1c253424185520c140a082c684770aa418294dc839f1ad43588517299506660e7819926d5087e2ba83a90b9d087628c863b0f4908661548305253106660cc81ce83f30b6c110968d2685074e154976e839f1b6c5df419983a607e40e786650332086472c86310c8a1acc10e8695110621bc30b8d250462317a10ecc5f051635e210dc411081a0d541f54219843250fc18d82ed1af908663188219098e1ad435886d31ada133c5188ab103bf145c0ef4219a87e085e18d82ec842b225c38141cf83a61b7472b8e650dba34a4a1f831b098e38c435b86d3039d07e60e986dd0d6e1b4c0fc81990cca395c73284c7287e38c418d8d29039f073c8548c6283f317bc5c141e58a2e2b0a0efc12f2995074e33786dd176d073e28b8af08333075472d4183813e10ccab94005800a3f047d882471f75055e847903502ce3ce20a6d67b0c510326048825f04924c1a03ad4d52f2e189a038c07100e9030e31894e681731914ba340b7a95e164a059c2312f5d020e1ef862c80ff02ac06680f924d608fa03dcafd0a2e144c71c407388124c44207406f8dae595201bc6cd0d8a0bea00ac419037a214a008c2852af1003e4268a2106520cbc511400b8b3e085a002c00522e609348a0400584a2092489c4003880a) (q (ReplayFast.packedGroup 6 0x19c46c98799075a0354070822d0996195a3cccd9300a60a14088835309961e5e80a83928ce3014c91c835300a601b406380cf2d020eb411085c50ef10446036805103e248e408880c7019a562c33882850b8a1e5c1a997048f2f01443cb467180da01440f892390ce2031c08880cd2b16170c15487788f2f163c107467180da01440f89239019a562c06381110ce216cc3dc8e5689eb13d421996bc8d5f192435747958daa1b5c72047918516293a3c4d207094d1de6ae597048ecf1bdc3a1c2a9269d1cae48090f28e4f338c6cc831d1a950d861b096ec8d2f1b2c7b546718e9e4e622b4cbe516660a2c5bd451188361a3422a44bfa262449c2d390e688eb18ec22286970c8a45d428d88e6886f15b433887e686d71c4428597e686971444709434188c61aa2168c70d0e26353a167cff11e610b2e21a973e850b53e42df80330f520334113426993465254a38423781264dc20dacf7715222aa20cad209241e402a061cfe92956030a0bec06700d241ea088c1112471055e28c85151581053e8e1975522b504e686185170a2a2b72093c41b2c3504868018000814b40d405284f7218a043409082c90552538c83e8fcb0082069c09c81330ef21e440a7892d22f2049c8c69429220d049e02080e90492049a0a7c1a7021a467ca0f917912060c0209cc4f7218a069c0b2910709ee43140e092470cb2075c79c926701ca04048bc918d0f3228848cf87650a564c3c9c291568243029427b90c5206a053c017803102420b1c83e8fcb02ae04e40e684b327b104e60b284f7218a069c020810d01263acc8cf81b502fa1e5496c877d0ece04e40ca91790f320c3c134918d11de2a0c957926322ae3ce40f482cb05a2039c3cb8743014e15a423a836b0a2a1b0a0cac4f7218a024cab8890324ce09fc8c6915704ba47040748069046e03120bec4f7218a467c0da941f032a45e4548926704fe1cd4260873082af069c020810d02661de43c88157231a55c40be9179039a507c8cf4157834e043402081330efa1d943bc879101d2049c053824907da45e4481926724e209fc8ab919f238201a40da89e3084e10840cb91bd23721374bb0414f814a13dc8629035029e069c8838fcb038203d40ee84cf02c5053e052815702ca053c03488f111de23b48ab831d0a56467a0abc1630382441a0a7d035014a13dc862810d02ae0b1c83e8fcb0082053c09981270ef21df43c8828501ba06c40e69267032a467c1879178850b05f48c6824922f207cc933927104fe467c8e081b513c608de2138425237a12fc8d8417daae245e4a0f9531233d055e81a80a509ee431408682b90556451402381330ef21dfc3c8875b02ae3f2c3d58f3920de4634b6c9179283e467c0e6953082af40d405284f7218a04348a2804702661df43b2814f2132049a0a7c0e7220e05f479c4127821a069c9e040a5824e46340529107211e4ebc9d687ab228a0b1ca71801d1e72055c3649473218a053c8cf81c3067213ac2aa852c829f41bc3aa87b701da3b748ab890322f2079c1238236824f0294883908f206a4c0c16394e305561eacb6c815722f255b48cf8ce12652455a052d107206a3f2c0529145058e538c15682ab28e643140d38127231a5b648bc824d14da29bc538831d2ada467a093d0351f96441c05282c7055a51cc86281a70d921b3ca719145211e094443d8a6d14de29c4852831d0386467a052d0351f960104883908f021602948c69571020228e48bc9157024e053c8cf82cf28ee1e0c3c489e1257a0d2c3ee859913aa0a5c13c83ad238222ac8d8414f838609dc6ff833705521bcc17f412782ca498c0ab40a5a06a3f2c0208091220e423c07480a503e6240c933927104fe455c06e825d233e47040dc82cf024e43140d390a502164fac96b4127a20e40d4847810b0342429496f8421084e10da052cfcb206a441c8bc80a5034e43140df90a5029e45e41249035008203a43b280a907da441c05281a7218a51cc09281bf0342049c018801d211e019c1a091b10e4e0a1440081bb237a13e48dc94872352162c1c842858062423c368967105091c9e211841d086f46f427c91b8850b45e40338285233e06e451b9415084a108c8e0872723790a1619c8337050a1cac070862907ca13f21a0c125024e00c400e90b9237251bca4396b1086e46a41a085c724a60e442c59652a1730e5c82e857317d5053e3ac90b9029e3ce285cc1bf01f64f22852c165262a055a052c24901d240d4020908f021602943b2877d02660594ab48156a1334514163939d049a0aac8c696d922f141f602b80ab01ea441a43dc10b01d2010409987790efa1e043b280a5049245e4481948322ae51dc8cf4801812a097c400464790f6191a839ce5b27065d2a836c45d0d56103407b903ca0d706a428994d0a0bf412c79d505b8d921b342e8503d881a02fc2044c85990a31ec31b8e7ca077190431f8b22a06f1a74ba35027887a5c4a809c43519b93ff631d88889ff7146c9124feb82863dfa7f1c18f0fad3f5e0c78f649f831b5431c85bc9f77068c0d081a5024e00c406f83ad098905c60b881da9f731b543e3487f8fb220e418a86c110fd3ec60e581a08faf0c743eb8f649f331bc41a98e8507592126aa3884925393e3e07d92f08287068c093803102853bde4f3967b1dad050e37c81430342069406f81cb2cce) (ReplayFast.packedGroup 6 0x8cc322864b088e1ce44b284f10d82146c3d6c7ad06291ce60c8819325a1111e223828d2a1117766dc936112bd09ae0cf88c1102e3cdc135830d0bba371c317c47306ee14548d745dd902e067c135830d06ee145446085dd1b9242ac6e245dd902e067c135830d118217721fcc829208a206c1fc45dd86ee145440b8f371ffa20a43f4885d1036177439c83cb15de0fe634483f88bbb0ddcaf68b8a86d7146cafb430d9bb63704239903112c909ae28a8d071a0633fc6848d0b08e617a467b419f902e09ac1b5819f061a36a46ce8da31b4a35442ee86391b3e14240c68f37105201bc3a6851b22ea191473f8c2c861b18bc6a9862f1b6609ac1b5819f1b6a36e42ee8daf0a1641f4186818d102e3cdc7fe930d185e3d94861888519721b04322898513cd18be135836b033e0e34541837710ae371c6e185dd099a18ba42bca8306ee41f4135836b033e3ddc54183770a2a09ac1b5819f10ad2a0e83e826b06d6067c0c688171b82377428a8f37111201bc9f088370a3652948ba82e707de5f024c2c31b06290c36135836b033e0c3467d419f8dce5eec2b9819f039654bc368436ba1320daa300c06f0a363daa1b5d7a5211e5e9483e898520fa5e943008a8306ee371c6f1836b1ea52a0e1bb85151e6e3e4c9488dc28c031454852426b84d6217c41088172182180483e826b08e2205c79b8a831b5e36e46d98db5185e354c861c5dd0a1628e448583ef20712a0e83e826b08e2205c28a8b8706ee430c8628dc325ba2a0a861cb87102e43146e3430d9a060c3467e46018c02426630597bf246a2082300d7a50c02423e6cf8dab1b5236746d18da50dba142431c865a8c035e9483e8601130b36bc6dd8db50dba142c32d485f8d8e5af427a94388c03145413597a50c0241f442f838d102e42941bb90c91e6e2614bf28de2930b3cdc51c8dc3031e2b2242fc38d1a0633f467f8d0b1a0a0ddc36e908f130a426468096bd0ce64daa317c4651b7e1114b2f430d86ee41f467f8d0910be3412175c7471126428a135c8171e6e09ac1e39235061a54541f1836305d618bc6cf8da91b3a368c6d284730a1218e42ee8c2d1aa240e644296011d350bae37386d10cde40e417592808c5f41f4a8a83e306c6430c3178daf1b7236cc6da85dd185e142c40b8f370c5219144428d528c5f41f440b8f370a2a18bc6e08dc71b86117c9278a828c5f41f4317837721963dde6f182e3106221747bb8f52a1970ddc28a88568c5f41f431750c3aa2a0f8c019862324e24a0242fca8306d7217c41982e2861b09ac91a830d1b3e36ac6d48d9d1b4617a431c90c30dba0dac6d250c38a12196e79b86fe861b09ac91a830d06d7182cbdf430d9e6e0dacbd2907d1e6e142c861907d061a0ddc9f0430d8a164292135c817061a09ac32d90c19b3e36a46ce8c2d0c7a14242fa90c08cb70f2479b836b102e196c5c090c58a1641f41bb90c19e6e220ea7f82e290af3cdc51c8b888cb741f41e4862f902e30d46ee8d5905ce142c79b890b088a373443988831cfe19149b5426b861a0f2479b97a504d6367c6d58da91b3a30b46d2863d0a122c02135c3c9071a3cdc135836a879315cc337862e84d7142c83e88171e6e5e9430090a52186183438d8f3708e60ddc8bf90992192476c1e4908f061e0c448e4872d0c5e47942ae857904d6215cb5891d90b4a196c84d508f9a16341436e89850a6a3402186d08f061a1b9c940958f0cea08f27c9cf3714710c364108f37061a367c6d58d9d185a368c6d286dd0a1224f2186d08f10423cdc186836b9b8236bc6e38dc308be145451c430da0fa208430097a5071a205c28590c1214a0c3467e8c2f031e028c86490cb1f260fbc46490cc861b11cc1bb91c92192063c1b5830ca183142c83e838d102e3cdcbd28601214a4304861cdbb160236d2860c50b08e60ddc8e490c921820c3232dd2bb0cb50c3679b8d091bde378c18686dd0abe215a860cf3714722b221b5c36b1a094296bd2907d1e6e377c5808dd8a133478c8ed84e92191423e13e823d040207fc9be507d8c7618fc6ee507b8162577c02b8330a0df18242c850359b7658ec6ef47158e2a1ae485185df2bf540963689003923e4c227fccb8d05162c827f8c5310e5d3ef6945929c9f4f15e4bb040b9845e02e27bbc2e717193dae33795f69eb357e46824f378e262d4a76ed28f0aa13ace28695a89d371c449114e878442591a73dc10526ed395e389855f0da63fa437f889510b21ddc2488f529c9b1ac435d95a29c2711cc0ef4e05a9ca53b26ffc6cf094d138629795ea802f138400b4dfb8e225ca205ac0b500f91ed63da83489a9f381479f49858c7e2612031c63f0abe018a670c31d0689332e18e90fe8b7b14342de4a91ac1a1b2ca694a838abe17742c14a398daa3932510c5130dfd27865c78bd30bc22f6a4c0c7ff1ebe4c948f745d58d9a1b2436785d513025572480c6270c5a09fcbcd48f184fa3a1a477c5ed16b91ffe3ff8dfb1eb123b622c84611995238e33788e291cf0e1474d487b8d461a9443d90e491570f2c998487b819a038423391f0901315c40f885908f6f0cd4bdc47a987e222423cccfa7034e3fe239cce7b1cfa4094745470781363cda338c6711f9603c47de467181d203ac8c64285850a593c39c8bd0850b2f943838b8e845b10c4404406d80a60d4c142811100da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145455f4191916a3c42037cb8100de2d4c5c184d114ae1e7c4fe4151adca1a92037c19f102e3cdc0378daf19fa36cc6dd8c2f0c822b042868151061a36d20a8c50d11124c340c795f90faa146c18d89711d6501be0cf819102a2066457088171e6e01bc6e08dc9186236fc56186412fe2225417590b280df205c03784ec86c3225428d836080df01bc320837914e630cc32f818f1092146c9e844ed9e6e30d46e68ac7031e212428d95f91bb21bc439786450cbe56cc6ed436b847e22ec13e873085d7146c85195f91b8501be2398f3700de2b3c6ea818f301a4f844448719087a0d9441b87a309e60dac732406f9e6e0bac555818f00de1e9428d889706c357e48518d5a85d711cc79b93e10f4a22941b2889710a2428c175843d06c22314c06851b2bf2373a1b0cac5159255442a442eb9e6e1c643d187f5111220dc175818f118a13cc28d83c72bf2102c7c48dce85d72b24332921d0fa906660a8819f0322205c18a95c31e6e0d841bc82eb1b9230c40cc8ac30a2e1bfc49e85db122e370a1bcc6410c6630e2175cf3706f2063c175445f8ae65c3a1bcc50908e63cdc5678a7325de46bc44a836521465eac56483c72bf2146c74d43619b8230d4563818f1e6e0bac31b8ddb062b197c9b542eb8a1211cc44491af106e0d9427983c72f5505460cf88171a0633fc6858509180619040a88d0105d62a520a8cd030322067c6018cff0a1211cc22e815119fe142479b92ef112a1904239955f235e428c64783651a0a1024afc836124950546681864119fe067c0c888171e6e197c0a8955f191d0bae79b87a52ef2225c28d90a31eb10a360c7898b29ae40fa12bc22f0c51067e5c0819f102e095c5a985db2c3a0c1c5c68f37212e0a34b088b8316d22cec1458509063a48a2146cf371b82356461a8cbf0a120c748bb4257833e064440b8257051a37046e38d5518620a2c31c8f371586145c442864525020c6cbe4428d9e6e11cc284828d05d6357461d8641062a3314152831d137237a4566818f09de3d9428d87db2f76378c2af8378862b0c1c28484731e6e20a4465885d0256538c5668205118a4124a89851b1bd25eec6f142eb8c7214242398f371052222442e8837261a0bac0c788c5294a146c1e391751e0e191418d95bb062a10f435f94b50b050bae79b85090c7211cc9f08a7315560d9448592a320710a362848f371bba356461a90972c25095e6818cff1a1233a431c85091e6e584c60141e580b24eb20cfcb810322205c0cf82eb051a37046e38dc91aaa37140f286390bd23cdc41487c70f8a1d341b28c31051608c490182571dca10f41b5c0a1078e102a146c285171e067c5c385091e6e0a346f486332d590a3640b828d170d0bae40b82eb1a05067e40b819f06d6371c6e481e508e90dae0cf836b0c720db63208c3a86d70a1440b819f05d60dac1b684ed1bca19bc22f44ed8a1211e679b96ac88eb3cdc7f0428d9e6e0a320a8c91f02a21bccae289e70e5e0ccc19a851b08ae3a6c1e3888b08110db61b68b8e88bf1bcc2398f370e5e146c4628ace86db1424186436b8a1211cc79b836d10e61c6444a87e106d6117c6af86df0df9117e79b9201045e111cbe68de4888f1b7c37f436b9982208433783c706d63a6a1b6c50908e63cdc2af836d054a1b94910436d9e6e2c0466342eb9e6e33fc6848d0b051b14247f0419f9b82340c6ee819f1bb2425c79b90310c01067e6e08ddd1bbe142479b95650dba425c37f419183222dfa0c9c2eb04fa080442f948283232e040c98191102e067c1b68b82833f3704239819f2bf20a3428d92251bb5067e6e084730a2a37640cf8ddb0aca111c7fd9174888f0f2c31a8f3722d5067e6818dc10dce197c14791750636146c175822f2b32067c35b83130fbe4dac42896291b99067e32f91750a361b9c14781d10636340c2398f37033e117c22383130aba1f7c313883f2c55117e151830709660bfa175d4311f4e5d0a0cfc31b1a063cdc65f8337054a09f4223855d2e85064e0c88817033e36746cf84731b4633ec79b82eb2bf2146c1468da70c66064a146c7d50cca1bbc2b9828d2e350bae6d585091b4636942ef86dd05d6369c319865a85d73cdc6d58da308e636941758cb7132a197c303826bae8a09ac351444790ee20ec3ed83c7062608bca1842eb8dba157c15282ea86f31b9443b42338bbe2e220cfc8171e6e067c6e08daf1b92117c31f85150f4a225c4178592833f08cc40b850b170e18fc0cf836d1b6e0f2c2b08f2d046230ba1b6c63f1e6e18ba0cfcb870c7e142c1198191102e3cdc0cf8dbb0e321f841868db52bf25c6c3ea91710a360f1c18d822f1d361b04189430d9e6e4d2c3d2428da46a217cbe1419f833e2e1a135c91f0de6279c9ca872e8467340c67f8cfd033f0ddc31f93e0832306445bf4193918a2afa0c8cb8304d6067c460823316a6205c186836d1b72354c1b6899713360f2c2858f371ffa20a445290451dca20dc3f4874d10a2191432582351a4a45d40c881930a3613b423c936b1b62220423a8379051a1cfc400436d8796142c1bb847305c620c4415886d106e2bbcb0084ec861b067c5c5426b833e2d4c40b830d1b6508ce5bf819f1182205c79b826b1b5e33f44cd8db71b72265c6d98dbb079617746da86ef1aa617a41e5850b1ffa42ac7729045106e4c341b68379046a) (ReplayFast.packedGroup 6 0x2fac8344361865e5c4428f818f10fe22da16bc2911bbe0d840378df31abe342c36a8cc71e6e2b3c4af82d71b9225a46dd42d78a2e1b5469542d5861a144c6d8429180de14a4148898505aa131ca6488b313362254449889f0fb21c8c3fa903f2f26063cb558d5485ab01bc5c8429180de14a44c286df135e4a0c44a88930fb21f444dc8165132e583c4cd82a5111a5ebc16b82d503d2099c4d887490dbe4a0c44a8f3715660a449778f1b25364f3a4dcc4db135f261403789ae936340846ac49af8a52265ca6488950fb2266c4469021031a2aac0c796831aa9266e8108ce8932f3cfc6b0498580de33246478749194525a666389711abd1c8e197920d261a1c8c28d8969207d25c644c87d70a3625a60c685a892cb147c44c495f831e1434460491faf1e594a460c889261a2232294c939194624e42948ce88d1f563c12146158daa56da0cfc35d24a501be0cf84c900dd066618e81988a9708c485d437984623e521b0c6411879067e5c78a571182067c289850d1dc236fa0cfc6d31182067c79b8b8706f2305c6ab864125de0d8485943798de218541bc83210636152c17646158da63cdc4399387112a0c6c85187d50e66373c2eec51b2165138e271900c8a9723ac2ed86f10cbe0c84ba2872f0bba1a8a0c9c28f03261cba290c18f242d067e03784c9033d13b60a289ba863f182c885419f91820a1479b868f0daa247c0cf8d5d1556357c6ab85131fc1067e347806f12be2e3c0378703113a227c42887f50c2a1c5c83e819f09da18e43ba89b1135e374c6e3854b05da0d242a885210a3a0c7c7d246158e06225443786d51e6e5ab4bad871f0a2636fc3ba853d29860bb46e883c7063615844b48614923f1b5479b8d091a16247c7f0495f8daa3cdc5678acd158a1c0c31c8fe105da141c44a871f06362b0c43787750a7a530c56594a3078e15848a1468f9e6e377c6ee8d59158e37343818513113a227c34796ac927b11fcbc0491f952a144c680490b825209cc01a42178a7a085a476c28b21f92316066923a9183131c03748b58b5e57ca377c6ef0cde1cda440c0cf01be075a43bcf8d20e2093483f486d89d241ca329c65310da0fc41f78fc490db469c1fb8fc88ca73f2c8dc83f5235114e629c87328a831bc42a0865290bf03dc0574789923e1e22383c91f0e0d216e48f88ec8d2f247c34b4779923e1de242bc91f144504f648f813c9093247c4ed473b923e1cea0e9c91f03a50cfe48f833e8307247c0c14657923e195a0fcc91f03f1124e48f8492907f247cb1c483b923e5a72216c91f085909d648f8274906f247c9744831923e4d0a415c91f2ead004648f80109043247cb3a481b923e531240bc91f2e411fa648f97b28fbf247cbea47db923e5f82335c91f0cd51f1e48f97148f73247cb6447ad923e35e23d1c91f2dd11dee48f87b88e73247cb444457923e115a394c91f2d011b0648f92488cb7247caba464b923e2742317c91f2939180648f92428bbb247c9ca4593923e49122a4c91f244d038e48f80e2806b247c01a453b923e481a278c91f241513be2bc95e489db18fc31c8da8833f18cc31c8de880df067c1b6806e88f30f1c3bd43f984fa0a3a1b6c53d2bf2085e3788e96833f2e045c68217061a2da40cf806f102e0db418d853d1e0d0db679b91771641085e266819e83331584118843a82af06640ab8d9c833f2d4c0378817170e067c10b8def0c7236ec79b8d5f06da3754287887310960fe428d929d159d0fe631c8f371b76375428788730fda11e466386f307f111e679b8889261a11d67b2818d118d0db66af8dbb0a622b3c28b8fc106da1fb436c83f98e660c6ca5f8c3c86db14c46af86391e6e21cc3d288890fda4c341b68cc70de657fc399436d9e6e0a947b29201031a08bcbc0808308e237ac2b08876842f01bc29e8b53042e36e4037819f170e205c79b83f91ba6143c23a8cc50de60db435b84850eea231c27e8de9031a0f1c31990451112191498687ac86db0a1410b8db9102e01bc5a98b87033e0fe46e9850f1e6e0db437f4475a04635721fcc1d51aba3cdc1fc8cc50de61ccc18d82ed2f4a3dac6f48acd0c665df21fcc1d5241222543ec8f65240206341179781010611c46f485610eed085e037853d042e01bc40b8b53170e17a431c83f91aa636c423c8cb90de61cbc32284750c723cdc4428c2e88f33cdc22384758a262b021fcc63907f21b6436e872f0e66191418d84750a1e373c7b584852c0a374223ac5e90c7211e21fcc5e90c723cdc37f830d8a1e145c562421780de2e1c2f4863916a60c346a982170a621b6436e8ff10e6636d4322831b0cde1214b028db6842f14c437e889f0fea338465c86f3042e1cca186c06f16a62e1c31c8f372c86145c18685310db21b747f887330c8a0c6c564866f2c0e2b2a186cf372c86145c29885e90c721bf444d874d061a2a1c72b8ac90dde57dc29d852d0c8a070c8138692861b17a429886f30e660c6c1768aaa85d711c427e419f970e205c0cf8db91b3a36ec0ab8474833f2e1c79b819f2a7a0bac6d48def0e5241f48d786b5296d0bae40b8f370c720bac6d58dd5088a603456742eb902e54f423a419f9e6e067c6d48def03aa41f4ae4419f970e205c0cf863900de14c440b8f371b5640d428a8a390f4a379442d8f6b1bd657b41fc83c728e9067e23a81998a2e)) (q (ReplayFast.packedGroup 6 0x164436685711dee136a663c53d2bd532fe2ed88eb18c61edc56286a30de62b2c7d484db0e5a5ada65cc5db18623b5c651c72d10f531fe47585db158a1aac981841098c70ccc33689e68a530e0c2944c45870a163a61bc53d290130d66b48643184d309631b94b6972718c431e8c7e958f2e4c28c8a5a957f145452c415782ae173c3344aab8ade2b1a524c15f1805246e25b94ea90af3a0c31b8c808cd319a437d96608cd317bc2f38bd88baf5a8459a45cf81ae15ac47585db0ef64052294c56b071614a20b4c01d071607e4619415782d2131c0ab42ef9bc218dc61b41f98bb65c04475858f0d961b1442b41d39236298a0abc0d702d223ac2ed81f902ba05842eb85cf01ae176c0b481f902ba058417785d702ae1a8c35581d30ada5b422ebc5db09662afa0abc0d702d2176c475845d02ae173e010856f0ef65bfa0abc5db01ae05a40fc82ef08ba29242e783650e1a057461286d303a615b4841947502ae5324bb585d7112a553c2398669025e29722e7c8eb01ae057c2ed858f0b2e15bc2a4415782ae202c2f3930485df1be42ed856b0b9e375c24382ef0da107e606b816911d6176c0fc8c350d561a8c62293df18c652bc5558c0298c730d48dd85230a663812622d4332da130d622e845b29ca154ca7683ad2466533a0fcc6f911d6176c997908d0ad6088c2e78dd70752121c0fc84c505525beca7545cfa11a176c61a86ab2606172c997805f0df215ac2e788eb03a61e8ca4b906c986b176c2b582230df2173c475845d08c653940e980e30752318a555c56d2ce12a562a88a04829b56640a646618cc23372334c82d10e61274aa742238dee19a411185d08baf5324bb588950bae553a0e9c58f282616420b4caab03a6292436d8c3509963094941889d10a22a545b4871f0db64a0c44a879d0552035c38686870da6295c43995f30ada05a46224a958bce2a54b3b8b98991f07247c14c3dac064a2261ac0d703a62aac2ed8fb72269305e3668c16986723ac2ed85970b220e2c40d4c31acf643ea617d3131b26165a612c9fd0bce282260bc571060659ecacb86a4980715242b7877a959723ac2ed86c18b2e0e043604aab95561bec06b88eb0bb6136cb80838511ce163c563c57105e104f6b80838511ce163c2b8813c9557132c0e996ef03a623ac06b8aab07020e2439485db0cae5ad2562c46108b2038a555c0d70bb6165c0e996ee952b179c5e14a49adc62e420eec0cf01be07720e9c0d711d6074a4e8c56b0ef526e693a96648a731bcc19a85388a4745ec22e904d20d909ae47585db0cbe09aa0b4d4a9299222743c78169113e1fd442886db0e1a144c94e94b70aa2403c1a285250a4603c419593650c864c1a06bc0d70465261631a83cb031e20f24b0c0330042083a477c5191bf122ce389898491431b4c859462b88fa1312119cc25046630945c34201840218aa42dc47f0a9d173e33383ab0b9d14fe242853f2ccd192e24f86d08b97197435145c985e2129a294c53b104105d617d8175060510b613e880c87ab45c4481896085e3051c4dc423b8812172420640d793a2035c33285290c8a3decb078323043f23bc5a940d793a223ac2ed823b0a36035c18d88b307a9035e2ed89d101ae087c263823b095e174c11190690ae6146c7bd847d11d61f54294870d0db63b3c178842d027e3dfc0e584a70722216c35142f1828e09cc70d8d11296d08ee06b89d109960aa423e86f72bf214a411d82f105ca2b1cb5342f19ef6176c29494c9113e1fd415485d3096e57fcbef423b81ae131c11d847d0dee170c26282f103b644222e1c5c517d508ee2ed8ac481af274411d851b01ae172a1eac9170a51035e322866501ae14a211dc3d513a223acafc82a90b9619a432582210b861de4450815d060a08ec0a0824100a25be2450c6fb09b5192e4e88645055257e429486fb0bb6583c18d97df15562a522e5c5db13a243ec1ea86fb0432136a294cb910bda2f521eac9d12c8214a415483d50a6e12cc25495590cd20aa437b833d06050f5615489d10a52197437b83d50b96170caf8864b098a121ca7888a108ba222cbd548a185520f5429485c3099e57c44e8865d2c82386c524464b855212b4aac43d585522744294865d0cce59047bd86f711d6176c6eb88a106060f54776864b23590f56322831b2c1e1b4c1f294751cde38449c383d5174122862ed84cf13a214a432e964102c212dcb7b88a1157f3bb4a3091ac91431b4c71994751cde386c4504a839dda03dc1eb452993a2176c29485530d45292673786d311432b2c52445298552176c4e886f71142088c29485db099e0584541845b22dd2a0e47585db01c6118c35394610ab514a656385289143176c15486f70ba612dc1818abf1141292694194c914922a0c5398f72914323ac6019429288e22842ad4c038bb61a944e84abf8bb62afc4e84acb8da6225444b8acb17262eac566ca9d1bf62b7a565c80b10e52b1e36585c509892b1637b85d320b612dc17f4abf84ee1a92555c6cb097a5bda54ac5c729dd215e42b84a6950736f42f68e42949329242f68a3c94e704bc0e74a238232068a4edc71325dd274637d828484b7190c12d49b9827e00d24d8c6cb0ba126be11096f693370c8cb0749978e1a56c24c2c70f1a7125a63948778911b388c43fc9032f990c36243883e85ab0c3416a8ac08a53) (q (ReplayFast.packedGroup 6 0x14c413d8b5c8a632ad46798ce919c20a9418983191b1e0c6c0c6818f1af65e0429886c70e65045600b81ad0dbe1bf444a86d3022a06468118b5c822b2ad440e8d851ece33ca00bc6df0e1e06b4319811524124bdc44a889f06ca21bc3fa8447002e06441bc845d2f560f1c57786450d520a241a44191a0462a6200bc4c7091e1c3c3198115035a1b7c22392f706ca23dc81197f9032253dc1ed813f028e278461d801683235fdc5aa41158c661b7c38781ad0dfa225442c886f2bda0d9452a884d16e2216c0c897ab078e4034bd4811490b71c3c3198a55109a131c5b8484d8a265ab20c8cb6d03222daa3bbc32320a9138e09785171c9a5ea21b4c9b902910b6631b8631184d08d69b58ae3085e2204b93411599da08c460d404b90de1f6460d884d19da08c44ed900d09c60f1c61b4017835a11f438786df0c664bdc2238365094e045436f95b525ee012c3878633088e482444a886f295a158444f87f510b20a441a48369002e5fe442d83c715de403469982470a2629ba08ac1ad0dbe4bdcada804b2412225443794ad0ac218cc42c806f198e0da4bfc8017a412224c3e888950fb21b7c36982a51eca25dc11a877705b2045400b4cc78de2331cb6688c6934b26941d98f3c99f701bc6de4ccf8c6e5fc2555d4e1137a2aaa607cd15181d3326ad58c4929c22aae5558d1a945332f476649e18d9e28a2119c23313c1144607885108caf00ac32b4cc588665522661c5771d0d330622e8410997f09dc91b4cbd8de23a125c9c56f17251e56369879489031204b1a4a3186b628c2356c70f296511a636a846887471c4c1d140c981d20322282c0ed0a09073e35681ce824f099409347ad8d961eb249ac5fb126919f6144867c8caf007c32b48ff84de23fa2b1c2a92d690da61b485630b0532ee8d591b5075e46fa62bc6f50d9a315c39c4cb7835a34346fb96ac8d771aecb564395a6ea01741ca4caf8da24dd4251971e93df32643208a368e8f02444f744918da6158497b84910e8d15d62ba95e498af0ea42ec4c3bab4a121441f4c39955214346984aff9cbe141c2868afe9863143437f4c25956a144c6c24af3913e1fd444d874d0516576473f4aa394da144c5fa4a2985560bc4139873891630c8c7a744e3854a3b4c118831909c635b235dc1ad0e261ac435d870f1546347c4588a2895b33094579850b15b1309628685191c1522ce0d68703112a216444b86d32d5a11a44594c239662178c5964a738da629ccbbe4bd78a1a333a5e2cb2505162db2141c283101208925cdcb251fb22db2426c84d1aed2e662868df495cf2e64573851515b12e6628b85191bf92e5606b8b4a95c750fca5c936a958f150c9e84abf86564d42543cda1195d29f6389870f16c1298e7038df90a1638ba477ca6311de2b8a4d8c5d320ba13f436389b086970d2c5ca851314b1298e28b851515ad21364268c1a936b109c4da484d99da02cc6b9481d909a49b46c44483a63e29f2226cc5718a618dc71e4379958e145c55f42ef9ace146455a41f9973614645324131978a04c45d241ad835a07e433442d5854a0de20fcc48314ae2c840fc8b7f0a3232fc5c58c2d1e6e1b4c38c87e116d23b4c5a941f9835a176c0fc852322f619b4776845d24f20a5c8d69713150507e606b81ad090611340fc82ef0dba0b5479b8b21184a2e2a177c2d51e6e3304177955e8e3f298c28c8b9883f3176c1c288e70b2e04fc0fc44838bce06b406b8bd7168e2cb45af8c7f16e911360d68232843f364431b8c22835b06b4263821e835b332461886fb0bb6087c06b82d7089a30ec79b86d30e3e22943d0881d2abe1c7c6618bef198a2a1c65b81ad19790fee2418548835b028c79b844507f63b441e383cb06ca32eca7b847f0a0604ac0c681ac9863035c6188cfa985b33f46168635187133f631b86431b4d33ee66480d705231bec1484af599f62b6c2858af499f714642868e0c90fb21f46a6478d9f461e347a583bb1ead33deb488f39077246c2674cc211b1208c46794ce1984236240598cf2843f087c6648b80843f087c6648c3b1e6e035c59d8a570dbe5df2664c21f01ae17bc5bc8b3116962f7c63f8b62997312242a44c3b997237a431b8c3a997f035c59d4cb98c6218f461c421f81ae087c618d08d04164cbc02f88eb0ad61bd461886d1091220c2651c6bb09292f1628b850f14bd1c8659b872086c32f8c5e28b6114ca0d845dc4c7f846225da10fcf7b01ae1bec14885ed043e408c5a24c3191d6176c60bc5d507521ce25c9c3810b1d21ee19a90d28b9f59940a4415794aa2d440c78b6e81af035c2e78a490cd2035c0ab86f30b9e292423e84c711d6176c3db8d7d18c65c045c9924d1862163c63f8c03075a21ec0af8fa90e5a305a618c38b0b1625a25c9c5db0de6292426385970b2230cc1c28f990d9a15c40af862b1862328c1814a4988fa15acb5348579726215a2e7c0d711d632fc5248cbf02ae173c33488eb01ae1bec6748c631afa1edc2ed858f0d961b342b78571075a31fca768535197132fe66481570b9e19a406b86fb11d6176c2cb8591197e057c170881b00ba538a65fc5db0b2215c461886cd0d96165c7cc94ed0a6a32fc65cccb909b533262e780d711d633246708ce98b161dea670c1570cd21bcc06b88eb0bb6163c2b78c1702be1522664c1570b9e50fc06b86fb0bb6) (ReplayFast.packedGroup 6 0x15e414fc29f161934de69b8d87063a33526b4c0cd019e1a0a6b3c5791ab1359672a8e4b1ca13106386871119a12ace559863f0c8231026b1cf4723a20edc8e64ca79ac635947204ab398a6190c6fc48ad956638d42868aea8c2322b4308490f921e329c1918329192526b631689ad0c4d35961b783731c3d358e1b883731c0134fe69f81b49ac30ecc8814d5b8e720a7c6ad4d5f8daa411a100c3ad1a820e5c07082009ab35a2c31340758f725a2c03a4031806235626aec5b90c51354637886732c4934be38887131a5d285631e8639142a302c6298c610f3e29ea522cd511489285e50b8a7f182231643cf8c649ab71b3458687389a4f1c443898d269a5b1c443898d2c9ab30f8455c4d578376431a63cd8070ef12c361ee862c94972c345258e491c2639a2623cc790c7a18ec31c8c4698f3355c63c86431c39355e31f86411895355658a8e531ce2352c3cf8a4c9aa718f43208e80948b18f43208a449aa318f43208b031a7638fc3cf8e609a9f50746814d39aa6a400a699c58d0c0d34c6687878c9a4b0ea42ea44938dea124c2ec4d1f84de099c8c24d1189621b42687c4a52e49342e5cc8be09a1316c45f54c1d80be3072683ca0f175e04bc5344d05ac4644b265cd0412bca32e2663cd05198e0ecc1de91ca9a0b471c7a083b7238933366668eea9a0715cc1864cff9d8245b41d98fa119fd0c367df830d006934061cb8d4129a933fe7f983b31fe924ce2b98932848f3c6479782471e5133f620483970f1933de018839299d3197448f917088bf197422f4ce18ae21652667cb7f171e295cbac8b90999b42841de909e998f3d0c1d78f4493b35e3c33b97468f4f276478e47698f4e1da263fd6f326c6039c7e54c43988616742cf91b69887454c2cd915c987745c4ba3860693b3454c1db915684b71b5c12d49ad84fe08f24bcc97913e9268602e85ce932b01741c9497996562cbc52789d91649254e0738f9c91eb26b44ca897912a623d447d89a0986f099c1378f2a984b44cc7d9824d22910d861b08b48983b58bc1c94c1b806200840a44acd88ca30743604981807600e400047a78f4e2b323c6c78d1301217642e8c1b07820eec7994c1b9e7a0ef48d54ab199ee306a4b7c96f1562511479c4c1d818e03542364c1b9e7a46fc1db91b497332e7c1e58bbc93b3145c0978373212a2762566cfcd1be12ace28b850915ed2ac6b0c83af1e652a6602e87e30062052242ed1bf1e720efc8d448298dae20a442e83730b061af48d747698ed237b254bd7ab07d6492c44091ac951b2b345cc8ad294b72bb42868e36945b28b428c850b14f128b653a850d1885273e4e785190a162a6a4e7cd0f0a1a2a5a46fcab11aca1434556485b94ba142452d4611955e14346b645319606063c73044e394be14345d9431faa42124c41041cf8de61cca025c1cf0dfd005e0258b49002e133c18f4491815600740ce4469951a1434666431f835a012c23487170e1e0c7a234c04b035a1c3cb56863716350fee6ff82c685b3145c532404b8096138c16c4313937a05141fd42d980962dda10fc6fd112a225c42c84688097012c0d680170996133c16c821f145a52f210fc6f116521b7c37e889d10a2087c8118a6e85b31b7c37e88950fb21c3c54c421f9a9e4a72025c70f002e06b4265804b05b2133c10f40c38462030a10fc6df139d012e0d686df002e132c26784911566012c38786fd0dfe225431b87d918020a9418988df042e087a189c637180228dc61588870c220c4a248c70f183618dc4e7404b802e132c42d881d0e1e1b7c0d686fd0dfe225444987d90a62012c28b8491054a2a4a456c5171159273e55986fe843f06b431b821f139e3072566c635159930160c78faa956314642858ab09737358c1718d64953318dc7698a99088d2bbe36682ad055616541c0838900692a0e36488bb11e21cc24edc635180924f628a8e2a83534a7474981a8915b142455843fb870a2aac24083fb094d216e0d686df10b62acc38788ac90b71b7c00b81450e1e06b442d88ad903a1bfa42dd33f29ee0d9497b8c24909b1c3c66745939506164a360cb930a921b02025c1ad0dbe1bf40258894802f005c5a4801709c6005c5bb44e3835a09ec5b04017802e06b438188950e1e2c6c31b831f098e2cfcbd48a50863f2d0c4268a50802f216c00b81ad0dbe1bf444f87f504f6276a00bc85b0c62005c0d686df0dfa225438789e10dbe1bf444a88970da61c3c52a8b1f115a24f428683851556138c5b740b38ad624ca00bc0b3002e06b45b9831f0dbe1bf444f87f51fb22caa18fc27b1a7502ce05981ad0c66005c577831f0dbe1bf444f87f5112a1c3c61b97a9173530de5298c7f149d2bbe05981ad0dbe1bf444a86330e1e278652a97a916d902ce26380b293b73f6458e49b994a63f7c5aa493d94aa2a745b5485b835a005c5bc831f84f62d8a059c6fb035a0c2c00b80b2863304bc7f740b383b60c7a00bc1ad002e02cc18c86df0dfa22543698a9d0e1e09ec58e86372f52111c2868b5716aa2d64555838509c70b14a7b4319835a1b7c37e88950fb2293c7698a52816706b436f86fd10b6295444a87d913f62c7c31b80b309c62db2059cb51054a02cc118831916fa063449e815690b71b7c37e88950e1e1b4c52a8b71199e2c7a08ac3830e71005e36f81ad002e1bf444a87d9022a)))) (q (q (ReplayFast.packedGroup 6 0x2d7c5ac85e30e22326a442cc23163e2c6c13d8b1c83ab07545f284c719de2ebc36b88ad287e0c6c6978b3322ee2dea0eac88503aa33bc2638bad1776299c3808a13899e2832442ca13110a1c4c36986f10a6a54b49b5864519de131c42d86692b7a156a509c63d19de131c5928b27165a293c26786dd0e0227d2442cb63098e33bc68c936b0c8a284c442871116b122163698b5f163a2d442f18884942733bc263863d181a30246038a6f0dba1c042678a129b172d346c58a689b1b363457b850b15b9363628c850d1c1d362e5bd8fd717791a5e36686969b0b18f431c8b2a992f5ab464b87f51b152c2600b8e2515522ccc5d78a6916f6145c5844d7b85322ccc5f08b6514d215a45de8231031e42da6bccb1d16b62d844268a529aeb15842b28bcc80c70ddc0314d7183b642c26b2d7f5022a0cc2114c22913b22022591cb231662190c5ce4d55800a242212dcbaf173e15a4599825b14d1216e42d850d0a2e2e8a69dcd3b16f5351e5f08bc917a629a42898fb890bf217c46486a894fb005c53e8be116f62ccc03d86371611350e93390d1047926265e48bd316f629a45b28569131134ee5de8baf14d22d347c38b64980b2ef45d78a69180a2d92584cbe1175e2d345b282310dae2c22696cc27267e1bfa694c6cb20dd349e1ef950a9a43176ca1981ac964718f431d8b229a3b1824a194cefa87e5a0c0e48f7499b317ac4144a33946635ec55a8cf30f3e35c265dc63d1109289e3888713144d32ae2429040994f3b643198f1690f71bcc43d4c7ba9e208ea525cc5b105231ea1d1c50d074525563ca8c871a5e22b46aa8a47149625543d249a5a36a46ac4d28cba99031b3439c83890b290fe655083f9149931969b5943f0a6a19b419b81c32359318600f80aa98bb28a45f54c59ae4619fa62bc78d00dd315636b8d7098a7329c81a4bd7872e5ff2526c65f149a0a3a58bd4d724012c466c28e7c96171c443898cee91f727ac482898712d6270447d89cc9613415c4444b039ace01ba2a7c4850a7a231c2a794df039238cca514af98dae3dba57ac4b30a592bce7d08ff295d3000475e81671f092b9e2aa952c95c73b041dc916c951b2a346c64abb83b63a9a554c7130e1e351a552d0430ab52a8690f92b90e612a367318b051a7a3f8c66c4a7b95c650fc29a80df27b128d655d8a3519f236043cf8d7494f3008400f86750ce608f41f1862c94c706840e481cb0e65296e62b8d4e949b50843974a2d9fda3bf40b39060901740ac02a931101561024067900883a7202c36e81d290171b4c37f86fd15ce202c44a8897151906be01e81ae942f0454a6c49ad82424002039c147027e01ca35ac0ab01ee0d0224bc6d3114a1bfc3d088330d6a1b7424b499bb00200da46fc32311bd22c66a18daa853f400c14f80348e7700d41f0873a87b70f6c2be95f086ff3facb38407380e615f401a86d109465c32039c37f0fde01ca3fdcaf511be28b457987028a631ddc298921b14c51ddeace8d272d5914c698285090a2a382228ec893241a1ddc449920d11361d3462a85170a62147235ccbd70e0516b637e86ff11361ae43898e4d10c616b468e45319162596c1918ee703a62c2454888868a3b34b462e8aa91542193473f44e5949a26b223cc6390c823202205cc4707da21843068ae1112a22743ce882d107221442058cab09ca38fc730853116060b8c73294a506ca11e2272c63d18a6318453d847305c6414c0c7929d09e601242a8851d08921fea205c89d10a2225441c882d0f3a2b8450b8d790c7219046948c5918ca154473294a505c610f405083c706ca102a24bcae1092e2b9471884e51a3918463088a7915d2368452d851715f11dde4cd8517162e2c4455287771615266e72a8d651336348262acd651cfe31546034c5d99da145c5494c5598aa596c62e4d2d94de145c6034d299af218e4320818f18c9314638186d317af2f5c3088a7915e62ba253cca790a2e14346284bd7912e1e9438887131a5a33bc5798c08951f2f5c5474c119a7618e43208c1088f71c443898d271b1611ec6944daf9eca36bc9004d3b981618f469d4d8b8e261c446968c091fb233ba69bc445301932ae73b863d18d5326e37f84470dba326a0c9c65f0de23a440c942d78df617b416b4a7994ee142453c4c27984e18f43208d8a984f309c31c8c208f0b34dc3c28caa9b5f08bc0c68082950f190c6104949950e28dc668894886835a141a04dab9c42190c63e4da98e1a3dba6d3c6d52fc936966f58dab079637226d1c28b1cfe4cccb22864d19353686386863d051621cc9998d189523146c3228a909b3f1bf444a86ff25de18e46444d9d9d3e21ca57cc50915f136462528a988c4f0e5c9ef86268d2b1a540b38ebe949b00bc55c48ed949a28d44768a1899a333440da4d6797d61e32668c50d1ace360c61c831d19a1359e6b38329065e3de26b3d34919510a366a58b1519c62934729828d1ce1291e5238e411cc634f43cf8b049aa75d646484c879aa6321c31c8c7a99d75b843524ca5872e08040198d66948b4f7404484630d55285e320863918dd28565228a15142d04561c581148e471c8c4494c9199220cbc1948cea992332441918ca49b0b34f41188c7a9af318e43208a7e9ac33bfc6b09100820f041c0714d77a3a6473c1dc8f489acb35947238e44961b16742cd915e8af3) (q (ReplayFast.packedGroup 6 0x197c63d433382a2080403d8ee129c607dc63187b70552064c377887f06360b841998e1b0ac2386c65b4333a6d608cc303898506665c9c79288c908c61a7c3ed800511a90cce93c83118ab21aaa100c07b1dc207dc6be8c630f6e054410084db26d614d422e865f235a18bc10d420182a2136c03d8ee103ee064cb62815118c6350c3db81a129c61bcca1f853505c208d4231855b24f21aac18885db04010c465b2831114d1096e6098c5b149a286211ac5350fb6075c00d8aa52dfd0806a1f831b0a6a064c37984630ab60bb411a82011fb908d63658a291b590806b53859508e20d94a12882d107212545cd8d6d19da2abc2908d7283ef0804102815100f60aa419989610c065e9412d8235066a57c43ba81f707b50cd650a895515c21dda11ac53926d608d433a931300de4a54ae2845719f9096e1008333052608140a8807b0552096caf8853d10fe5fcc19a8e33033a5ff212dcc472f4a14c412d433384020ccc03d44bf8552300c146877a86671bcc15482bf05f60bfc19984b302be5a1c3978c030ada19fa100c4bf2f4a3b840a88201048f2b8450a87408403080425f97a50c0601ec770829902a21bcc154853926d608d433a867300de3c5427795c5075a115c11d8cfd1fee091a100c4bf188e5e94770815104022b843a0cc971311080625f8c472f4a180c03d8ee129c60a640a882a926d650fc29a82350ce60b841c6806f09de0804a7686cb14f249846b383790bea4adc75c88ec897f0544837856d06ff08d426d428d8de63dfc0af81a1066a0c0a0a8c47d042e01ec15495f30de60dfc3db81a11efe05440fb828d041e25840ea827303250a366be84c708fa01ec15494f3180621fc06396e508ce0a320a8c07b18c611f415495f30de6538c253887f14524dd417094ed0e5a0544303838b8e821a920a8c5710716161c0a8803486ff11f403d82a92be60dfc0fb84bf041e1fee1399632897f11f403d82a92be6162c253437f80f6131c0ed847d055257cc37994e3094e21fc51486091b260b84315872d06fe5e9479284bf14110dfe03d847d094e085c1bf8d1b07161fea48bc66502a2245a526c79f150128e62a986a88d731e546bd81ad0d71279e4d08594917715b44d083308e6f1bcc154958f2b325afc45d873709660c0a47dd6ad11f51fee03d86f305521b442b687fb1035264e04c8d548d7706b435d498783ae001479288d491db3c94b5688ec8ff7312468688eb11f61fecb564985af2a510c355497590b65ab46bd48c780f60aa43ea8884915b01ec379929f2cf6221603d94e305be279a43fc6f3060612cc39947d5aab259ea123c3652e8a1c54002824703ca4e5c682471596562cc45278b27165a2ccc38a850d14711cc6b3d8727ad661cc2378c8fb124a5ab233fc0d50cfd1bbe03d86f31541178e5348b9f01462cca2b0cbe1175e29a45bd8bc90e1e2be22a5ce1f1cc60f2c73e44eb8276050401a447597c22cccb4a8bae87f32f846ba8bd30c66357a1b6cbaf166629a45cf8d0b17a6028c1bb8fd086d725bc5c7428d8d561aa42c492fe84b72ef4388825a84fb0bb45b641d5a49a519203dc07b03aa132c2678a7c80f701ec3788a4d06420dac13e917083ab3b8403d81d52bf2150c28d87d5051a0cdc13e9171002e34ea0eac28d00f60dac0ea8c6514f907561b5828d002e31340ea436b80f61bc452683210cbe09dc13e9747061f181cba2428d80f6131c187836d05190c3e06880d32b5a130c00b830b066e264c4c38ccb12e90a3603d86f114c6131c18795f90faa205c2a1831b06160cdc13e91711a1a005c5468c850daa0dac1468bc886d733e45538f6f1a690c466858bbd17c22ccc0c7854a861f1bc403d8a63098e0c2c1fc836b002e178c5b28a6903b6429c8758ea1031e0c3c1888e6d2152319a1b5c6f1149a0c8432f827718761a9216ad58f06d50a3653481db214e43ac750818f061e3dbc6c041d595522f6c5a68b6517c22ebc5de8d0b16661b942b286d708e60b5203dc1d500f611d453780171552329c3938b151b323a0436a8f6f1cf2131c146447580f611d46718d4b162a22146cc428d8e4e33bc267828c88eb075423a856b0de2005c337887f2e8e1bbc2ec447580f607542758d99002e11d453744eb80f607542758a6f002e2aa46538e8b0e4e352c58a8e291d021b542b08f6f1cf24dac2638cef0c8a394c4c28e70910b1f5c0c6818f118e39c2275c07b03aa11d400b8be488eb15ac378866f10fe535444285d880f729ec5bd8a7b09d607545378ca7155222b45b28ac70f2a01ec38c87e1169a11d46c54ac789960c2c0ed860b050a442a456d43f098e33bc18d8795115a4e1a537c5730cde21fcbee44eb94de29ec27584c7161129be0ea856b0de219bc43f974729aa29bc2ec4a7b83aa1bc400b85730cde21fc2ec97dd2e8e5354537c8850ddf1bbc13e8ac7066d1bbe1d4866f1a2e15cc37886ef0976410441d820d190122161d4866f2ec5178e10b8e5c83ab075400b8be503aa29ec00b84ea83ab178c5f285e303aa13ae14c8b3317922d345b28a690ad22dec31e831d0a265f2474e84eb1d59178e2f18b7916c62d2c18e86692979178e10b85e314de216a2f1c1d5110a18f42f187130da61e9444b8c070cd2111a603cfe9168d29be0ea84cb142e0c2c0ed82330c0e442a50bc56d2fea285c68e45e3aff2) (ReplayFast.packedGroup 6 0x73e5928ed5149d064e02a819300f608640ae84cf04420c1415481cf03ee0444107814100be062c0ee8fe500de182c0ea41f7832601540e7807b055215d410c8221137613ac063813b04824944267817f0fc601bc305846d03ab170c3c641cf80f60aa40c980550432240cbe6815d099e0c14265951f039e11c424281110f5a343457095ab0986062c09588cb139223e44e389c3133a1b4c7b441cf8ad6086411082a90aea132c37989bb0482164427585b90b2a4daca9a944e832701ec37982a900aa0c140ae87cb090a132c2b196ef099e2b8410c81fd091626ec09581930c060a6400f9599042205fc5f584a900de1894397878d0c8a4c4400281cf190e34bc52541cf95c2073c24b86b10b59073e608840b2bea11e463a41938c1220220a8c1fd1036034c1134083813a0542039c98d1229015603d805500e6020cb2082a9122e16cc059d5f309b5020e03d8ebb00f6015403980830166240cbe681d50326288c0e7419380aa01ec04181d50166064a0eac07b053201cc481808300aa088415485752be60bc40fb85b302a102ce37982a90ad602cc2e789a1034708342ca40838106068c26d408383aa068c04141d5834601ec03980550552547c0ea81110f5a136c06880c703ae23ac9b5943f0b7214ac79288d283ab22142dc9014834701ec02a8073044211f40fb88c680e701cc03d80550de6068cb2095f90cca0754365856b27e2016c02f85a309b5073e57088610d7635ea0d1c05500e607dc03d8ee10402073c43086f30526068cb6786b8840301ec03980550ad60aa415f9687236507de03d86f3055202cc23e93f1028e1fea041c055032601ea039c08300aa01ccb2084da83ab5a9c25d903280e701ec02a808300e6064c26d41cf8ae619bcbee41938de63b84531936b0cde487c43086b8810701ec02a82a92be615dc23e893300e615d4379868f01060bc404c809f2b5e5b940a8860b11ee064c252840e832725fc4758e1b11f505464758992810701ec2638055055257cc2bb847d126601cc2ba86f329c63b842a08a63094e34347ed887f14520d9418d82e10c56146c39685d30bb6182c041890b013223dc206843d02a232144ee89d70daa233a0a8c8b305da2072041cd471c3634341a582ed11422dc2039c07b05520154059856b0de6279c02a807b055202cc26d807b05520154a8f856b0b2a40542ed86f3090a12240d180b3211a15d49b5866f243e235c039838902a256ac6288d7a80e701ec15480552a3e12149b5866f202a02cc24481a3243e176c8468d7b18921bcc628405580f61bcc02a8073010608140f8958b255659ec06980dd18c650fca51853d0342064cbd2833483270aa4601877b02be4d7c7bf408380f601cc02a86f30106318c113867b253e538c16f84a9039d020e041807300aa566414c86032f4a064c095867b044e5accb3d80cd287e528c959853d000a2b8450a825b08f6125a0c9c0832f4a01ec0398055115a538c24282df287e091a041c07b00e601540418c63044e19eca7182df287e136a041c07b00e6015437980830cf61cc2041cd29115901ce02a807b0de60aa4af9847d03fa1f54393405581060b1403984db00f601543db8c631afa020c3798073032607541b4801b01c60174027867b183615f415484631606181c0eac08300e6064c03d80551afa318c3db86f3055207547708fdb05520b0417f815f0292006c02e8ac508110756039808300aa136c03d87b7287e0c6c37982a9058208d417f84b71a1e500c23185970bb60dac4b782ed16d101ce0ea807b0de6064c02a847d05aa085c6868d7d0552318c3db808305820bfc03996e5052e523408284a5096e181c62b407380f6318c3db86f3055207dc039860700562b1435541f780f61bcc15482c105fe5ef470d84c7094a12dca0182330c0e01bc55d80050ffe2ca4c068a4e83ab01ec0c982171a1a020c0a3813f055257cc02a8aab103630cc49288f711f5064e03d805501061bcc15484ef2b5a0a3c135865f1d220c6c9b5872f0a36055c45d830f05121e5425f8ae1102a2c2c519846f0c825ab20abc2a92be615ec178405581060b1403d8083055201540c997a510c2055c60d867b048615f4af88a231a1a25d20abc05500f6064cbd2860301060b2438d821708fa131c511873703b635ec6b890f121ce055c3d782ec8327020c02a837f00f60aa4af98217098e04fc0a38aab1036317ca01860911ea2b34698405580f6020c15484ef0326180c0ea805503ee57c4246854e83ef5e9412340558cf65e9430182990a724daca1f85351aa2537c33a92712806265403783ad2d061e347d481490036015422b80050bea1c520eac2a909de57cc263813f028e15ec80192511a72500c03783ad018e11ac698419380f61bcc50b88ba82a300d41468778810701ec0fb8c630402499c10287b702a21bcc1548333052625840ce887f06360f6c04181d5090a064c06b8c850ac1064e6868ae107f2343457082ed103a5ab2041c79500f61bcc0c9826b0cbe020cba1830f0e5e1574144851b08ee12fe5238a351a5e2b844a8825b84b6319a23bc815146611dc237ca7108de307a1edc07b0de60aa49b5865f03aa12b415f82fe8667054426d807b1d7608040fb936b0cbe01ec0a884bf1a1a23acae188fd0de10806100807b1dc207dc0a886f305520ccc26d936b08ba))) (q (ReplayFast.packedGroup 6 0x11d42f68b7e88eb111c59e86df16d61bf444f87f50df601ecaf08ba0888f18fc22385ed08ea146452b44758df601ec59d8b910e1a557a223c6fb088e0de428c850b14a2297403d86df14d6294c39186fc888f18fc37d88af00f62d3c0fe844688df1b4c695421f8da6087c35986b12b6d11ae991889b0e9a218c2af8027286a0ebc515446181460f2c7ea44578cde4daa1bbc57f06ed00c623f803083ff07fc54142438aee090a21bc6cb1989103e389895e8817120448543f98a2a3d421edc27113690f16070843683bb07745ea4395965617a4598437786ee0dc467d43358da622bc19a8872866714541b7833283f307e4627438382be1f2a1bfc63d0c7630621b5cbc517590da62b6862d0cc25d1a19ac71118d10cce36980c3112a1bf4358953e818720b406143318df2336c270431781c24a82157c22106050a3e3658d6e84fb24f472a42478952156a121c2af11ad085e37b92b9078a090c90f868f03fe4bf425e97de83f3190c31d8c8883ab22bc0fe96ac82db1c4c54d415b87be58343f38d69085e40f2061cca310e501d637d805506660aa403a86f70ad6030c18289bb0b2a547c9ba814709d660040b68766828f088446b91b31b2a056ca6340c380ea423437d901b06ca01d4846814706660aa410b8e2d0e06225444f882d0fea075424a87170a2e030c5298a5514ce1e4499941d58df6015414740af815e5a1442f40c38df601545d88a6b16ce07e4508407586661bec02a80750b2a030c2b8856f060a26ec120813b09d605444cd40c3842e051c19986fb00aa01d419883170b2a15bc9918247112a224c9068335018622bc098885b08ba330435a801d1d29030e0ea80c30da6202cb84853f29be09f2061c6d32e12030c54b87491af1030e37d86d30a7e030c0ce827daa1a5a0c28d8ee71af1030e7d4852f13a501d603a83650666051c10b8317018626ec09586fb00aa35243699323112a20b413e8873099e04c213ec717093a2c9431b8baa8187085c0a3833300ea0c5c06183350df60da402a83170db6352413e86fe86d30aa402a813110b6148c2c395f084fb1bec02a831706ca0aa413e95f10b0e148c26d427d83aa1c5c9918895105a1b4c1b4832304fa0b8c5dc8bb72b262c9a19ac37907f222ba18bc6fb00aa35245d88b3514d62f8c5ee86370a2e2c02061c075028e030c10b82478df601546a486d326462254449920d048e21cc42d851d13c1091e90281d510ae596c3188b6081871bec02a8b3516ce2f8c5ee80c317cd01d61b283330df6051c10b856d295e1824123836500ea0ccc36d870d0ada051c10b83170dfe04c4a7d885a862f1c5c37d80552646225441696a708e21254147cb6d19be09f2123c2a90df601545d88bdd2bea225441682e32be22efa03ac3330ada1bec02a8147042e0de4aa0926900ea090414788af072a091a147c6fb00aa2ec45358b671422175c0fcc71314e5051e0fc86fb06660cd4b9a8147027e0cc42768aab00aa49842ca856f0ae2206c62f9251018e60048a588f311ea245426384670646331a0fcc1f906660aa41bf41f9866a085c991889f0fea224c906831707062aac1ed81f9115e0754b55828e83f31c7c0fc97690c9e55f4895851b29860daa1fcc6fb00aa07541ca82ec87b70cd410b93231126483444a886f15561bec02a8299199218240a588af0e3e07e42b2864f2afa185c8a3922d23310c5e37d94af0c122aaca578335042e1bec02a8317072a22bc1ed8b6b0a3229521edc70d064626e21b5c8df139d0c5e99188950fb2221c80b86450a365d1c117836b0b52063418b82ed16a10daea6a836b0d52275466e4395a71a190c5aa832316d50dfe37b856b0c950db6b728082866b2aac10b833486d71a6c91594d4866b1bec02a8a6b16ce2e842eb87131fbd0cce37d8211002e0cc41b2856d1556085c19a9323112a224c3ec882d241a1b6c00b8b370e421914314960d045e0da4bd78317066629421b4cb5705c62d6219ac2170df6084455586fb00aa2df459a8a6b169e2d9c5d885170dbe1c4c18e86ff102a092c4bb4333831e2d0216ad7f5002d084610882d4861f344c3218c0a85ab015416a830f06f2131c1a5430faed6096e81d825a85ab22c45ea8a6b17422d3c5b385190dbe1c4c16b86fe851f303c68a89da842f176ca5781ac8423084402a8217051d091ea5785db048d0a3e00b94af0bb60a3c123c887202e191428d9747066243446a181cf24d203742428246842f005c19884cb1aca343c10b428f946e06d464886431aa5084600b8211295d0a36b6c903684d7176c674828484b72cac3218b96848f067427f4235837622a210bc30b058d084602a85db16fa2d3c13d8b66840329ac2868bbe83fb1c4c5b341f78d4a1ef487285ca83bb17a45f341cfae8e535411e80e119b9064e2fa919a80ab01ec02a8193039e0864afc89170b6612a4b5341cf80aa01ec0c98d7d02ba086418284cb18c60aa443d86f30ac65bbcacc95fd0f9607f44dd84852e863f6c26781cf03ba118411d41dd80f601541828193099608646be85632dde318c154887b2bfa057437987cb137656640fe9743090a3f6c26781cf0256007c05883951c360db45708d0d035a125a0e7c48515c234340958471005e43446708acb08c20d9410d80a108ea2b846868497039e18dc5d58ed514c9075658f863716ed) (q (ReplayFast.packedGroup 6 0x15ee50f8a2f0fae28922b1c9f713f61f5c4fc44bba2da12ec1db8ec08ac329945298a5d149e29648408a508a9f3f1c76283b31f89152e032806b1e6910be21786828a730e142cb4531a2a6108c8ac452b825240921c1d71713d5016e295805b04160e0c3bd452b85520b1c105820d07061de2290ca0714c22d743cf8bb48a3b1814385450d8bf61c2a285cb2b05162f42283ca0d13ea0a2c4fd44ef975e2dec5f48b6517b62cccb4b8be089db2c1469e8e630a962c440c790ba851f1b1414744e38c9e47aa270cc5922e9130e5798ec1075e12ee3cc90ae892f5accb3d928087071b2c2b786f90e520e0c01a433b8df20cea1bfc37f18690a46158829089273a34b498e890aca1ab21fcc64307f1123690f8621079a587a240c365286507c6ac89432829b07c40a6447b8ae6240c6ae4479a40a18f43188b2e88ef0e041c487288437117410d43a3941e29a45de8b65175e04bc1d1415798522a046388c8b18b6304c0ab8c6684eb09d435141578646147c0ab818f108111be5e4851314d10f5637b83d488d72eb45dd8a6708d31e7c5b1444796da0dcc5b441fd8e1a07f21cac6390c822cc2090c08d2f2a5bc2000c0010242094480e4379ad0e0bfa1b8c4ad28190cee1589706866b1fbc1f440638daa1454031430f86e23ee2175c63919b10b5e386864d2b750aae5b6905316dd0a462448f7c84f74aac17f4037b00216cc01b40dd81ba037c34242118ae633a2100c1010e0d072e0e58d5720b1072e0d981b72121055e0c78c3e80f7111c37d857f002e01ec15581570bd207745ca8b7914ce072c5dd850d08de19041ca41cb8df615fcbd2857303ba17a45ca821f16c5055e37d807b02ae080423481ca84031bec03d815705561b54943821104f61b7c37e88950fb20a4431c820110e50a466a6887d1ec909ee0ab86fb00f62d3a108c6fb00f62df20e5c6fb00f60aac37e889b0e9a22543ec8447002e072c2b9960d0c8a055c108833b16f908466728cb51cfe2ffa0abc27b04224c8c44a870d002e072c2b986fb00f60aac2bf82d702ae5fe46088481066909ee1089323113e1fd444a8017039615cc37d807b05561b542bf827b02ae304445784c70c2109ee1089323112a1b6c155829105d60c3c547874b1635084600b81cb0ae6111c242821083971bec03d81cb055654ac00b844716fa2d3c1bc92871b3e09ec61c43798dfa22543ec833b9b5e2d9a187c6fb00f60aac0da8323092d0bae36a8ca91962323454286390b790a46155830e83970a4438686fb00f60aaca9584470afe072c23d8d2c85af0aac19d830e83971c34a95801707be056c36594d32f06146c0e5901708ee1e1451081b4852315fc14882eb09860bac16b86fb00f60aaca9586fd113e1fd444d874d061e1c5c5478da308d62fe2175c2d70e1a1bec03d82ab2a5615fc3018c2716720a6437e8893241a005c19c86ff19a2123425d91910a1a578c6bf42d7802e53ec22342ab855615fc16b42ab85d6005c223837922e208bcbc782ab08f208bc37d807b08f611a457f86fd112a1f642499201182a4a1c977449398824bbc5ff447ba646225444e889f10a21fd4af0847a89030ddc977447b8e1a0cec977847a88f34cfc37d807b08f2360c61584690e2224ea23cd33f264622bc44a889d0c821f64428847b2f5e3002155d1712e3615cc32e941d08ba5ae411e801f005e0aac518849286f30bac37d807b2a561bf444a847906f21bec03d8aff250e4bbc59a437985d611e4240837909870ca47c044bfa39a169c8b044818df601eca9586fd113a214425f847b17fd0de637d807b06f22c7a23cc57f0df6181c175807b088e005c22e917b1dda41b41488339194a4a1ca2387871292358a175c6fb00f6005c22383df2e3654ac175847905d6005c22383df0df65c6c03d952b0dfa224c9068b1f09022cd223cc3df0afe1becb8d860720da19041bc847909862f743868a211785130e8108b0e88f30f7c013836524d6579c988801f003a35643658ab886f319045be8b7106f22952175c017088e0f7c2bf86fb2e36181c836807b2a561bf444a882d097e2fe45f78bff17ea2a8c23c8bf1252e39cc28d82ea897f1bec03d8641169e2d0c1bc8a50843f36bcb0687e10c8a087a25dc6df0dfa224c9068abd1526122c55b4497a50e32746508c950c721b6c618448d98563004bda848b8ae6055a240d00b1522250223dcbf514da2fcc28f929c88f3005c23f94d30a3628dc80b447793de5b1c4214475831a5e0a234c6df169d05b6388816c86f3144c457433b88d2144c19d437789c6144c9a0433b8a0e2a2a187d323112a1c3497788af0c722fea177c47f04235834a6986452cdd055e99188950fb20cec76497ae8063055c03a8031172d055e01880750422055c18782ef098e2bea187c03100ea23bc0ab82ef81ae1bec02a88af17a9084617780d70c861bec02a8211006201d463e8f8b061d0bbe32186fb00aa0844018807517ee408463e421f917e402a108c07500621bec02a8d8f0db61c34177815701ae2a1c37f41578df60842018c6fb00aa00c45d084470062035c5b58f8b16a900c623a834b088e18fc01886fb00aa035c6a496ac806318fc22380d70df601541bc863f088e035c10f836506ee452c018815729ed11d6263837686f34a1cb564377888e0de431f80d7115e0ddc10f4447888e) (ReplayFast.packedGroup 6 0x5d1a23fc6e90a1911a691c8241011910ee15f807487d30a648a6432f865e10ea1f1c50b16e50abe36786c7055d0a8e7fc834884eb18d488d42618dfa4c8c36e8de68337466c8a7919d1e62461c01f826107664d4205bc09f08d23ffc05b83e907c6033c06f8274816f11a43558fff04020a8c04f80b703d613ec23f819b265e15ac02f8821255e5b6c1f284351361066e0cd8fff1f6e27541f244c1930201f2246cd051e19066e23f9597016e080415181eb08d2027c35191f1086a38cc342858f27be02248f89571262e0634105873b2f5a066c08f80e3057e040417c818b267a2ac42bd447f88d2164471986a2816f11fc2c8809f016e0cfc27f447f9ffe1b2c2b6956b09fd058e3d18162816f13e427a80b708d2027c3518e330b1e0d5402f883b058a15242609702840311a435586a323e210d4719858f19ba5a0c27c82010ab511a604f84290ac615b4a1994af091a33741aa846908c6267c3de85a9106e066c2a444698ac650cca57805f06aa10a466e856d013e16b423487a311b911a62b194af091a10a4a198cdd0ada267c23f85a9041620ac08f84688b372da444c8b9088ff158ca57820b0546158c2b69433295e10a466e899f08fe12342d481250dd61bd41aa925908ce03fc9aa882b0996046408f830b267a27f45088a0f13f228244fb85e7065e12fc44341258da24934092882a8ac7420c82893c4891b50cca57805f013e0d542b684f5096220ea234c2bf05f10c865bd8b6506462fa2151c32105450d8e1b18595254a51ec3544363a776022435442a385460d541b1858f084b17fc02a42a387ca55ac21a8734844b023493080cb003a058a0ccc05508d208940cc961d111a0c244fb8a0b13f627e4506898f13e9066602a870900aa109411284692f220b1c15186cd03324014257917483331914337886109a227dc50589fb13f227d40cc8a0688a7133402a44258cee192a1e4c2eb1749089602a84692f22059411283c51dc20f2421284cd01d21f221e4c6e714c6150403785db02ca4ef4bca9261011a364c208801f004203340e680fb099a0f8c11e928115c20f2432285b71a1a130c22987090ca5114e56b8adb0daa29d465d8aac878b132402a422580aa5874234842502ca0154b0e86e7078a3c549de8d932f2a223455082b301d2114cbc89261011a01bc2a08ee1003e03340e68a631fb6089433144698bfa245a212c0550e120154bc8805502ca03a422984c91dc21092074c6e7096603a4783442582ca1092229c5e903b51096792806f0a4217ac2348a66878b0154184808d095e073478343b1940627e42b1818f13e50e8618394e2866f311c8b88e1a865712340e742959a825134351426d8c7e0ec41df8f0484d750241e29266839b0334065833681d3073457a402581d22002003c007084a0a542fc8025171215b413697430cbe566413590de84db2e445b4832b171e001c2ed9323113e1fd4136429586562e3c00385db00de2e44991889f0fea2da4136d6ab16a509ae88694d5072e169c881402597160cac14a826b0656001c2ed8b8f17121b7437e8893241a226c4318895004a1a1c2b2891d12423a8432788472ed24434abe85ab037a295c34d869d04da108c88390f301e22a749b242959716001c2ed832b171e16642fc8b8d0c620a545c893230c9250f444d910d08a6221c131874d0b6e16e40de86932206437c20c80f12f190a56195805484d701545c8400786562e3c88580d7035a2cec14a857304d6001c322866f172206545b4429586562e3c14a8b888657585426684d1170a13244fe8b8107422da42cd8ea11d463fbca018eff06562a64880432b80de2e445c0850f170e248401f8b210c824e1c46790b3037a0cac3b8459b8bfe10965b48b8d05322c8414590f2874304bc52b42958bb6035c0d68233286652bc468856d0c4e437c2cf9102804b1824b30910a800f52bca19860d0afe442c886974729aa009488184250b36001c06b82951dfe0e841dc90f304ca1a2c32a85f30be10096a1994d5295e5d1c0f9805f0ada442c475802528665d1c2b6891f0c4d17ce4338878874352bcab89746804b0d544b44007884a191488580071dfe044486f957121e6502c43c9079076a441c07f86a5049d001e2cd83b9000e17cc345868921e6441c957939721be254c47f40078b361094432886b0ffa1d7c1d08007004a437c08892af1dfe5d0487942958c8a0e643a7910b0b3615fc06b869f0f160a5435691070d12379488f8de28d5b442c2bf869f0f160a5432283990e9e166c06b86ad220250cc4db880510d217c4343873d2c3a1da2356c0ff0afe1a7c3c582950b36035c35688651bca1ff4a87909b049e441214ac2c9076a0ec488391010ee60a540b281771fde054c831469f8b36035c403886b136e440435683b50d3d1ab62f886890d3f4a94883467f882a0fbc8fe4675838607147834673966e59f2332c5132c2d198e261856088d33c942f584688a4314845d34469977611a45d6466195c63c92325d2810cc645d231fd11707723c0a315c3c1076a3d0a314c69f0fd118863f790828c2f511c34e9531250118465c68b691712417c5c84603803a33da2f4c6e715cd175e4f985171401111e2238b7285cf1b5436b8ba685b70b6c1738bd88b97496c7f245bd819651f22d6c0cd2845168e88f96d10d5515f64d4977f2501))))) (q (q (q (ReplayFast.packedGroup 6 0x380c3af8827274e456420c80fc815303ac3b580a6808705940128043077a023478e404380860594a2d90de808702a478e914d1f6603d41fb87651022208c44880431cd60924899915d229207cc4e5827f047e4554306977a81eb1ac478e40e5883610648ae87c722b1036e012807722a212dc989946b22a64ef4899914d1f66094413440a982ca02a2064d3bd1f6502a6012808c814712944d04025a1be028c06780cb019a18bc0808fb3229a03d4012876501960334067862f1f6603ec78e80390366194c8ab80e528e21ea4054915122aa0fb466e40258372404406580cd019e18bc7d980fb1e3a036c8ac80c925f61d6470a816720ee12dc8a980252e96058a0dcc1b301b645640518357216a06dc15e80cb019a033c3178fb3012203ec78e803902024534329915701b6456420c80c901ca44cc7018c7f04a21d5c132825f0ec645748a487a9015208dc8aa41b381b6028c36784ff0b7a028a0b1c16322a906be0bf940281eb09441249133229207d411e40db8ca6455c06d9151035e1ab478e972f0eaa1ff44d180f4835f05949d090de81b7194c8ab80db082e03d6257915281b7028c329915701b612bc259915320ee06bc3568f1d1d96495407a41af82ca364c0b280a31e3a059c808812782361a5207ad3cf1d3242d206dd14f018e033c06690df0cb6453413180f51f6603ec78e80390122032407284b320ee06e49b140a38d5a03d47d9865322ae036c8a984170146032406780cb019a031c78e90df0aaa196c8a681af024e03cc0f59151036616348aa806f0a8a137483941eba1be194c8ab84170a3603240728ea9069a07ac9d18e1483d700e43ab875f0ec61fe441380a706fa1144332844e81e7453489980f32676010a0d9c3550aaa017c2c692950fc601bc2d3839103d612ccb47840a835f03d478e8fb301921ac41f680a301ea3ecc329915707e245541fb915106aa13e485a978709ea031c06780cd01b6454c86f865b229a105c03584b109661b4483b861f0366278c8ae40db895e028e3299157019e032c06691590832036c86f80fb0c5e040478e8fb3229a00948a980a3024e067e25a84ab033d049e064865322ae03948ad8e030d225512051c0db004a454c06580cd019e194c8ab90df0c5e3ecc1f683f121724552012c0cb019a033c329915722b2437c3178fb301f63c7401c8101229a03240d79155024e1114012915d04ca4d448ab83f722a245341288249014644cc8a4805f0c1e16343538a66824f06bc8aa80cb019a033c329915721be18bc7d9809101f63c740328101229a1064064823904a209248999149139609148ae860d04ca1a3409389e50a4a4fa441242398196033406790df0c5e3ecc07d8f1d019222443588764835f194c8ab90df0202453406580cd019e18bc7d980fb1e3a10640648351035e1ea49638764835f194c8ab83f101920334128824922664524122860d07a21ac440840dba2b2036c8a980f51f66437c07d81630c9645520b1c0fb1e3a00e40d7865322ae10640648d97004b04048a680fb1e3a0244035865322ae106406480e5019e032c06383ed07ee08dc719915122920d5466e825f07ca183401287bb26021efc3ac876f12ce385407981b720ee059402f90b5023e058a012c24904be01ac11c951d03c644cc41586b1004a06dc0dd90b5023e41da11bc3ed07ee0b2c1aa9150835f4574372809100d6194c8ab8419019203941328511103e214c00a82370376453c33790b481e73c740d7913281b7194c8ab91590832149c32a915506b61aec7d980f301ee3c748a6826504be1ae48ae914910460b2c3ac840501b51aee8ac85270d7619548aa865322ae106437280c90d72208c358c7591c05195632991570832195441187590dca0324131826504be453c3588fb31c061aea358d1490ca6455c0798f1d0d62456c72c892d22651ac68ae865322ae07ec06dc0db22a11956064865322ae039422783f107de3ecc8a880f7229a099435845278a4e195235cc0c90ca6455c072844f07da48d4064865322ae039422a851121de1a1c8ae915b0b6e38cc6558d688a4f194c8ab9159083203240728091096e41dc03381bb0a4d1ac6877915d03f6456a325cf1d0072194c8ab841901920fc46cb452790a6149c40f84dd089e0fb41f8864a8193194c8ab80c922b60f0435d464ba46a4552064c6b10ca6033c06485b70d5a192a064c6b1019e1ae436391512462166468484b720ee0324372d14d0202437a064c0c90cab3ecc07ac0f521bd0326329915722ba1a3413291590376019c20d80e50122259c1ed8845229e195430688f101924522363c65322ae0ef435dc6ad1e391ae625786b18ca61e9c356c0fb21bd1a7e30791488d2b017480f4693895e4562337cf5b20ed198e25990768ca7040c86f464b9e3a455c3d383bd2462454231fd21f19d5138637283290c9a51fa1ecc77507b214f427046278a9201d228ec3070a3917ce31d8d368a9b0c6c399851b0a9913962b683df090a13922f8c8b92e2117a62c6838c8b571b943708ce684c3176c36985f904c230b499345a99c6a383c1b78dc889f313e4bb041298d961b3409445a7893e0e4a2bdc695000300044d6448d812a509a1dac48d0af60ee41da8f088af7448c1e08f048ac700b4692830c8a1b27f426b8b808a1752bca19805f0416305c6a744fbaf1e) (ReplayFast.packedGroup 6 0x3eca020cef12169004e9c4807c8013455c0548009229a004c8ad869114cd004e004914d01e63c74022801300be00a480880ad021641dc01c858d0372228c124869e801303cc0149011015a042c83b81b901e63c74022801300be00a480880ad021a42d404d810b20ee002408480a922ae03ac0208039004a06c470a83ed07e21d648aa83550f7213e40f991592292106486f80fd197e45748a781bd0919004e07980a900263c740149011015a042c83b80390372228a009c0a1004a004c14d8c2481e703cc02240ad808a455c0149011007203d4075804107e24efc0534045a2ae454402287650efa4bec01c80292022010409980292022042c83b84b71346454a054c68722ae00a48088041015a046c8a980a901e64542054c4170151046e07580292022010401c84af096e456483b801502161e0c3b192c3008a029c09a915107da123c02993f481530fdc1d780a8815b455c0149011008200e478e89c522a202b40d883f101eb00448aa40ada2ae00e478e89c522a203ac3d380ad095e45548ac954b01c71d9497280158052404401c84b72fde41da009cf1d226600e4104914c8007009400140118052404401c8011015a12bc25b915920ee06ec47092550eb6385400940118022455c21484010fca437a008c011002703cc78e401181d603d48a9841700524044020835500723b2c03e877f25b21d543ab875f0ffa1d8c413839f0026046c83b84b322b2437c00890b5036e069c4888197014e123c26e83ed276655041c69013039d00461aa915301ea03ac01c80292022010403e875f104e105c3aa87fd073e004c08d9077038e12cc8ac84ad00d6024404f802502e65b3408e843501c6004412e8015229d04768a98417007200a4808804101d601f43aa87fd074a01ac048915d1886456c08e914f04e2005208ec0390052404402080eb00fa1d7c413875928ce50348a685870a22278c03785251479046e01c8ecb24aa105c04f8029202200949e797e91db6437c85a914f22b2060c27c860104ee0fb48ae938f229903d621e87a701e7021c86f40ad895e00948ac80f328f202b2079c355086249641cb802501ea48d482e822d09ba15cc09280f322ae093c233908d098e0e32079c029202200e40128419096e41dc11a844b01ca03ca07ac431004a100420291571f6603ac20c80e520ee51e40dc40e5812200a48088039004a042c0dd92cb04ba1c1c86f40ad9e3a12bc0149011007600e485a80ad07da1004202915703723ecc0759077034e039405340adaa1a48d2033c4e9032d010eb9793570cfd00a6033811d0086454402e84a506a600a49c8971f023603d4bfd4043808602b40e19156815b019c012942f1e3a02b420c869280cf0094021942f1e3a151c01c915303d6455c3d3841701de02b48a884a503ea0fb422788230eb2019a0fac0ad22a203bc021854700720094a4d971f1f660d5470a91550ebe0fc43b641eb8086070e2ac90de815b010c2a38039015906e625b87a683674574132914c83633854073943a81033c7401c8080823b009495940adae5e1d7c41380ac81cb1d849e740ada3fa00941f680ac80cf38549598fb28087010c86f817b007227f2021c025285e3c740339151077e0394aee915b0086455a04ec02507da0fd4b0185ad106e4552033c09d00ce04740b1c05d09a20522079d49b1f6502760338603013a454c079811da47e437a079c039004a1344375935b2cca3c742c3915b077227f204ec05d00ce4e441a9838f07da03cc85a8029005e046c08b9077013a03d62b58fbe813b0d4c01c8397075a5ac49ef8d0122aa03842099159279e13a43c1880f07a608fcaed4029805201749c88353071e0094360862725665fec2fd85f90ad20fa2014c05d06a64e44015809d005223acc0197f51a8a45248ad85fb0432005c1c140f380ce01749c881190136206c1a9873917d5039601283bd285e3c72056c3f7015a3eca03bd3891c29019e0a281db21bd010e21582bb033d00e686f816500724e948ab4039a1be059401281d7007205949de90df038241dc01c8f1d02ce4c7480840398086454407a907701e6034406f80771e3a059c808805d094a00e41a9899524b20eb4255856b107500e6021915101ea01dc78e907702ce404425290df01e606fc85a810f0386453c0e291590072034407281b101be3ecc0758091087a3aa48a987a7036645541aa8067132a161ca8695850c1a348c8a4862322ba528c81982710e3a379c9718dcb1b7a16942d082cd09be139c36140679f66437c07981bf216a07148ac915300ee10f43d380f520ee06cc8aa804322a23c740b39011094a01740e1914f0072034407280df00ce03ac048816522b6058c8a790b5029219ec60d811d2f120f343068d23229101de021915102ca009403b41b387e221b20b1d15d18861a241ed40f381e6437a07ec279086a4e6a079c165004a075a01cc02502ca010c8a880771e3a45347d980390d1a1a448ae915b03f6454c07a907702ce40446878d9107da163407940f5a1be059401293b08073437c0128165274e456420c80f522b6010c8a880771e3a01948a68fb301d6024421e80390f4e07ec8ae826503b6151c07e87470e8a44cc1f6858d2c6103f60dd8085896e41da01cc03901d643dc3af8827010a115207ac02502ca010c8a880771e3a45347d990df0782)) (q (ReplayFast.packedGroup 6 0x13c366824103120b1a040c01b013a156a03ec08700fa17fc2fc946b00aa048203ec01b013a29142cb87730ab5006e29a8077010e01f426384cd003601d4040401b8a6a14cc03b8087003601f42a984cd2376131c2c4877b002e02066c684ee80fb4cbc84685f900ee131c02f856b071e5394aa096a70ac5006e04380772b9e133429a96e5003602b451c401b813200b400d85f9265e036c1c78a49002d01de03b8425013a117403b97132e3a46b4ae180870b2501de040809d235a423422e8087019201dc055807d004210cc05383ea8193027422e91ad010e0322040c09d235a117404380810193029c1eb408188ba021c98180810d5502762ac80d300aa037406485f90d52133c04e40dd899e516a06dc8eb12d624144f589c108c22732069c5590bfe1aac080942d223d03262ac86ab23e249e2060d44d24660d7c2ca40b5a10641442b78594815b034c06a8684813b021c1a080dd03ad021e043845d015a027405a81e5081a0f7c1e38eed0b1a0e142ff836500ea301205ac09d010e15b42ca93af198102b604e80870ada1174b5c9278813b02b42b68087013a4c0c07b8595071202aa04ec0871982021c1c0856d08ba5fd404e40ad810e46b422e856d2d725fd4bae80ad099e14dc78a8106815b021c2b680ad0b2a11748d696b9080a18b412384b12f3502b60438eed08ba15b4bfa858d2f560f7404ec067013902a628c86430f49029e297855a813b156c1238d10810f0274b5480870ada0534bfa877b041608342668315194a0ce4100858d051a02862ed91290d0e133c93093b5067219cc0cd8f31233646747e191870766094c667409d899a0c542b680750b2a027419c8cf1099e131c18597251a0e40b204ec56d0b2a0aa4af895f306d243441954087adb6571a042cc43029d020622e858d0bf2104402b86b480fb103481e807781ee5bc2035c23f29323c2a033c2ad0a923202026c57304ad0126507961d1421011e6b1862b23960ee47a240459f7a39ca021c50f24d60f7c1b2840d092a028423884751cc90106b7380f1069100ee2f18ae880731c0ca6481dc804b1594327802480530ca4a3f40258c6e08c4152832e802b1b742d54013a7f64682008ccf121fd000e0098f1d0022437c0019155012e00a48088039004a01048a8804922b2107c00a83bf077a456c8ab84b70856156483b846d021606ec05386a1259603b48a6401580924564014901100263c7401d8011002a49543ad8080808300a480880131e3a004400191550072009402181fb22ba01048ab84af096e456483b810b0376533412e8265052e4532020c011004a01040e193f8808300441f68085004a0044bf68fb30856000c8aa804303f6457421080131e3a437c02291590aae0102022c0131e3a039c0149011007600e40dd80e511c242d43c181a72fd5010e0098f1d0022000c8aa80292022009402191570856011483b97ed1f66039c2579159083e06ec00a80e50f0642d43c98066808b12dc00840438022021401c80131e3a456c1e08029202200ec077807d0eaa1e0400888e103761a4a009c04521bd0046008915321be000c8aa8029202200e402391570086490478e87a7007603bc0094043808e455c86f80110a8e010c0b780da8087011c8ab800322aa454c20e8f1d0f4e010a023d0df0ab2437c00881c1004a05cc0ec4043a1be000c8aa8029202200e401d80ef008601f48a8875f104e113c1f683f115e23eca008c011000645548a980470f06203c72d84dd0092456427490b521be06fc0d04049a1be071401289e8808f000c8aa915320ee00441a8841d009200a4808810b00d6025c01c802502a63b6c9e797e90592456485a914f25e244cc023804d07a2204439f81e72a2e4522026c0250136180400195172bb5012683b915300064554014901100723c7401d8049013a5d2a024c0490052404478e803b002241dc085800322aa454c1a8841d00d6437c04b80390f4e0ee48ad8559040e4574020915903763b6c9fe87830f16078c407880707a20e9c30695db0ca24b2c07694992299010686f8039004a021c91e8407014e3ecc07388cd0081012601490111e3a41dc001915522a6107401c91512bba0122008c029202241dc085800322aa454c20e90df007200941f680a922ae01dc8a883f51f660134aee8011010e4562024c04928360276401880724aa1d7c05a88e080ef41dc054915707da454c04e80771f65021e2ab967e80ef437c03b80871e3901de07380292022042c0019155083a437c04b8039004a1564232967f22b201dc0dd83b92596029c8ad409d813a02a61f6800322aa437c1f883ef1f662bc48a840a78d421a6c0d9409da72e455a004c5fd2ba5000e86f80091f66000c21484030fc9000e8ab800322a200e405387552e5e3c740c2809c814f000c8a887fd0f02268c8a984af002a456204ec0c900130024022c0252ecd002605080910006454401490110072009478e80e70012069c85a804508620d6c25784b70e0e456483b825d002a042c0dd925525961d6c213934d22ba0f3c8ad40459e3a000c8a88029202200e48a995dd09821d543fe87812836030429888e10cc5002678e80e7005240440019151009200e40048559008a577404e81b0808b00240149011000645440248afd095e0fb48ac80e3014d004676d878b100e506a001c0030022) (q (ReplayFast.packedGroup 6 0x1e2206ecbd100f6035c5bc8f8b16c5012e36d870d14ce04bc28b870129922eec44a889d113e20b43c787f52eea0d940258bd100f60dcc977837b01ae2de41768349157e05aa025ca670a2e3484025847900fe2c8a056c0dd178e02b45d68b63113225c428f8bba81bb03745dd8a672bc21fb441684c713162eb206ed683031a1f5c5b140ad86521b8c2478bc70262462428f8bbb090a299c09795e10fda1fcc3ce88510351001e0568b3b01c6037426881db060e001a056c0dd01de2da452b80e3170a144c0568b910dae166c695851f17062c8431b86430c822e2c5bf84e5170d02b652b8453170a144c03780e501ba3cdc5b480eb01da05940ed80f3171a03d438494af0a72165c5c58b8106ca18c405640f5971a2e1428980dd0dce3cdc5bf8465088a18ec752854d1edd03ce0768453170a295c5b4851300de037407285ff0b2e5d941b2977501df13245c040ed81d60bcc06e40eb88a62e1452b806f01ca03744918f3701ce2e3400381db02f6059428686d70be62dfc57782c681cf01bc2ff961c81cb039407380eb01ba17fc590863d171903ae5c386411641039e15f80dd000e039c26881da81cf001c06e961d16d25dc426c85590e1624e432c86f524f21aac30840e581ca2e0426480dc81cb2da479b80e514ae5ea43f682a281cb2da406e8f3701ca2e44037801b09922e145c081310dae569a072c0dd0e3613345c28b6914ae037479b84c909a22e040ed86d7000e3dbc183893881c7133406ecb8f00aa2e445b4874916a5036e15a8bea81a7035c99140c9a7ce0744a9886a4818b17e410840b98e2604c45d286d72f524f1cbe440b58ae617f40fb40af82620f22055c6fd112a226c3e1874d04aa02e473f40a7ac3a13440f040a1870a14ec2e4409d8bb623ac06b81ad0cd2142c142409b8c123f9c171408985162df2043cf2505c24452042c5590b9502068e1808526f101f65939053164901de98994030741019618386ed05521894ab082c6809f17f432e89ab11b61a9201fd127223a0ecc786401b807e17fc02a80650036013cb85803f0bf201dc04e8087014e51d405a85890ef62342032c01b009e5c2c01f85ff00ee027404380a728ea1a8482e9051016a1624106877b0141013e242801a807f006ca3a8fff00ee0274043956b2106156a00dc077010e01f401f806500ea176c2c4801b002e39bc56c96ad124a1dea00dc03f0e1e01f403b806500ea163400d8399098e17e42ed804f013a021c05780ab0102098404484cf0136600c67f40ab8e2e074a044c08700fa019403a85890ef6005a040c07d0bfe015403284c700fa17e403b808115822b4c5728adf15da18d4455408180fa01dc03285f90bb60204419889d264657d45874081810229641b78ad115862b241e588e504e9020604082e315a9020631a82e306662b0a032c4c700fa17e42ff8077010e2f6c032808116262b745678aeb15ee02241b7827510e220bc171408180fa17fc03284c700ee58f42fc8bdb010e52c404080ab1cda37ac727836f0dae220c03e85ff010e01dc62640ab975e58f4055836f171d02ae31a864f0aca342c5de8275107a02ac43a81a707f902ae1e5849b2aae09d2040c07d0bfe01dc5cf406580fa17fc5f4803f884a01f200dc07d0036027401f80650d42156a032c06500fa17e4354845b01820ae40cf406580fa006c04e869b0ab500fe03e801b00ee021c01f841307ce02ac34d91e72ca210548f6403f80fa17fc01f8077010e342c04e807d00ca1a7403b80872d464482032c01b013a156c03e85ff007e01dc043926f0d420194685919480cb021c937803f00fa17fc00d807700ca342c8f440658192019404e804f00fa1a84040808724de01dc2ff803f0bf22f6c2a380e31a1647ac132894317c2031432794528193013c03e808724de10f401f84c70bfe176c03b8f551b4a2e647138e6d1c9e0dbc1e1408181b63c1201fc07d0036027406480d301021a6c35080ab007e036e07690f8815702ac20f842723d502ae8f4842123e500fe06d807700ea034c04080e50192027400d80ab00fa163434d86a1222e00fc04380dd01c64492072c091012e5ec47e940dd82ca141406e826f232d038e04e81b7037a06ec856911120ce047cb6540dd82ca14148c5818102f2005c81490850592286a06dc09d015601d403e85f921c62344182910281a701dc04390d4819302740278f048157027403e85ff01561be418591028157006c263807d0bfe0324ae085f900ee027404384c5066a1b2c243848901021a6c9b588c901a63eec76080ab00ea189c00b82bf300253aa069ccaf03460522064c0c905760324263807d0bfe01dc04396870b1201d41608c4d1d620e8a064c07d0bfe12e42fc801b00ee0274043855b154a49bc34d80af034a3b0405580750b120ae4b4340ab97b62c4c58c808909c501f6266807c81132c4c57b83cb15b901f603e8075010e027415f81ad221501f62678077010e131c6c680551cde313403e80890156290c71a85a9015b04bc83a40ab989a02ac51d8a4106de4f82055cbaf189a384a044ca3f1c1e384c700407d9b1a2b3c57b8add2b022baa029c099136633fc4824051adaa1642027c07700fa013c02885910b2e1b34362805309aa513a028c04f0112014435584632471013e00d809d009e4eec2ad404f80fa020434d922f06c6) (ReplayFast.packedGroup 6 0x2ecc3eb818d0a7a2f5cb9e40a19fc6297a041c7131ed901deab78b28808701543738cbd2ebd002e02a80770e12245c02a86e700ee0c1c18480e9056624ac31f82c1099213340ed800b020201bc0f080a11afa3f6c02180832dca18a4a35878d04760e32041c6ab137e0114290857b1e4a1784596404380aa01dc18383091afa1b9c49582b303c23f6c050800b00de03a416084c9099a4ef4021823b272e02b2021d3bd071a076c02285f501cd002e02a8077061217fc08085971b260c1c846857d0f9a15c4373801b2a061a1c37d806b01065b94a2387df0c5219ac07b80e90a5a12bc16081db0afe010c7928ae9076a17dc9e988651df63be478292d504ce07a4005408380aa01dc1838309020217fc2cb86ab211a15f46c98043000e1a94336950320a248cc9cb80830f9a15c403586cb0dce006c0ed80e92e7a1314075854301922b1468786610ac1042636a8c5482030afc03b40e7a0ca3c0c0b38ff2814f0c7476e40a180aa35f4373835d075a12bcafc407780aa029c03b84d1262501de02a84d1014210f402a86e72c3a029c004810900ee185cacf81010f5626640738d932806498404682c7003a008406580cf039a3c5436781ff28fa0eb484984c31572158203bc2a905fe05dc03b410980aa125c2be8111003e538c0bf9260818703a402a40a780aa58742ff80a7099a132406140a7814210f402a80e712de01540048cbd096e0eb426684c909a2306c05340dd85521894ab083a08187180c02a84d102c6019407480a78f920112050c05509a2028402a961d0d3645d494081d10bfe4c2cbca84b3014e364499e8044814f015405097952c3a1a6c8ba928103a24c2c2578d6101cd028602a80e70142029c25780a581860292053c0a100aa58740738faf014e0aa4052819f018706bc4b740a780aa1b9c2968675220d028602a961d0bfe1b9c05284a505761892024c0d70df901160218a070daa01242eb80a1008a029c63b89f7009e27ec2668a0b140a1c3c3198d2b2b4e2842053c0490bae010c5038a0f00aa01ec50880d7014d011602485d70086281c5048045141e01542ef8a11014f037445740459412001c05080490bae28044f980a7142201142668a04808b010c50385e106e63ee45058e910cbe280c8ba84730a360112053c043140e17840248a0106e6175c38680dd1b4d02860218a07009602840ed89fb0c7201242eb86d50a0e0a643da40a18086281c02580490bae28042298a110e1a02761758006813717ac0034049800e012437d80551422010c50385ed2646227c3fa89fb2d5627e2024c4c9141d010e02184c71402026c4ff85150086006c0258049141e1b5c02a85071422001c04e870d2cad026e04d8049141e06b402180a108a628442eb88ae8137010c50080490142006c50786d70ada53ec50187110a1221cc452889510665324508845701350286021801b0142012a024c4cd008728140848a010262029c0038449008627fc31d836f0186212c54a40438086042402480a7140a001c38285fb0bb6280436b813101421124504868705ae28444b183d9144d01260848a010dae04c402186fb140a234c0858a110092043408d8a0b0e1e569c4fd411b8ada52bc15a8cb8821b0284053410b814e028438689f3014e042450086d7140a3da400340a78086012cbe7810b142217fc4698817014e0ec2085c04b0086042c24c85ff0b1e15bc14a8c2f015a001a085c365021615ac504856d1416012c02197cf13ee27e401289f48217010c375804b0bfe04240988a010b22042c24a8471069d042e021804b106a1fd4be789f72bc227ea084c4c90085028631e89f48087042450794c9112a1c340218a05141e1b4c03a820b041a27cc4fa88d30fee21344ff8a0b0af20282021c043026204244ff89f5141e190cbb54043941e015450894c9113a214444a882d0f3a04c45008a050da627cc4fa8a95109a53f421e8a0b0086280a084c0551421037632089f4815b076c01fc26d007d019e2cb858f0d8a0afc385404b80ce012c2648be480cf2de40848b4b00ce28340568be71dc2019c2358a0c80cf2d8c0258be50612019c0a0813b028a2eb45c680dd178e1b5c095810916960a945bc831d0e26299c289804b17ca24fc15d82c516620fe48548b9d17be042c69c829f17a2165423f822906ca080c24e822f162d019e0258be50612019c26b8bac80cf2cc40848b4b054a2de418e871314ce03745e38513171a24fc36b83f921522e745ef857902162f4403382c71a4e542c5dd83c7031e529493f903e8217299c06e8bc7171a2cc41fc8b9d0dae144c1b983952ef246bc9f0851b08e2534c5dd410980962f94264804b17ca0c1c06e8bad0212299c2688a0d03b60c62084c04b17ca1bb418382a90e1613445c68a0d021211fc2358cdb090a1f2a02dc9d100b50426a0186050c4a34246b0808512dd012e5bc81091696035c37d805517ce012c50687b31f01042637d805520422f9a05ac65d0169041e33b8282820305dc11240fd8ad60542072c51901c903d62bb89ae81e726f409e40ef8d9e051a076c16509b5030e36b80c281d73ec47dd40e58c860ffa071c63d2975037650984cd00972f9402a8be701ba012c5d640dd80aa2f9c5f280dd17ca01545f380e3013a4c8a071cb3100ea082c1068be70e1a1b4c533893f112e02a45ce8385058a)))) (q (q (ReplayFast.packedGroup 6 0x4cdc79740e38df20aa425b84ab0606037c1d680e11025015ea26805701bf0aa425b8beb0b8a5f7a02bc00b2da601dc15f842b01c603ec424800b3002323c06f807700ae0b84182944d01a60c1c1548243061a00d4681856b0b62046402286a50af61e24142897881f7037c03b800b30020b84a2682a917d60b0434b40df80ee038c02b80d301be0afc03b405780ae072424840f7861a15ac1074057a5660aa4182830701a6002c21582e101ee3184c008291006a015c0cf86a50b2e0a1407cd36d015903b6076804481ef51342e08bea81c75134154800b01c603dc0af96992fbd03de063944d0552002c07b8035063e12f4b4c82ae81ef01dc15f80f901a6037c03b40e381f2031c069944d00ee0aa411085c5061a0afc06fc2c100c101de03b80df289a0aa42e140dfa89a0aa425b91b281a703fc02440778df2002c0698049019e0eb4b4c82a929d601dc17d40d38552002c06983ad01c2037c19e891a81a7217415485bb0b7e12f48d940bdafb22f6a05dc70d118102de0058338812f002c66a40958bc22eda049d5e3164d024671d867d049a44ea047c10327ed01de25e85cc80a3014407d910a80a302340c2910a80934bc4234400d821a014444a800d01a6046a006c11b00a2225408689132646176c0068093012a246408686db1dde191402887ed26660a2434586a512e5003604980951232043436d8eef00a222543e980490c1a003405e80bb2e721d4c07b932280a3002c48987d91232024c04a94f512950126024810d035a01dc02894ac80ef024c04a800b13da24640868077002d01260868919002e01240498095001627b403bc0d3112a1f640804049821a06b40248051842a21c2024c00b021a246400b809701220254028811d0c62186c3598049112a1f0c071896c80a3043448c80170016048449b8093012a014403b808f13be034c44a87d929ea25ea047c10d002e15ac84685f9044604340d68097012a09148c08cf5203202da03bc10d002e002c03b4051821a005c005805100ef27c406988950fb2042a028c10d002e002c0908937011e024c04b8095024a157435986bd0d7e012444a87d91072049c453801b211a17e403b813100a22e4c32284f31042186431b833f12ad049e48c809513be59ac4bd41258016048449b8097012a186c30e86370c8a257403bc10d002e023c2b5908d0bf24cbc0288cc300ed048604b80950aca3e5c30d863712d9047e3189566823b043404b80951e1e034a086c919021a250c08e84cd12b1047608688e9001625b4049809529521e6c98694f5129d043647489430126024408694a9035624bc28b84d3124d04363d087f3021a2434af0811b8016252a086c9430126024404a86ed021a1a1c14580e305321f143f8834306360c1c15487c1217d04360868205128623a4049800b074204ac02597cf126207f436a864120d61334497410d8096250c04880952f9e31dcbb989370bb624c4320855f04b21612085c093012a260ca7a8990820353d44be40f7a816167476340e98df211f4a79827327e1039e0ed8d6080df0aa4037837104f50376900888f2e71030e0618a5501861d2452940c380f6190406b80c300160752064c00b1795030e06b851300162f2c5b88f8b16b502e68b49163077e3c82008c339002102060a58080815f478c8fb83bd1ec1029e5bd8a6917d236a45e440a189120ac42e6833a80ef11dc2c5877880df5a1ca7540558b1a5582021c69b085d002e229805509a2010c15f80430566015402180b901d21324384800b0dce029c03780771b26028431282db03b602b6792804480ef029c03780550dce010c05c80e918ba5cf426481310e1201dc00581db14c602b44df93bd280602342618199019605b416d8f150a5a2aec62385dc814f010c02a8709185e1b9c05c80e918ba5cf400582c10b22298c0538129159902b602180550e1202b2053c1db076a001a050c0550e121b9c0508a2917d612ac1a782b70331028602a84c90e121b9c2ea857501424dec3e780af0cae13c2050d2950fc60662021c0552c3a010c2fd806f017201dc005804b08920f1409882e701422d745b980a716890286005804b0bb602842248b572bd204da050c00b009618e402a86e70e26258a021c0a10172030c02186cd00fa076c022933d057a049c2ca407d9b264c4c2ca4043801602e406180552c3a176c03b86e70992010cb9e80c9058e500c03e40c980aa1b9c2c486d1197212a47898f0680fb04c40ed804b008a001c99e844902561544425884f105a1d34155920300f902e602a86e7060e0aa4b0e80dd017211fca7180e703b6032417f84b72d0e001c2c38d6081bb0154183961d0552002c373851d00de039c1e280dd0a82067c4b785cb1ac1039e989940329c501de03b8b70819301543738497253e128433d40b980aa0c1c23f961d05521b9c1058589092e0de2057c055060e4b6c2be867911b9028602a961d0016181203bc00b00aa012c0508bc3015e2d0c1e28131174a1b5c05c88e300ee11e4be58b5a81730f145d281310016012c5e08b5b0e260272057c0a11786002c0258055060e0aa45ad961d08fe1c4c2ed8bc1000e02bc45a81db25020c6c1a287f10e9a0a64594872b24050286005804b00aa02845a1830716b658742ed84c9165201dc31e80b914bd02865ad82c90b32015437380e90142) (q (ReplayFast.packedGroup 6 0xb84023808f010d009e6c2938d064200e444f87f500b6009c7ec8b7480b70f8c5ea8b7326662d7202bc02b006a181416d8d9300422ac4042910a807b00d401182a9007a0bdc9ba87e2807b00ac01a86051b26008c01082a9001600f41709699062e0bd4558846d098e189201ec2a905820c0201ac02b1b2600d40119773007a0b8401080570016162c2b680750296191c1908d7680af00ac01a9501007b1be41548057058e082c2c5805f0056364c01080351562008cbb9800b26ea1b440918acd007a00b463c808080af00ac14c8d93004200d455880232ee6045c566802d231e15a403a858b0df201ba01ac6090b1a161c37680a3074100ae011802b00b600d42ff805680b700ac01197731b22015e00d935c8057364c011802100565dcc02b801b03b6016c032910b1dfe0ee4881406585d2082c2c582a9217a20c4068832c80b7076c154800b058e01d417084f7076a4e5c190875114d1015e015977300460aa40058057071a136c02d968680af008c02b82e505d200ac6c997730466008416484c708fa58b427b81710966011404391271e1a44bc86c90e7216201e421192be80b741b48bd861f0a45015ea718c1d01d258c2015c02b006b181c019c4c900c900ae2ff85870036136c15495f280470aa40158033060e008c01a86070c12161c00d80b2807715dc1ac82f10c4900d601982c10dee008c01082a9001600d4b6989d52dca511c14c97df1cf617e434e845f120616cc3689375093e180c1c6823b033a10dcac24035807600d437b802300660c1c0158d930042002c02b969926da016c0228a2d0ad2117c10b806c80b7002cb4c936d30020c6c37b85db00421b4c03a80310c16117c6a4805b0e060bb444a881d16e25fc452a405ba35a18049904057807600d415486f7004600cc183802b1b265f7c48185b90b661b4402b86a900ee00c422e849f01d9015e01a82a90dee008c2d986d108e2002c23d8d491206088401d8033060e00ac6c9860b00ea01144a28e250af614a454081df18b500ee15480230016026402c80bf2d325f7c11085b30ef1008e01a8033060e00ac6c982a90016008c37b805726ea016c03497df120600ec03881e5015900ee0158d93006a015c1548033060e008c37b937500b6002c03497df120601ac01d829880e3002c0028b33163e4e34176406b8132031c06896e5130d016e02e84a50f2d015e4758023006a00cc183805700b64054142405b80ba008c01a802b0552423454c813f09460c7a02bc033060e00ac4758021004603d401a9015050a0f54035803b8076516c18881da80770aa480a86f71b26002c02b803b093e136c1c684a92359015e18196992da602fc050403baab21a9435189d5288e39ea011c033060e00ac6c98057094a008c06b823302d200b402288e703b602c401d40238056015c2528d93001601a4011805a80d35a6407c402380ae127c019979f0045016e01a80570056364c010800b00b6516c0f2865903b608f42ac8005271a011a02dc4a51b2602b202bc03500660c1c0158d930552195c26d86f9005a015c18182270582196405640578cae0c1c6c9800b05825a649b69417017e49c4050403d9eba089a01ac2bf006700ac154800b00661bdc8d982fd0442600401e9375058e017417885cf006a15ac301403d84421bdc1548071007a016c301403d8a520a4a019c2a929d600ac1548033007a181c3048d3300363c7c163403d851e0aa437682ff2d664aac00f82c7094a173a019c28f00560aa401982c70b223642019c2a925561be417f402b8df200aa017c17b0ab226ec462958a805b035c0348bda80571d0c18282a905fe0a04005980100425a6418b90192cc60cf4b7d80490396062c0a2805d0c4a04ec9ba838f01fa152401a86c10da203bcb698903017e078c01584d90f9a11b4827402b801a0c1403a80210a9605940058bdb0c12006c29f81571c763b0c04888771d7e3e441cd8fad007a043c9fe40218552002c01083530df200cc01584b7005a0c143a182ff30020a0427596f8805b12dc015802100660d4c37c82a9001600b4017805730025a64418803500b201741d0936d24e25b4c0cf80a1815a035c03bc04500db15ec599405780420d4c00582a90df200ac25b802f01be0eb2016c6f90552002c016802f81c20c5c1d589a6805b12241a980332ce21be4154800b075a3dc42e685c10ad602841818603060e5a6409f84c7282e3ed405686a5050900ae0108353003e00ac017802d0aee206c1cb83ad289a4fcc067903c80671be4154800b1b260124036969902e900b61548bea8043015c01982a9005a00841af877880af002c07180572d320122034c5e50466006c025405780ee038c17082df00ae0c1c18282a900160b2418b83ad0b3212ac25780f10b765a9c2e387cf017210b407d806921420efc774406981fe0efc03481bb015d03fe0058f5f186e3c9c14281e90d4e59a499b8ef280d301a41df80af23f2460c21387dd0f624c3c92a848d00f2055207dc00d059247847a691dd213a09bc21381bb008a01e497040f18016038c18b84af09560eb42cc807705c20b7c02b830705520b240cf8beb2a3e171c21680fb2da600343538285199a02bc8bf919322ca06ec20c81e901e2399a07dc3bd077633347918f6102fa06ec20c8f631a3e3ca43ee81e9261e59a42468ef501e2) (ReplayFast.packedGroup 6 0xa60148bb480a3132400280070052002c5df8a5d176a2dbc5d1885b168201141b9812f07e65782014c051009200140058bbf177a012c5a08b6f01261384371802923aa2edc3228bb90bf61ba40154051809200c45de4049800a002c5df8b6f20422d02023c2c900f62dcc164807b032100febc797d8807b0c8c9c3403ba33a001c2f4919b075e0ecc8cf93bb1e6100e60ed90fe802f001400b4011800a084400840338e225d6a012c0511561005600d8bdb00162fa45a68329166600545de833916ca00945f0856d043e5a7c2f1907b1f9e30f47cf401580162fa44b28bc88023002c0198b7d00660054008856d0f7a0e2c32280050016001c01c8b7480670054008856d0f7a0e2c32280050066002c0038195168e00e62f38673110d00ce002800b002a2d3c3398f3e802b00442b687bd07161914018800b002a2fa4018801b000a11bc5a68bc90652402c45f88bd0fea21448708346802b00c45bd401180360044247813100620014005801709dd004600280172fa200c400d8011175e00c4002800b002e2f6c00a801b2e0203cc14a8c4d1c2e0ce4678802d0066265c24940339d6e3aac2cf8eb48023001400581db06160042018c01b0bfe00cc0058005007200642d1843d006213244878ba516da00de0988edc80630014019801b09a200c4144851b091e04c401b8b39053a2d0a01bc01b091e04c40028039001617fc01980190a3613440188289006e582c14e8bca806f2ddc0058b75163e2df40128b50806700142688032806b002c33940338bfe019c019944700364dfc00596490bfe00e401b8e39020a1dcc91980d92e8e414401a87cd0d9613f400383610ce635dc8768613222500de01b8039a11a15ac23f80db126900de01985ff223e002cb6894af006b17fc15f961480671344018c5ff000a1aacbca800b0036585419c82bf03b6423406080070ce63c0488a83b9222100be002964c805b2c3425f402b8ad613ec2e8402383f2190c31e8e2a801b0034968402197ce022459a4005800e008c1608023057e001436286f700710016002802f0066008c183803511920184005803105a200ac2ac855300420aa401b802d00721b2c2ae84a702723ea419880eb00a633fc40d9025160a120c62986148073008c1838305006a00c4015802d008a00cc2ac802f000a002c2ca86070642021a01bc03300460c1c1828035119200c4017800500420aa401b81130d361a8422f82170c4200e436585d905ca01da01cc005005e00cc0118307006a23240308031005615642a98021055213f47d4814300a620fa01bc005005e00cc0158559004200fa01ac02b006615640178023060e0014010895b007d00ce0118307060a00bc015800500420aa4005878d0226006c30386f708be00cc2088409006a1aa4b69945b11b20c0c259855a806b16d424294f080671e342ed803114d22e7c5e98be10a320c3a017c023060e0c1400280210f560124069931324c207b4a0180cb003a3c540ce8031098629a2015c023060e0c1400284db08fa4b9a011c02b000a0084011896f274a3582015c02b000a0084011896f001635842c088c52cc60be43b3802e80570014010802312de009e2ac8d608047002c024802326260444b4c817705f1008ea7181af29c60014010896f0046009c01580e7006611743058285134900ce0158005004225bca71839d0062178c2a7402b8046001401084cd01cd009e002802112de16542b5828f0b023582011c0050042538c0bd8d60800b00140ae8022800b00140138023005615ac16e402b8ad61bdc154951f26ea048c01582c70b1a152406380d111d6075c885402b89462682002c0270dee008c01082a900160014015803329c6017408b862509461b4401b831e806700840118027000a00ac2ed86f706ca0aa400583070c1600cc365855d0ae616bc01a80d501c200ec406888109ee275484586a90a06116401c838c806b00840118027000a0c1c30582a90dee4dd401985af0ae6157436585db1b260d940058035013e2874828803b0d5213dca2d97890976146c2418a690e06225442c8583153e2ad47678b06806b009c00283070c160aa437b9375006a0e34445845d09b500d60108023004e001401580330b5e15cc2ae86cb0dee0b8417283070c16176c1b2800b006a1a8404782c109ee140c3478287007313dc6a48161098e0ddc01c8ac5128a01cc4a680c3121100e619b80310c2a13b201ac2a90042008c0138005005600cc2d785730aee157436583070c16176c1b2800b0d52057c2638d4909ee526455c96e5063e0e1c19b803109da385c30a40338552009c37b802100460b949ba8005060e182c36885d90d3600cc24f888a80670014183860b0042008c17280270dee176432e866705524dd4af883ea8057017c37b82a900aa22d497e820e800b009c37b8021055203d4002937500650016013802b0552008c1728021000a2154b7b86cb06b2174c33384f7006a1bdcb16836d06ca057c263883f19b60e1c12d8031173e2f2468582a0806b0e4c1c684db00b25a0c10d40058016009c01080230552364c07a802b050a1bdc9ba803305ca174cb7b85730d021f8c365800b053258b44838045007202fc002938c80671f8c16982c680571bdc9564027806a00cc01580350c0a0b6c6c9802306ca0084005803d00ae011402580270073))) (q (ReplayFast.packedGroup 6 0x6c006830924c2007404680cb033a033400f803928d6364c0f6808b26261eac002800b06723c5411e80010ea2386453a8a770022443a000c00f121e06d451b812f0001006e3d5800500160ce400a93132806498404681ed1b260b1c00e80cb1e2a0fec366819d00fa34fc0c9401589a2003601c800d0096009c0358075002a009436b800b00be01b4002806f003601a2012c00b0dae00943068075002a01ccbd487190fa622dc3f0800500e601bc8bb8067008200bc79d86e301b9009600580250052017c01386d7002a192403a806d2fb6015a014c06b004e009436b80290c92019a014c06700ea047c45b900b0052001402a402980ea005438787190fc2047c45b83230d5e265c39283c70d6e146cb75818d031e00a200dc6e3003601644cb401b8dc61c4c4448997261a191432497af009a0092006c00b00ce00ec02d801b0f2a00fc0198015001601cc00d800d00ea4bbc44488b7261a001403a806f008201ac017964b008d016e013800b002a1b5c03b4057800a01a201fc00b00ce1c3401386d7002a00cc01f8515007a0102023c2a501765b5c207818d0102009200ac015001a190401d4015808e001400a80250c6e00ea023c04700950056062801480a3146c28f8016808f1a1c005805b00e218f40328631004a0014023940100a208bc3a980568073002c264800500de0ce4265830b098e00e202cc64d00f1015e02c863d00ad016e030863d00b501de03b807a802b00c400a4081810200a2003c3b3000d023e1db800681130ef400340878782001a042c449000d00a6280802881030f7c014407f8a5e00a203ac07f098e01d203fc06b0a2e009a00ac015006500360068bd280a300340284015801a005203dc00d014d01e60068bda80ef00341904075801a11ba039c00d05a101c6006856880df0034678406d801a33e2035c00d14d101a60068cb280cf00345f44065801a30a2030c00d1915017e0068d9a80b700347474059801a304a02bc00d1a9501560068c9e808f00345fe4041801a2d9201fc00d173d00ee0068b32806700345bd402f801a2d32013c00d175d00960068be08047178400340178eba00a2008c36f000d00360028023008e01d4105820d002e0b5437d8007001a00442c68025018a006c65280270d3648bcba3802f0616039a017c3130b5a08f2013c20d04161e2400382c3028a500c4b74025808e008c0068011002e1bec304804b004a009c5f6800b1856122c60040278016015c37e8895112e15b4369863d16fa1c3452a821d00662dac1778028804b001c0238017004600340258075040a009405580550db61b7c2638096804b005c01180110df618240058b1b166a122c58e40118046003402380170ada0b54a198011188a0454005807505aa083410580410dfa225c10286d3009600940138b7d163e2dac38680a914a9009e02580410dfa224c3e8920d112a1f64102860d00b202ac49480dd1639009659c80ab1635008e00b8047000e176c2f78011009500360068061008e01d400b86fb004a008c30440258ada002ca82826a8047011c00b803f00c241ec011805f00ea082c10682d5000e1634012802f245e009a017c047002e0b5403a820d041600fc012858d00c241ec011805f000e25bc26793128047011c006829900c2017c03a820b041a0b5400b800b0df6001c2328671004627642c6860900061664012896f1f1e48e498992b1220600ec0528177082e0ebc8039088804b16dc52d4023800e50cc9fa8024801b018402d8017008e002c062802f113e1fd4032805b008e005c062801b00c201d4106856d05aa008c36786c90e7224041f0800d0051018602d804700ea082c106801705aa002c6ad80410dfa2254449889d105a20e4906885100d2006c033805d174a0184014851f253a250454440698016011c03a82d5002e08341058d5b00821bf444a882d00be0a64034806b06d6463a035c6fb008e005c16a8075041a356c10580f70c1101a637d801700ea08346ad806880b7011c03a82d5002e002c37d805716da1bf444a882d1072016c033820d1ab62db4034c20b001603dc2b6815b0c1207c40144067808e0b5400b8075041a356c10586fb018a006c0088d3300fe00a4829812b2a160a7c1e394a509b606340ac84892e0614aa02dc00b00ae001c0238b6d0dfa225440c80690036016c0338b6a80d3001c1bf833316d5019e99188970e1a1b4c52a80a9163d0196023801b06965dac03286432bc22c6a032d5e11679018603a833f29d1017e21d804680b3012c0558b34808303dca95400d8262001c00580470e225ab4a9586fd113e1fd444e8851112a20b403a820500ba0b8c829837506ce2cd453580c917ba251c5a7812d1e7e5b9c0208325064e10fc807800d04960a9c2b3821303dd008e023800b000e016402f80230bf2006c017889d10a22e84321967718e5017e005800700ba0ccc5d0405d80162ec202dcd6b16da30ac55e8d8706de11040724059808e01d410680170ada002ca1980112a0a513c14c80230042535436c8eaf0c8a230c672827d2abd011e03d804680af1b6c36f8cb480ab17bc31e828b0d31011e0238b44807f041c01f40538ce643fa028c6450c9a02f2024c373000d00ae2fd802a805301245de84c91746014418484c9000e002c5df870d0052216c175804b001202544148641164d) (q (ReplayFast.packedGroup 5 0x575461040198262191400f8e7516b62e9415286d7215231aa00bc0070e36191400b801919ae32b4010800f19a600e464c801f82624a1476e40198daa005c003871b0e1a2d1c0078027007204c459c8673169218cc9c3401780960a6438d8339168a026c59c867316360a2c0019190800f000c00280070c9e2d2405b86450c9e001c00f80230b320064be88016804716645a484430d45005e016871d22cd001e327864d0592001c05b804b0006003c014803916da0b245b98b77166e111c5b88023003247242f880170719001e32780070e1a00e401b80230c8200d40128b570092018c6d393e116aa04c403f8016806b008c01c8bab00920b646d34025803e191400a8329059202dc0128599006900de19482c9016e005401286450c9e007c014859916ba2f3c01acca5006a5d44001802c806b00d414480030d4900d6b0587530a3608bc76f84c4803f1934025400786520b24327864d0e1a007c01a8037190600ec003800f18dd00ee36a8c4b188e4f9453f403780060ca432782c90b32191459797d10d4a1a8c0829417088600b201acb2b003f1934014804a8007007c0014033800a02da018c003030e00be00781da800f001c5fd402b96da2cfc5ab8bc52f95003605a800c805300c40064027809e003200cc01900190096375800c804317f4006401f8e12003200ec0150089004e0068b7d001e2f2c00a801317aa00c40258b351fb21fb431e8299004229ac0ed85131d3a3672009c00f007204c436a8b7d000a2d3c59a864101062d9a004c009001e04c2004c009000a2cfa004c00900262e9c02e8b6d06520b24af0905f0fd6483480595830c8a0034375800d175600ac5d4401b810a3b72009c00d174e00c40254009801a00242668ba480130174002870d16da1b540048d2b007a324a004c57f16da19042268ab317e2001e0288898800700140068003016e00440008f310072001c8cd801d233e021c04791a1233a134425b85fb0752421c4ca82cf0089001e0068003001202dc00880011e62003c0058007011246748cf83ab1fca014a001c0b7002200047988003001e00e40988013233602245ba8edd1785004e0068011016e004c8ce800f001648c4268925b00a5004e05b801100023cc4001800f011e2dd45e18039006d000e0068011016e166400d822b0006004c8d180011e62003c268801d233e02248cd923124b643fa00ec00d016e134400593a500a5004e006801100023cc42cc800b002610e49ef86832336022400e9614802700440008f310b32002c8ce8013011e010c8cf401d8d36467a00dc00d09a2003c7cd800b067243fc008c0050069003e266800c8003) (ReplayFast.packedGroup 4 0x1000600540228019000a0044014800b14aa2dd400e80132eee1b8400395cc800b003c00f800d00321b5c00580050026006c59c40018046000c018800b000a003c010800d0ce600a400486d70016352400f8033000200140098017222a4e1c78080871dc63b74b1f86e31685008e00580050046000c0148013168e2d7c00b86e32c7d008e0058005002619cc370800720961c8200fc0390261007601c8446803300e45b640038006006200dcb1f16ee57545a84019803a006c00c8009025e295200dc00b00320024097804b003e001414c87910035007e0b2802e80370ce40da90f4801300e40044019809600e400c800b000a003c33981fd05ce3614098802b003645dc04e8b72803700e40989387163d006601c800b0096001414c80b7001e04c4009870d0ce6006400f801b1651007e1458ead22ed006601c870d02622db459c8b51163e2dc4aeb863d16ee120483a4017801e001c00b8bcd007204c436a870d16be2dd459686410079005e00b870d0c8a003c0138019003e0ca401086a3087a1a9414486d5007204c491486330c823b74636401f803e003c5b8401f8032191436a800f007204c401380210d4610f440e902e8033003c01c81310e36009c01080171932006467981091b12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39134 : (runProg 6 (evenMask 217) (s39134,get4 s39134 0) p39134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h64 h84 h90 h94 h100 h107 h108
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s39134 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7083,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R Z4758 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,(R (R (R Z5222 u86 86) u93 93) u96 96),Z1951,Z1951⟩,⟨(R Z2713 u100 100),Z5715,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R Z165 u20 20),Z3825,Z7232,(R Z165 u20 20)⟩,⟨(R u71 Z1172 71),(R (R Z4935 u78 78) u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z5304 u86 86),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2875,Z5860,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z368 71),(R Z4110 u78 78),(R (R Z7445 u16 16) u28 28),(R u71 Z368 71)⟩,⟨Z1392,(R Z5043 u78 78),Z1392,Z1392⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5525 u93 93) u100 100),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6784 u16 16),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4410 u93 93),Z7676,(R u108 Z588 108)⟩,⟨Z1744,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1744,Z1744⟩,⟨Z2576,(R Z5630 u96 96),Z2576,Z2576⟩,⟨Z3422,Z6899,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3690,Z7110,(R u65 Z23 65)⟩,⟨Z958,Z4812,Z958,Z958⟩,⟨(R u7 Z1993 7),(R (R Z5241 u86 86) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2758,Z5742,Z2758,Z2758⟩⟩,⟨⟨Z247,Z3866,Z7285,Z247⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z4974 u78 78) u93 93),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2166 108),(R Z5430 u93 93),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2923,(R (R Z6309 u16 16) u28 28),Z2923,Z2923⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4143 u20 20) u84 84) u100 100),(R Z7468 u16 16),(R u65 Z427 65)⟩,⟨Z1556,(R (R (R (R Z5061 u20 20) u84 84) u86 86) u100 100),Z1556,Z1556⟩,⟨Z2405,(R Z5548 u93 93),Z2405,Z2405⟩,⟨(R Z3233 u64 64),Z6813,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4484 u100 100),(R Z7739 u28 28),(R (R Z649 u78 78) u93 93)⟩,⟨Z1788,(R (R Z5147 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2625,(R Z5656 u100 100),Z2625,Z2625⟩,⟨Z3456,(R Z6938 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,Z7145,(R u1 Z40 1)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4866,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2041,(R Z5258 u86 86),Z2041,Z2041⟩,⟨(R u62 Z2790 62),Z5777,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z315 7),Z3895,(R Z7355 u28 28),(R u7 Z315 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z4992 u78 78) u100 100),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u107 Z2234 107),(R Z5449 u100 100),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u57 Z2947 57),Z6719,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z480 90),(R (R Z4182 u20 20) u84 84),Z7520,(R u90 Z480 90)⟩,⟨(R Z1605 u93 93),(R (R Z5094 u20 20) u84 84),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2444 107),(R Z5578 u93 93),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3322,Z6848,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z736 71),Z4548,(R Z7762 u28 28),(R u71 Z736 71)⟩,⟨Z1837,(R (R Z5172 u20 20) u84 84),Z1837,Z1837⟩,⟨Z2651,(R Z5681 u100 100),Z2651,Z2651⟩,⟨Z3525,Z6990,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z87,Z3783,(R Z7191 u16 16),Z87⟩,⟨(R u7 Z1135 7),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,(R Z5286 u86 86),Z2072,Z2072⟩,⟨Z2854,Z5825,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z332 71),Z4034,(R Z7415 u16 16),(R u71 Z332 71)⟩,⟨Z1373,(R Z5014 u78 78),Z1373,Z1373⟩,⟨Z2302,Z5503,Z2302,Z2302⟩,⟨(R u57 Z3029 57),Z6747,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4236 u86 86),Z7603,(R u107 Z538 107)⟩,⟨(R u65 Z1703 65),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),(R (R Z5597 u96 96) u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3372,Z6881,Z3372,Z3372⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4698,Z7811,(R (R Z810 u78 78) u96 96)⟩,⟨Z1914,(R (R Z5188 u20 20) u84 84),Z1914,Z1914⟩,⟨Z2669,(R Z5698 u100 100),Z2669,Z2669⟩,⟨Z3596,Z7050,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3653,Z7088,(R u1 Z9 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4763 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5227 u86 86) u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2717 u84 84) u100 100),Z5727,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3833,(R Z7249 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z1182,(R Z4956 u78 78),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5311 u86 86),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2884,Z5868,Z2884,Z2884⟩⟩,⟨⟨Z387,(R (R (R Z4124 u20 20) u84 84) u86 86),(R (R Z7450 u16 16) u28 28),Z387⟩,⟨(R u90 Z1436 90),(R Z5047 u78 78),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u62 Z2354 62),(R (R Z5529 u93 93) u100 100),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u108 Z3117 108),(R Z6788 u16 16),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4422 u96 96) u100 100),(R Z7689 u28 28),(R u108 Z592 108)⟩,⟨Z1757,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1757,Z1757⟩,⟨Z2590,(R Z5639 u96 96),Z2590,Z2590⟩,⟨Z3428,Z6905,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3706,Z7121,(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z4822 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2007 71),(R (R Z5245 u86 86) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5750,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z270,Z3875,(R Z7298 u16 16),Z270⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4978 u78 78) u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5435 u96 96),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6411 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4158 u20 20) u84 84),(R Z7474 u16 16),Z436⟩,⟨Z1560,(R (R (R Z5066 u20 20) u84 84) u86 86),Z1560,Z1560⟩,⟨Z2425,(R Z5561 u93 93),Z2425,Z2425⟩,⟨Z3255,Z6827,Z3255,Z3255⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4494 u100 100),(R Z7743 u28 28),(R (R Z675 u16 16) u30 30)⟩,⟨(R u107 Z1805 107),(R (R Z5152 u20 20) u84 84),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2633,(R Z5660 u100 100),Z2633,Z2633⟩,⟨Z3489,(R Z6943 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z7151,(R u1 Z44 1)⟩,⟨Z1079,Z4893,Z1079,Z1079⟩,⟨Z2047,(R Z5264 u86 86),Z2047,Z2047⟩,⟨Z2827,Z5781,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z319 71),Z3935,Z7375,(R u71 Z319 71)⟩,⟨Z1341,(R (R Z4997 u78 78) u100 100),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5453 u100 100),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u121 Z2957 121),Z6732,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4186 u20 20) u84 84),(R Z7568 u28 28),(R Z488 u78 78)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5098 u20 20) u84 84),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5583 u93 93),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3328,Z6855,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),Z4584,Z7774,(R u71 Z745 71)⟩,⟨Z1873,(R (R Z5176 u20 20) u84 84),Z1873,Z1873⟩,⟨Z2657,(R Z5685 u100 100),Z2657,Z2657⟩,⟨Z3545,(R Z6995 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3799,(R Z7197 u16 16),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u100 100),(R Z5291 u86 86),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2858,Z5830,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4051 u20 20) u78 78) u84 84),(R Z7423 u16 16),(R u7 Z337 7)⟩,⟨Z1377,(R Z5018 u78 78),Z1377,Z1377⟩,⟨Z2310,(R (R (R Z5509 u93 93) u96 96) u100 100),Z2310,Z2310⟩,⟨(R u121 Z3046 121),Z6759,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4244 u86 86),Z7625,(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1715,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),Z1715,Z1715⟩,⟨(R u57 Z2524 57),(R Z5605 u96 96),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3378,(R Z6886 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z823 1),Z4712,Z7820,(R u1 Z823 1)⟩,⟨Z1922,(R (R Z5192 u20 20) u84 84),Z1922,Z1922⟩,⟨Z2677,(R Z5702 u100 100),Z2677,Z2677⟩,⟨Z3613,(R Z7069 u16 16),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R Z7097 u28 28),(R u1 Z15 1)⟩,⟨Z917,(R (R Z4767 u20 20) u84 84),Z917,Z917⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5232 u86 86) u93 93),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2723,Z5731,Z2723,Z2723⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R Z7254 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u20 20),(R Z4965 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2141,(R Z5420 u93 93),Z2141,Z2141⟩,⟨Z2897,(R Z5969 u16 16),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4134 u20 20) u84 84) u93 93),(R Z7454 u16 16),(R u1 Z401 1)⟩,⟨Z1464,(R Z5051 u78 78),Z1464,Z1464⟩,⟨(R u62 Z2362 62),(R Z5535 u93 93),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6793,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z615,(R Z4459 u96 96),Z7703,Z615⟩,⟨(R Z1761 u100 100),(R (R (R Z5137 u20 20) u84 84) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5643 u96 96),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3441,(R Z6922 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R Z7130 u28 28),(R u65 Z32 65)⟩,⟨Z1032,(R Z4830 u96 96),Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R (R Z5250 u86 86) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2774 62),Z5763,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3879,(R Z7305 u16 16),(R (R Z298 u78 78) u86 86)⟩,⟨(R u121 Z1277 121),(R (R Z4983 u78 78) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5440 u96 96),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u57 Z2938 57),(R Z6541 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z455,(R (R Z4167 u20 20) u84 84),(R Z7488 u16 16),Z455⟩,⟨Z1579,(R (R (R Z5070 u20 20) u84 84) u86 86),Z1579,Z1579⟩,⟨Z2430,(R Z5565 u93 93),Z2430,Z2430⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6839 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z705,(R Z4503 u100 100),(R Z7749 u28 28),Z705⟩,⟨Z1821,(R (R Z5156 u20 20) u84 84),Z1821,Z1821⟩,⟨Z2642,(R Z5665 u100 100),Z2642,Z2642⟩,⟨Z3503,Z6957,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,Z7158,(R u65 Z64 65)⟩,⟨Z1088,(R (R (R Z4906 u20 20) u78 78) u84 84),Z1088,Z1088⟩,⟨Z2053,(R Z5269 u86 86),Z2053,Z2053⟩,⟨Z2838,Z5785,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3978 u20 20) u84 84),(R Z7400 u16 16),(R u71 Z324 71)⟩,⟨Z1359,(R (R Z5001 u78 78) u100 100),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5487,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6737,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4204 u86 86) u96 96),(R Z7589 u28 28),(R Z515 u43 43)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R Z5587 u96 96) u100 100),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3339,Z6861,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z751 71),Z4654,Z7789,(R u71 Z751 71)⟩,⟨Z1894,(R (R Z5180 u20 20) u84 84),Z1894,Z1894⟩,⟨Z2661,(R Z5689 u100 100),Z2661,Z2661⟩,⟨Z3572,Z7010,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,(R Z7205 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4924 u78 78) u86 86) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5296 u86 86),Z2083,Z2083⟩,⟨Z2864,Z5835,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4069 u78 78) u96 96),(R Z7432 u16 16),(R u7 Z344 7)⟩,⟨Z1384,(R Z5031 u78 78),Z1384,Z1384⟩,⟨Z2319,(R (R Z5514 u93 93) u96 96),Z2319,Z2319⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6771,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z578,Z4342,Z7634,Z578⟩,⟨Z1724,(R (R (R Z5120 u20 20) u84 84) u96 96),Z1724,Z1724⟩,⟨(R u121 Z2542 121),(R Z5611 u96 96),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3385,Z6890,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z840 65),Z4727,Z7830,(R u65 Z840 65)⟩,⟨Z1928,(R Z5212 u86 86),Z1928,Z1928⟩,⟨Z2687,(R Z5706 u100 100),Z2687,Z2687⟩,⟨Z3617,(R Z7073 u16 16),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,Z7102,(R u65 Z19 65)⟩,⟨(R Z941 u20 20),(R Z4782 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1986 7),(R (R Z5236 u86 86) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2743,Z5737,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,Z7258,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z4969 u78 78) u93 93),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R Z2160 u44 44),(R Z5425 u93 93),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2904 u64 64),Z6149,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4139 u20 20) u84 84) u96 96),(R Z7463 u16 16),(R u65 Z418 65)⟩,⟨(R Z1472 u30 30),(R Z5056 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2368 62),(R Z5543 u93 93),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6804,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z625,(R Z4474 u100 100),Z7732,Z625⟩,⟨Z1765,(R (R Z5143 u20 20) u84 84),Z1765,Z1765⟩,⟨Z2613,(R Z5650 u96 96),Z2613,Z2613⟩,⟨Z3447,(R Z6934 u16 16),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7136 u28 28),(R u1 Z36 1)⟩,⟨Z1046,(R Z4842 u100 100),Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R (R Z5254 u86 86) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2783 62),Z5772,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z308 7),Z3883,Z7334,(R u7 Z308 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z4988 u78 78) u96 96),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5444 u100 100),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u57 Z2942 57),Z6623,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4172 u20 20) u84 84),Z7510,(R Z465 u26 26)⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R (R Z5089 u20 20) u84 84) u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2437,(R Z5573 u93 93),Z2437,Z2437⟩,⟨Z3317,(R Z6843 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),Z4516,(R Z7754 u28 28),(R u7 Z722 7)⟩,⟨Z1828,(R (R Z5168 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2646,(R Z5669 u100 100),Z2646,Z2646⟩,⟨Z3519,Z6976,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R Z7178 u28 28),(R u65 Z68 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z4910 u20 20) u78 78) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2059,(R Z5274 u86 86),Z2059,Z2059⟩,⟨Z2850,Z5819,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z328 71),Z4018,(R Z7409 u16 16),(R u71 Z328 71)⟩,⟨(R Z1365 u28 28),(R Z5008 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2287 108),Z5497,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3018,Z6742,Z3018,Z3018⟩⟩,⟨⟨(R u107 Z523 107),(R Z4227 u86 86),(R Z7594 u28 28),(R u107 Z523 107)⟩,⟨(R u65 Z1695 65),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2498 108),(R (R Z5592 u96 96) u100 100),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3353,Z6867,Z3353,Z3353⟩⟩,⟨⟨(R Z806 u78 78),Z4670,Z7801,(R Z806 u78 78)⟩,⟨Z1899,(R (R Z5184 u20 20) u84 84),Z1899,Z1899⟩,⟨Z2665,(R Z5693 u100 100),Z2665,Z2665⟩,⟨Z3591,(R Z7043 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z159,Z3821,Z7218,Z159⟩,⟨(R u71 Z1165 71),(R (R Z4929 u78 78) u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2100 57),(R Z5300 u86 86),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2869,Z5850,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z364 71),(R Z4084 u78 78),(R Z7437 u16 16),(R u71 Z364 71)⟩,⟨Z1388,(R Z5035 u78 78),Z1388,Z1388⟩,⟨Z2336,(R (R Z5519 u93 93) u96 96),Z2336,Z2336⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6780 u16 16),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4376 u93 93) u100 100),(R Z7647 u28 28),(R u108 Z582 108)⟩,⟨Z1731,(R (R (R Z5124 u20 20) u84 84) u96 96),Z1731,Z1731⟩,⟨(R u121 Z2550 121),(R Z5625 u96 96),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3412,Z6894,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4754 u20 20) u84 84) u93 93),Z7848,(R u65 Z849 65)⟩,⟨Z1945,(R Z5217 u86 86),Z1945,Z1945⟩,⟨Z2693,Z5711,Z2693,Z2693⟩,⟨Z3633,(R Z7077 u16 16),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7084,(R u1 Z5 1)⟩,⟨Z859,(R (R Z4760 u20 20) u84 84),Z859,Z859⟩,⟨Z1954,(R (R (R Z5223 u86 86) u93 93) u100 100),Z1954,Z1954⟩,⟨(R Z2714 u84 84),Z5716,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R Z166 u20 20),Z3827,(R Z7238 u28 28),(R Z166 u20 20)⟩,⟨(R u71 Z1174 71),(R (R Z4952 u78 78) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R Z5307 u86 86),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2876,Z5863,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z369 71),(R Z4114 u78 78),(R (R Z7446 u16 16) u28 28),(R u71 Z369 71)⟩,⟨Z1393,(R Z5044 u78 78),Z1393,Z1393⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5526 u93 93) u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6785 u16 16),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z589,(R Z4411 u93 93),Z7680,Z589⟩,⟨Z1746,(R (R (R Z5130 u20 20) u84 84) u100 100),Z1746,Z1746⟩,⟨Z2581,(R Z5631 u96 96),Z2581,Z2581⟩,⟨Z3424,Z6900,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,Z7111,(R u65 Z25 65)⟩,⟨Z961,(R (R Z4813 u93 93) u96 96),Z961,Z961⟩,⟨(R u7 Z1995 7),(R (R Z5242 u86 86) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2761,Z5744,Z2761,Z2761⟩⟩,⟨⟨Z267,Z3868,(R Z7293 u16 16),Z267⟩,⟨Z1235,(R (R Z4975 u78 78) u93 93),Z1235,Z1235⟩,⟨Z2171,(R (R Z5431 u96 96) u100 100),Z2171,Z2171⟩,⟨(R (R Z2925 u118 118) u128 128),(R (R Z6311 u16 16) u28 28),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7469 u16 16),(R u65 Z428 65)⟩,⟨Z1557,(R (R (R Z5062 u20 20) u84 84) u86 86),Z1557,Z1557⟩,⟨Z2409,(R Z5550 u93 93),Z2409,Z2409⟩,⟨(R Z3234 u64 64),Z6816,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4486 u100 100),(R Z7740 u28 28),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1789 u43 43),(R (R Z5149 u20 20) u84 84),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2629,(R Z5657 u100 100),Z2629,Z2629⟩,⟨Z3458,(R Z6939 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,Z7146,(R u1 Z41 1)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4881,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2042,(R Z5260 u86 86),Z2042,Z2042⟩,⟨(R u62 Z2792 62),Z5778,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3903 u20 20) u84 84),(R Z7356 u28 28),(R u7 Z316 7)⟩,⟨(R u90 Z1328 90),(R (R Z4994 u78 78) u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u107 Z2235 107),(R Z5450 u100 100),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u57 Z2948 57),Z6720,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z481,(R (R Z4183 u20 20) u84 84),(R Z7524 u28 28),Z481⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5095 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2446 107),(R Z5580 u93 93),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3323,Z6849,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z739 71),Z4564,(R Z7768 u28 28),(R u71 Z739 71)⟩,⟨(R Z1839 u44 44),(R (R Z5173 u20 20) u84 84),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2652,(R Z5682 u100 100),Z2652,Z2652⟩,⟨Z3528,(R Z6992 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3789,(R (R Z7192 u16 16) u28 28),Z88⟩,⟨(R u7 Z1137 7),(R (R (R Z4916 u20 20) u78 78) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,(R Z5287 u86 86),Z2076,Z2076⟩,⟨Z2855,Z5826,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z333 71),Z4042,(R Z7416 u16 16),(R u71 Z333 71)⟩,⟨Z1374,(R Z5015 u78 78),Z1374,Z1374⟩,⟨Z2304,Z5506,Z2304,Z2304⟩,⟨(R u57 Z3031 57),(R Z6749 u16 16),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z540,(R Z4238 u86 86),Z7607,Z540⟩,⟨(R u65 Z1704 65),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2515 57),(R Z5598 u96 96),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3373,Z6883,Z3373,Z3373⟩⟩,⟨⟨Z811,Z4700,Z7815,Z811⟩,⟨Z1919,(R (R Z5189 u20 20) u84 84),Z1919,Z1919⟩,⟨Z2671,(R Z5699 u100 100),Z2671,Z2671⟩,⟨Z3609,(R Z7053 u16 16),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,Z7090,(R u1 Z12 1)⟩,⟨(R u90 Z899 90),(R (R Z4764 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1973 u118 118),(R (R Z5229 u86 86) u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2718 u84 84) u100 100),Z5728,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3835,(R Z7250 u28 28),(R (R Z191 u84 84) u100 100)⟩,⟨Z1197,(R Z4958 u78 78),Z1197,Z1197⟩,⟨(R u121 Z2126 121),(R Z5312 u86 86),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2885,Z5869,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4130 u20 20) u84 84),(R (R Z7451 u16 16) u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5048 u78 78),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u62 Z2356 62),(R (R Z5530 u93 93) u100 100),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z6790 u16 16),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z593,(R Z4428 u96 96),(R Z7690 u28 28),Z593⟩,⟨Z1758,(R (R (R Z5134 u20 20) u84 84) u100 100),Z1758,Z1758⟩,⟨Z2596,(R Z5640 u96 96),Z2596,Z2596⟩,⟨Z3430,Z6906,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,Z7123,(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z4823 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2010 71),(R (R Z5246 u86 86) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5751,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3876,(R Z7299 u16 16),(R (R Z294 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z4979 u78 78) u96 96) u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5436 u96 96),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6413,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4160 u20 20) u84 84),(R Z7477 u16 16),Z440⟩,⟨Z1562,(R (R (R Z5067 u20 20) u84 84) u86 86),Z1562,Z1562⟩,⟨(R Z2426 u43 43),(R Z5562 u93 93),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3256,Z6828,Z3256,Z3256⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4496 u100 100),(R Z7746 u28 28),(R (R Z676 u16 16) u30 30)⟩,⟨(R u107 Z1808 107),(R (R Z5153 u20 20) u84 84),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2634,(R Z5661 u100 100),Z2634,Z2634⟩,⟨Z3498,(R Z6944 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7153,(R u1 Z45 1)⟩,⟨Z1080,Z4896,Z1080,Z1080⟩,⟨Z2048,(R Z5265 u86 86),Z2048,Z2048⟩,⟨Z2828,Z5782,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z320 71),Z3943,Z7386,(R u71 Z320 71)⟩,⟨Z1352,(R (R Z4998 u78 78) u100 100),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5472,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u121 Z2961 121),(R Z6733 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z496,(R (R Z4187 u20 20) u84 84),Z7572,Z496⟩,⟨Z1659,(R (R Z5099 u20 20) u84 84),Z1659,Z1659⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z5584 u93 93),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3333,Z6856,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z746 71),Z4624,Z7777,(R u71 Z746 71)⟩,⟨Z1879,(R (R Z5177 u20 20) u84 84),Z1879,Z1879⟩,⟨Z2658,(R Z5686 u100 100),Z2658,Z2658⟩,⟨Z3546,(R Z6996 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3800,(R Z7200 u16 16),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z4920 u20 20) u78 78) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2080,(R Z5292 u86 86),Z2080,Z2080⟩,⟨Z2859,Z5832,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4052 u20 20) u78 78) u84 84),(R (R Z7424 u16 16) u28 28),(R u7 Z338 7)⟩,⟨Z1378,(R Z5019 u78 78),Z1378,Z1378⟩,⟨Z2313,(R (R Z5510 u93 93) u96 96),Z2313,Z2313⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6762,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4248 u86 86),Z7630,(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1717,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1717,Z1717⟩,⟨(R u121 Z2535 121),(R Z5607 u96 96),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3380,Z6887,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z825 1),Z4716,Z7822,(R u1 Z825 1)⟩,⟨Z1923,(R (R Z5208 u86 86) u93 93),Z1923,Z1923⟩,⟨Z2678,(R Z5703 u100 100),Z2678,Z2678⟩,⟨Z3614,(R Z7070 u16 16),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3666,Z7098,(R u1 Z16 1)⟩,⟨Z932,(R (R Z4770 u86 86) u93 93),Z932,Z932⟩,⟨Z1977,(R (R Z5233 u86 86) u93 93),Z1977,Z1977⟩,⟨Z2735,Z5732,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R Z7255 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1206,(R (R (R Z4966 u78 78) u93 93) u96 96),Z1206,Z1206⟩,⟨Z2145,(R Z5421 u93 93),Z2145,Z2145⟩,⟨(R Z2899 u64 64),(R Z5971 u16 16),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z7455 u16 16),(R u1 Z402 1)⟩,⟨(R Z1469 u30 30),(R Z5052 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2364 62),(R Z5536 u93 93),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6794,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z618,(R Z4464 u96 96),Z7710,Z618⟩,⟨(R Z1762 u100 100),(R (R Z5138 u20 20) u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2610 u122 122),(R Z5644 u96 96),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3443,Z6930,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R Z7131 u28 28),(R u65 Z33 65)⟩,⟨Z1038,(R Z4832 u96 96),Z1038,Z1038⟩,⟨(R u71 Z2018 71),(R (R Z5251 u86 86) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2777 62),Z5765,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z302 7),Z3880,(R Z7310 u28 28),(R u7 Z302 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z4984 u78 78) u96 96),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5441 u96 96),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u57 Z2939 57),(R Z6551 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4168 u20 20) u84 84),(R Z7491 u28 28),(R Z461 u26 26)⟩,⟨Z1597,(R (R (R Z5071 u20 20) u84 84) u86 86),Z1597,Z1597⟩,⟨(R u107 Z2432 107),(R Z5567 u93 93),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6840 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4508 u100 100),(R Z7751 u28 28),(R u7 Z716 7)⟩,⟨Z1822,(R (R Z5165 u20 20) u84 84),Z1822,Z1822⟩,⟨Z2643,(R Z5666 u100 100),Z2643,Z2643⟩,⟨Z3505,(R Z6961 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7164,(R u65 Z65 65)⟩,⟨Z1092,(R (R (R (R Z4907 u20 20) u78 78) u84 84) u93 93),Z1092,Z1092⟩,⟨Z2054,(R Z5271 u86 86),Z2054,Z2054⟩,⟨Z2839,Z5786,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3980 u20 20) u84 84),(R Z7402 u16 16),(R u71 Z325 71)⟩,⟨Z1361,(R Z5002 u78 78),Z1361,Z1361⟩,⟨(R u108 Z2280 108),Z5488,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4208 u86 86) u100 100),(R Z7590 u28 28),(R Z517 u43 43)⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2485 108),(R (R Z5588 u96 96) u100 100),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3341,Z6862,Z3341,Z3341⟩⟩,⟨⟨Z791,Z4658,Z7796,Z791⟩,⟨Z1895,(R (R Z5181 u20 20) u84 84),Z1895,Z1895⟩,⟨Z2662,(R Z5690 u100 100),Z2662,Z2662⟩,⟨Z3574,Z7016,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,Z7206,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4925 u78 78) u86 86) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z5297 u86 86),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2865,Z5836,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4072 u78 78) u96 96),(R (R Z7434 u16 16) u28 28),(R u71 Z361 71)⟩,⟨Z1385,(R Z5032 u78 78),Z1385,Z1385⟩,⟨Z2320,(R (R Z5515 u93 93) u96 96),Z2320,Z2320⟩,⟨(R u121 Z3057 121),Z6774,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u108 Z579 108),Z4359,Z7641,(R u108 Z579 108)⟩,⟨Z1726,(R (R (R Z5121 u20 20) u84 84) u96 96),Z1726,Z1726⟩,⟨(R u121 Z2544 121),(R Z5613 u96 96),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3386,(R Z6891 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4733 u20 20) u78 78) u84 84),Z7831,(R u65 Z843 65)⟩,⟨Z1930,(R Z5214 u86 86),Z1930,Z1930⟩,⟨(R Z2689 u20 20),(R Z5707 u100 100),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3618,(R Z7074 u16 16),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,Z7106,(R u65 Z20 65)⟩,⟨(R Z942 u20 20),(R Z4799 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1987 7),(R (R Z5237 u86 86) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2744,Z5739,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,Z7263,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z4971 u78 78) u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2161,(R Z5426 u93 93),Z2161,Z2161⟩,⟨Z2910,Z6151,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4140 u20 20) u84 84) u96 96),(R Z7465 u16 16),(R u65 Z421 65)⟩,⟨Z1553,(R (R (R Z5058 u20 20) u84 84) u86 86),Z1553,Z1553⟩,⟨Z2401,(R Z5544 u93 93),Z2401,Z2401⟩,⟨Z3211,Z6806,Z3211,Z3211⟩⟩,⟨⟨Z638,(R Z4475 u100 100),(R Z7733 u28 28),Z638⟩,⟨Z1768,(R (R Z5144 u20 20) u84 84),Z1768,Z1768⟩,⟨Z2619,(R Z5652 u96 96),Z2619,Z2619⟩,⟨Z3451,(R Z6935 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,Z7137,(R u1 Z37 1)⟩,⟨Z1049,(R Z4847 u100 100),Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R (R Z5255 u86 86) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2786 62),Z5773,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z309 7),Z3884,Z7337,(R u7 Z309 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z4989 u78 78) u96 96),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u107 Z2226 107),(R Z5446 u100 100),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z2943 57),Z6713,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4176 u20 20) u84 84),(R Z7512 u28 28),(R u90 Z469 90)⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R (R Z5090 u20 20) u84 84) u100 100),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u107 Z2438 107),(R Z5574 u93 93),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3318,(R Z6845 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4524,(R Z7757 u28 28),(R u7 Z723 7)⟩,⟨Z1830,(R (R Z5169 u20 20) u84 84),Z1830,Z1830⟩,⟨Z2647,(R Z5670 u100 100),Z2647,Z2647⟩,⟨Z3521,Z6980,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R Z7188 u16 16),(R u65 Z69 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z4911 u20 20) u78 78) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2064,(R Z5275 u86 86),Z2064,Z2064⟩,⟨Z2851,Z5820,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z329 71),Z4022,(R Z7411 u16 16),(R u71 Z329 71)⟩,⟨Z1369,(R Z5009 u78 78),Z1369,Z1369⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5498,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u57 Z3019 57),Z6743,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z525,(R Z4230 u86 86),(R Z7595 u28 28),Z525⟩,⟨(R u65 Z1698 65),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z5593 u96 96) u100 100),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3355,Z6869,Z3355,Z3355⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4674,Z7806,(R (R Z807 u78 78) u96 96)⟩,⟨Z1902,(R (R Z5185 u20 20) u84 84),Z1902,Z1902⟩,⟨Z2666,(R Z5694 u100 100),Z2666,Z2666⟩,⟨Z3593,Z7045,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3822,Z7225,(R Z162 u20 20)⟩,⟨(R u71 Z1167 71),(R (R Z4931 u78 78) u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2105 u43 43),(R Z5301 u86 86),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z2872,Z5857,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z365 71),(R Z4092 u78 78),(R Z7439 u16 16),(R u71 Z365 71)⟩,⟨Z1389,(R Z5036 u78 78),Z1389,Z1389⟩,⟨Z2339,(R (R Z5521 u93 93) u100 100),Z2339,Z2339⟩,⟨Z3071,(R Z6781 u16 16),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z585 108),(R Z4399 u93 93),(R Z7650 u28 28),(R u108 Z585 108)⟩,⟨Z1732,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1732,Z1732⟩,⟨(R u121 Z2551 121),(R Z5626 u96 96),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3413,Z6895,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4755 u20 20) u84 84) u96 96),Z7852,(R u65 Z851 65)⟩,⟨Z1948,(R Z5219 u86 86),Z1948,Z1948⟩,⟨Z2694,Z5712,Z2694,Z2694⟩,⟨Z3635,(R Z7079 u16 16),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R Z7085 u28 28),(R u1 Z6 1)⟩,⟨Z864,(R (R Z4761 u20 20) u84 84),Z864,Z864⟩,⟨Z1957,(R (R Z5224 u86 86) u93 93),Z1957,Z1957⟩,⟨(R (R Z2715 u84 84) u100 100),Z5725,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R Z188 u84 84),Z3829,Z7241,(R Z188 u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z4953 u78 78) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5308 u86 86),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2877,Z5864,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z370 71),(R Z4116 u78 78),(R (R Z7447 u16 16) u28 28),(R u71 Z370 71)⟩,⟨(R u90 Z1423 90),(R Z5045 u78 78),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2347 u125 125),(R (R Z5527 u93 93) u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u108 Z3105 108),(R Z6786 u16 16),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4412 u93 93),Z7687,(R u108 Z590 108)⟩,⟨Z1755,(R (R (R Z5131 u20 20) u84 84) u100 100),Z1755,Z1755⟩,⟨Z2582,(R Z5632 u96 96),Z2582,Z2582⟩,⟨Z3425,(R Z6902 u16 16),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3694,(R Z7118 u28 28),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R Z4814 u93 93) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),(R (R Z5243 u86 86) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2764,Z5747,Z2764,Z2764⟩⟩,⟨⟨Z268,Z3873,(R Z7295 u16 16),Z268⟩,⟨(R u57 Z1248 57),(R (R Z4976 u78 78) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2177 108),(R Z5432 u96 96),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z6329 u16 16),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4150 u20 20) u84 84),(R Z7471 u16 16),(R u65 Z430 65)⟩,⟨Z1558,(R (R (R Z5063 u20 20) u84 84) u86 86),Z1558,Z1558⟩,⟨Z2411,(R Z5559 u93 93),Z2411,Z2411⟩,⟨(R Z3235 u64 64),Z6818,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4488 u100 100),(R Z7741 u28 28),(R Z651 u93 93)⟩,⟨(R Z1790 u43 43),(R (R Z5150 u20 20) u84 84),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2630,(R Z5658 u100 100),Z2630,Z2630⟩,⟨Z3479,(R Z6940 u16 16),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7147,(R u1 Z42 1)⟩,⟨(R Z1075 u93 93),Z4891,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2044,(R Z5261 u86 86),Z2044,Z2044⟩,⟨Z2825,Z5779,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z3915,(R Z7357 u28 28),(R u7 Z317 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z4995 u78 78) u100 100),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u107 Z2241 107),(R Z5451 u100 100),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 Z2955 121),(R Z6721 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4184 u20 20) u84 84),(R Z7526 u28 28),(R u90 Z482 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5096 u20 20) u84 84),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2451,(R Z5581 u93 93),Z2451,Z2451⟩,⟨Z3326,Z6851,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z740 71),Z4570,Z7769,(R u71 Z740 71)⟩,⟨(R Z1844 u44 44),(R (R Z5174 u20 20) u84 84),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2655,(R Z5683 u100 100),Z2655,Z2655⟩,⟨Z3531,(R Z6993 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3793,(R Z7194 u16 16),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z4917 u20 20) u78 78) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u100 100),(R Z5289 u86 86),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2856,Z5828,Z2856,Z2856⟩⟩,⟨⟨Z334,Z4046,(R Z7418 u16 16),Z334⟩,⟨Z1375,(R Z5016 u78 78),Z1375,Z1375⟩,⟨Z2306,Z5507,Z2306,Z2306⟩,⟨(R u57 Z3033 57),(R Z6754 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z546,(R Z4240 u86 86),Z7610,Z546⟩,⟨Z1712,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1712,Z1712⟩,⟨(R u57 Z2518 57),(R Z5600 u96 96),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3375,Z6884,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),Z4702,Z7817,(R u1 Z814 1)⟩,⟨Z1920,(R (R Z5190 u20 20) u84 84),Z1920,Z1920⟩,⟨Z2672,(R Z5700 u100 100),Z2672,Z2672⟩,⟨Z3610,(R Z7058 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,Z7095,(R u1 Z13 1)⟩,⟨(R u90 Z910 90),(R (R Z4765 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5230 u86 86) u93 93),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2719,Z5729,Z2719,Z2719⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3837,(R Z7251 u28 28),(R (R Z192 u84 84) u100 100)⟩,⟨Z1202,(R Z4959 u78 78),Z1202,Z1202⟩,⟨(R u121 Z2128 121),(R (R Z5418 u93 93) u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2888,Z5871,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4131 u20 20) u84 84),(R (R Z7452 u16 16) u28 28),(R u1 Z392 1)⟩,⟨Z1459,(R Z5049 u78 78),Z1459,Z1459⟩,⟨(R u62 Z2358 62),(R (R Z5531 u93 93) u100 100),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6791 u16 16),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z599,(R Z4440 u96 96),(R Z7692 u28 28),Z599⟩,⟨(R Z1759 u100 100),(R (R (R Z5135 u20 20) u84 84) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2602,(R Z5641 u96 96),Z2602,Z2602⟩,⟨Z3434,(R Z6907 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R Z7128 u28 28),(R u65 Z30 65)⟩,⟨Z969,(R Z4825 u93 93),Z969,Z969⟩,⟨(R u71 Z2012 71),(R (R Z5247 u86 86) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5761,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z295 u78 78),Z3877,(R Z7300 u16 16),(R Z295 u78 78)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4980 u78 78) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5437 u96 96),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u57 Z2933 57),Z6497,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z447,(R (R Z4162 u20 20) u84 84),(R Z7481 u16 16),Z447⟩,⟨Z1563,(R (R (R Z5068 u20 20) u84 84) u86 86),Z1563,Z1563⟩,⟨(R Z2427 u43 43),(R Z5563 u93 93),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3257,(R Z6829 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R Z677 u30 30),(R Z4500 u100 100),(R Z7747 u28 28),(R Z677 u30 30)⟩,⟨(R Z1814 u100 100),(R (R Z5154 u20 20) u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2635,(R Z5662 u100 100),Z2635,Z2635⟩,⟨Z3500,(R Z6949 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,Z7155,(R u65 Z62 65)⟩,⟨Z1082,Z4901,Z1082,Z1082⟩,⟨Z2049,(R Z5266 u86 86),Z2049,Z2049⟩,⟨Z2830,Z5783,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z321 71),Z3955,Z7390,(R u71 Z321 71)⟩,⟨Z1353,(R (R Z4999 u78 78) u100 100),Z1353,Z1353⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5481,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u121 Z2962 121),Z6734,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z499,(R (R Z4188 u20 20) u84 84),(R Z7578 u28 28),Z499⟩,⟨(R u1 Z1663 1),(R (R Z5100 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5585 u93 93),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3335,Z6858,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z748 71),Z4644,Z7780,(R u71 Z748 71)⟩,⟨Z1885,(R (R Z5178 u20 20) u84 84),Z1885,Z1885⟩,⟨Z2659,(R Z5687 u100 100),Z2659,Z2659⟩,⟨Z3547,(R Z6999 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,Z7203,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z4922 u78 78) u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u100 100),(R Z5294 u86 86),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2860,Z5833,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z340 7),(R Z4061 u78 78),(R Z7425 u16 16),(R u7 Z340 7)⟩,⟨Z1379,(R Z5020 u78 78),Z1379,Z1379⟩,⟨Z2316,(R (R Z5511 u93 93) u96 96),Z2316,Z2316⟩,⟨(R u121 Z3048 121),(R Z6764 u16 16),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4251 u86 86),Z7631,(R u108 Z576 108)⟩,⟨Z1718,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1718,Z1718⟩,⟨(R u121 Z2538 121),(R Z5609 u96 96),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3382,Z6888,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z827 1),Z4719,Z7824,(R u1 Z827 1)⟩,⟨Z1924,(R (R Z5209 u86 86) u96 96),Z1924,Z1924⟩,⟨Z2680,(R Z5704 u100 100),Z2680,Z2680⟩,⟨Z3615,(R Z7071 u16 16),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3668,Z7099,(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R Z4778 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1981 7),(R (R Z5234 u86 86) u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2740,Z5734,Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R Z7256 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z4967 u78 78) u93 93) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2157 u44 44),(R Z5423 u93 93),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2900 u64 64),Z6029,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7459 u16 16),(R u1 Z405 1)⟩,⟨(R Z1470 u30 30),(R Z5054 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2365 62),(R Z5538 u93 93),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 Z3181 62),Z6795,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z620,(R Z4472 u100 100),Z7712,Z620⟩,⟨Z1763,(R (R Z5141 u20 20) u84 84),Z1763,Z1763⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5646 u96 96),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3445,(R Z6932 u16 16),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R Z7132 u28 28),(R u65 Z34 65)⟩,⟨Z1041,(R Z4836 u96 96),Z1041,Z1041⟩,⟨(R u71 Z2019 71),(R (R Z5252 u86 86) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2780 62),Z5766,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,(R Z7322 u28 28),(R u7 Z304 7)⟩,⟨(R u90 Z1316 90),(R (R Z4985 u78 78) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5442 u96 96),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u57 Z2940 57),Z6573,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z462,(R (R Z4170 u20 20) u84 84),(R Z7502 u28 28),Z462⟩,⟨Z1598,(R (R (R Z5072 u20 20) u84 84) u86 86),Z1598,Z1598⟩,⟨(R u107 Z2433 107),(R Z5570 u93 93),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6841 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4510 u100 100),(R Z7752 u28 28),(R u7 Z719 7)⟩,⟨Z1824,(R (R Z5166 u20 20) u84 84),Z1824,Z1824⟩,⟨Z2644,(R Z5667 u100 100),Z2644,Z2644⟩,⟨Z3506,(R Z6972 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,Z7165,(R u65 Z66 65)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z4908 u20 20) u78 78) u84 84) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2055,(R Z5272 u86 86),Z2055,Z2055⟩,⟨Z2848,Z5787,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),(R Z3984 u86 86),(R Z7404 u16 16),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R Z5004 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2281 108),Z5493,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6740,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4214 u86 86),(R Z7591 u28 28),(R Z518 u43 43)⟩,⟨(R u65 Z1692 65),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2487 108),(R (R Z5590 u96 96) u100 100),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3351,Z6863,Z3351,Z3351⟩⟩,⟨⟨Z802,Z4666,Z7798,Z802⟩,⟨Z1897,(R (R Z5182 u20 20) u84 84),Z1897,Z1897⟩,⟨Z2663,(R Z5691 u100 100),Z2663,Z2663⟩,⟨Z3579,Z7025,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3808,Z7208,Z141⟩,⟨(R u71 Z1161 71),(R (R Z4926 u78 78) u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),(R Z5298 u86 86),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2866,Z5839,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4076 u78 78) u100 100),(R Z7435 u16 16),(R u71 Z362 71)⟩,⟨Z1386,(R Z5033 u78 78),Z1386,Z1386⟩,⟨Z2332,(R (R Z5516 u93 93) u96 96),Z2332,Z2332⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6777,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z580,Z4364,(R Z7644 u28 28),Z580⟩,⟨Z1727,(R (R (R Z5122 u20 20) u84 84) u96 96),Z1727,Z1727⟩,⟨(R u121 Z2547 121),(R Z5615 u96 96),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3388,Z6892,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4751 u20 20) u84 84) u86 86),Z7834,(R u65 Z845 65)⟩,⟨Z1931,(R Z5215 u86 86),Z1931,Z1931⟩,⟨(R Z2691 u20 20),Z5709,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3619,(R Z7075 u16 16),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,Z7107,(R u65 Z21 65)⟩,⟨Z943,(R Z4800 u96 96),Z943,Z943⟩,⟨(R u7 Z1990 7),(R (R Z5239 u86 86) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2745,Z5740,Z2745,Z2745⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,Z7267,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z4972 u78 78) u93 93),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R Z2162 u44 44),(R Z5428 u93 93),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2911,(R Z6305 u16 16),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4141 u20 20) u84 84) u100 100),(R Z7466 u16 16),(R u65 Z422 65)⟩,⟨Z1554,(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),Z1554,Z1554⟩,⟨Z2403,(R Z5546 u93 93),Z2403,Z2403⟩,⟨Z3231,(R Z6808 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4476 u100 100),(R Z7734 u28 28),(R (R Z646 u78 78) u93 93)⟩,⟨Z1771,(R (R Z5145 u20 20) u84 84),Z1771,Z1771⟩,⟨Z2620,(R Z5653 u100 100),Z2620,Z2620⟩,⟨Z3452,(R (R Z6936 u16 16) u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,Z7138,(R u1 Z38 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4848 u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2030,(R (R Z5256 u86 86) u100 100),Z2030,Z2030⟩,⟨(R u62 Z2787 62),Z5775,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z310 7),Z3885,Z7341,(R u7 Z310 7)⟩,⟨(R u90 Z1322 90),(R (R Z4990 u78 78) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u107 Z2230 107),(R Z5447 u100 100),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u57 Z2945 57),(R Z6716 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z470,(R (R Z4178 u20 20) u84 84),Z7513,Z470⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5091 u20 20) u84 84),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u107 Z2439 107),(R Z5575 u93 93),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3319,(R Z6846 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),Z4532,(R Z7760 u28 28),(R u7 Z725 7)⟩,⟨Z1831,(R (R Z5170 u20 20) u84 84),Z1831,Z1831⟩,⟨Z2648,(R Z5671 u100 100),Z2648,Z2648⟩,⟨Z3522,(R Z6982 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R Z7189 u16 16),(R u65 Z70 65)⟩,⟨Z1129,(R (R (R Z4913 u20 20) u78 78) u84 84),Z1129,Z1129⟩,⟨Z2070,(R Z5276 u86 86),Z2070,Z2070⟩,⟨Z2852,Z5821,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z330 71),Z4026,(R Z7412 u16 16),(R u71 Z330 71)⟩,⟨Z1370,(R Z5010 u78 78),Z1370,Z1370⟩,⟨Z2295,Z5500,Z2295,Z2295⟩,⟨(R u57 Z3020 57),Z6745,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4231 u86 86),(R Z7596 u28 28),(R u107 Z529 107)⟩,⟨(R u65 Z1700 65),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R (R Z5595 u96 96) u100 100),Z2507,Z2507⟩,⟨Z3357,Z6875,Z3357,Z3357⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4688,Z7809,(R (R Z808 u78 78) u96 96)⟩,⟨Z1903,(R (R Z5186 u20 20) u84 84),Z1903,Z1903⟩,⟨Z2667,(R Z5695 u100 100),Z2667,Z2667⟩,⟨Z3594,Z7046,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z163,Z3823,Z7227,Z163⟩,⟨(R u71 Z1169 71),(R (R Z4933 u78 78) u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5302 u86 86),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2873,Z5858,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z366 71),(R Z4096 u78 78),(R Z7442 u16 16),(R u71 Z366 71)⟩,⟨Z1390,(R Z5040 u78 78),Z1390,Z1390⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5522 u93 93) u100 100),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6782 u16 16),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z586,(R Z4407 u93 93),Z7654,Z586⟩,⟨Z1735,(R (R (R Z5126 u20 20) u84 84) u96 96),Z1735,Z1735⟩,⟨Z2556,(R Z5628 u96 96),Z2556,Z2556⟩,⟨Z3415,Z6896,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4756 u20 20) u84 84) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1949,(R Z5220 u86 86),Z1949,Z1949⟩,⟨Z2697,Z5713,Z2697,Z2697⟩,⟨Z3642,(R Z7080 u16 16),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,Z7086,(R u1 Z7 1)⟩,⟨(R Z887 u20 20),(R (R Z4762 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1963,(R (R Z5225 u86 86) u93 93),Z1963,Z1963⟩,⟨(R (R Z2716 u84 84) u100 100),Z5726,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R Z189 u100 100),Z3830,(R Z7248 u28 28),(R Z189 u100 100)⟩,⟨Z1177,(R (R Z4954 u78 78) u100 100),Z1177,Z1177⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5310 u86 86),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2878,Z5866,Z2878,Z2878⟩⟩,⟨⟨Z386,(R Z4118 u78 78),(R (R Z7448 u16 16) u28 28),Z386⟩,⟨(R u90 Z1424 90),(R Z5046 u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2351 62),(R (R Z5528 u93 93) u100 100),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u108 Z3107 108),(R Z6787 u16 16),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4416 u93 93),(R Z7688 u28 28),(R u108 Z591 108)⟩,⟨Z1756,(R (R (R Z5132 u20 20) u84 84) u100 100),Z1756,Z1756⟩,⟨Z2589,(R Z5637 u96 96),Z2589,Z2589⟩,⟨Z3427,Z6903,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,Z7120,(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z4818 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),(R (R Z5244 u86 86) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5748,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z269,Z3874,(R (R Z7297 u16 16) u28 28),Z269⟩,⟨(R u57 Z1250 57),(R (R Z4977 u78 78) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5433 u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z2927 u118 118),(R Z6341 u16 16),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4151 u20 20) u84 84),(R Z7472 u16 16),(R u65 Z431 65)⟩,⟨Z1559,(R (R (R Z5065 u20 20) u84 84) u86 86),Z1559,Z1559⟩,⟨(R Z2423 u43 43),(R Z5560 u93 93),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3254,Z6824,Z3254,Z3254⟩⟩,⟨⟨Z657,(R Z4492 u100 100),(R Z7742 u28 28),Z657⟩,⟨(R Z1791 u43 43),(R (R Z5151 u20 20) u84 84),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2632,(R Z5659 u100 100),Z2632,Z2632⟩,⟨Z3488,(R Z6941 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,Z7150,(R u1 Z43 1)⟩,⟨Z1077,Z4892,Z1077,Z1077⟩,⟨Z2046,(R Z5262 u86 86),Z2046,Z2046⟩,⟨Z2826,Z5780,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z318 71),Z3931,(R Z7359 u28 28),(R u71 Z318 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z4996 u78 78) u100 100),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5452 u100 100),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u121 Z2956 121),Z6731,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4185 u20 20) u84 84),Z7566,(R u90 Z486 90)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5097 u20 20) u84 84),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2454,(R Z5582 u93 93),Z2454,Z2454⟩,⟨Z3327,Z6854,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z742 71),Z4580,Z7771,(R u71 Z742 71)⟩,⟨Z1871,(R (R Z5175 u20 20) u84 84),Z1871,Z1871⟩,⟨Z2656,(R Z5684 u100 100),Z2656,Z2656⟩,⟨Z3534,(R Z6994 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3795,(R Z7195 u16 16),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z4918 u20 20) u78 78) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),(R Z5290 u86 86),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2857,Z5829,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4050 u20 20) u78 78) u84 84),(R Z7421 u16 16),(R u7 Z335 7)⟩,⟨Z1376,(R Z5017 u78 78),Z1376,Z1376⟩,⟨Z2308,Z5508,Z2308,Z2308⟩,⟨(R u121 Z3045 121),Z6756,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z548,(R Z4242 u86 86),Z7615,Z548⟩,⟨Z1714,(R (R (R Z5114 u20 20) u84 84) u93 93),Z1714,Z1714⟩,⟨(R u57 Z2522 57),(R Z5602 u96 96),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3376,Z6885,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),Z4710,Z7818,(R u1 Z817 1)⟩,⟨Z1921,(R (R Z5191 u20 20) u84 84),Z1921,Z1921⟩,⟨Z2674,(R Z5701 u100 100),Z2674,Z2674⟩,⟨Z3611,(R Z7068 u16 16),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,Z7096,(R u1 Z14 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4766 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5231 u86 86) u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2722,Z5730,Z2722,Z2722⟩⟩,⟨⟨Z194,Z3840,(R Z7252 u28 28),Z194⟩,⟨(R Z1203 u20 20),(R Z4963 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,(R (R Z5419 u93 93) u100 100),Z2136,Z2136⟩,⟨Z2894,Z5872,Z2894,Z2894⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4132 u20 20) u84 84),(R Z7453 u16 16),(R u1 Z398 1)⟩,⟨Z1461,(R Z5050 u78 78),Z1461,Z1461⟩,⟨(R u62 Z2360 62),(R Z5534 u93 93),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6792 u16 16),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z609,(R Z4456 u96 96),(R Z7695 u28 28),Z609⟩,⟨(R Z1760 u100 100),(R (R (R Z5136 u20 20) u84 84) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z5642 u96 96),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3437,Z6920,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R Z7129 u28 28),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z4826 u96 96) u100 100),Z1023,Z1023⟩,⟨(R u71 Z2013 71),(R (R Z5248 u86 86) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2771 u125 125),Z5762,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3878,(R Z7302 u16 16),(R (R Z297 u78 78) u86 86)⟩,⟨(R u121 Z1276 121),(R (R Z4981 u78 78) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5438 u96 96),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u57 Z2935 57),Z6527,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z453,(R (R Z4163 u20 20) u84 84),(R Z7486 u16 16),Z453⟩,⟨Z1566,(R (R (R Z5069 u20 20) u84 84) u86 86),Z1566,Z1566⟩,⟨(R u107 Z2428 107),(R Z5564 u93 93),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6837,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4501 u100 100),(R Z7748 u28 28),(R (R Z678 u16 16) u30 30)⟩,⟨Z1819,(R (R Z5155 u20 20) u84 84),Z1819,Z1819⟩,⟨Z2640,(R Z5664 u100 100),Z2640,Z2640⟩,⟨Z3501,Z6950,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,Z7156,(R u65 Z63 65)⟩,⟨Z1083,(R (R (R (R Z4904 u20 20) u78 78) u84 84) u86 86),Z1083,Z1083⟩,⟨Z2052,(R Z5267 u86 86),Z2052,Z2052⟩,⟨Z2836,Z5784,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z322 71),(R Z3974 u78 78),(R Z7398 u16 16),(R u71 Z322 71)⟩,⟨Z1358,(R (R Z5000 u78 78) u100 100),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5485,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u121 Z2963 121),Z6735,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z514,(R (R Z4199 u86 86) u93 93),(R Z7588 u28 28),Z514⟩,⟨(R u1 Z1666 1),(R (R Z5101 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z5586 u93 93),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3337,Z6860,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z749 71),Z4650,Z7781,(R u71 Z749 71)⟩,⟨Z1893,(R (R Z5179 u20 20) u84 84),Z1893,Z1893⟩,⟨Z2660,(R Z5688 u100 100),Z2660,Z2660⟩,⟨Z3550,Z7004,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,Z7204,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4923 u78 78) u86 86) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u100 100),(R Z5295 u86 86),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2862,Z5834,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4065 u78 78) u93 93),(R Z7427 u16 16),(R u7 Z341 7)⟩,⟨Z1381,(R Z5029 u78 78),Z1381,Z1381⟩,⟨Z2318,(R (R Z5513 u93 93) u96 96),Z2318,Z2318⟩,⟨(R u121 Z3055 121),(R Z6769 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z577,(R Z4322 u100 100),(R Z7633 u28 28),Z577⟩,⟨Z1723,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R Z5610 u96 96),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3384,Z6889,Z3384,Z3384⟩⟩,⟨⟨Z833,Z4722,Z7825,Z833⟩,⟨Z1925,(R (R Z5210 u86 86) u100 100),Z1925,Z1925⟩,⟨Z2683,(R Z5705 u100 100),Z2683,Z2683⟩,⟨Z3616,(R (R Z7072 u16 16) u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7101,(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z4781 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1984 7),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2741,Z5736,Z2741,Z2741⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,Z7257,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z4968 u78 78) u93 93),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R Z2159 u44 44),(R Z5424 u93 93),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2902 u64 64),Z6031,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4138 u20 20) u84 84) u96 96),(R Z7461 u16 16),(R u65 Z415 65)⟩,⟨(R Z1471 u30 30),(R Z5055 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2367 62),(R Z5539 u93 93),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3191 62),(R Z6796 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z621,(R Z4473 u100 100),Z7717,Z621⟩,⟨(R Z1764 u100 100),(R (R Z5142 u20 20) u84 84),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z5647 u96 96),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3446,(R Z6933 u16 16),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7135 u28 28),Z35⟩,⟨Z1044,(R Z4837 u96 96),Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R (R Z5253 u86 86) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2781 62),Z5767,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3882,Z7332,(R u7 Z306 7)⟩,⟨(R u90 Z1317 90),(R (R Z4986 u78 78) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5443 u100 100),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u57 Z2941 57),Z6593,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4171 u20 20) u84 84),Z7503,(R Z464 u26 26)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R (R Z5088 u20 20) u84 84) u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u107 Z2434 107),(R Z5571 u93 93),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨(R Z3263 u125 125),(R Z6842 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4512 u100 100),(R Z7753 u28 28),(R u7 Z720 7)⟩,⟨Z1825,(R (R Z5167 u20 20) u84 84),Z1825,Z1825⟩,⟨Z2645,(R Z5668 u100 100),Z2645,Z2645⟩,⟨Z3517,Z6973,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R Z7173 u16 16),(R u65 Z67 65)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z4909 u20 20) u78 78) u84 84) u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2058,(R Z5273 u86 86),Z2058,Z2058⟩,⟨Z2849,Z5818,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z327 71),Z4010,(R Z7406 u16 16),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),(R Z5006 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2284 108),Z5494,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6741,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4223 u86 86),(R Z7592 u28 28),(R Z519 u43 43)⟩,⟨(R u65 Z1694 65),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,(R (R Z5591 u96 96) u100 100),Z2489,Z2489⟩,⟨Z3352,Z6864,Z3352,Z3352⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4668,Z7800,(R (R Z805 u78 78) u96 96)⟩,⟨Z1898,(R (R Z5183 u20 20) u84 84),Z1898,Z1898⟩,⟨Z2664,(R Z5692 u100 100),Z2664,Z2664⟩,⟨Z3589,(R Z7038 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z156,Z3818,(R Z7217 u28 28),Z156⟩,⟨(R u71 Z1163 71),(R (R Z4927 u78 78) u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),(R Z5299 u86 86),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2868,Z5840,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z363 71),(R Z4080 u78 78),(R Z7436 u16 16),(R u71 Z363 71)⟩,⟨Z1387,(R Z5034 u78 78),Z1387,Z1387⟩,⟨Z2334,(R (R Z5518 u93 93) u96 96),Z2334,Z2334⟩,⟨(R u121 Z3059 121),(R Z6779 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4372 u93 93) u96 96),(R Z7645 u28 28),(R u108 Z581 108)⟩,⟨Z1729,(R (R (R Z5123 u20 20) u84 84) u96 96),Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R Z5616 u96 96),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3390,Z6893,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4753 u20 20) u84 84),Z7846,(R u65 Z847 65)⟩,⟨Z1937,(R Z5216 u86 86),Z1937,Z1937⟩,⟨(R Z2692 u20 20),Z5710,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3620,(R Z7076 u16 16),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R Z7108 u28 28),(R u65 Z22 65)⟩,⟨Z956,(R Z4801 u100 100),Z956,Z956⟩,⟨(R u7 Z1992 7),(R (R Z5240 u86 86) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2757,Z5741,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,Z7270,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z4973 u78 78) u93 93),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2164 108),(R Z5429 u93 93),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2914,(R Z6307 u16 16),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4142 u20 20) u84 84) u100 100),(R Z7467 u16 16),(R u65 Z424 65)⟩,⟨Z1555,(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),Z1555,Z1555⟩,⟨Z2404,(R Z5547 u93 93),Z2404,Z2404⟩,⟨(R Z3232 u64 64),Z6810,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4482 u100 100),(R Z7736 u28 28),(R Z647 u78 78)⟩,⟨(R Z1787 u43 43),(R (R Z5146 u20 20) u84 84),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2623,(R Z5655 u100 100),Z2623,Z2623⟩,⟨Z3454,(R Z6937 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7143,(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),Z4857,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2035,(R (R Z5257 u86 86) u100 100),Z2035,Z2035⟩,⟨(R u62 Z2789 62),Z5776,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z314 7),Z3886,(R Z7343 u28 28),(R u7 Z314 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z4991 u78 78) u100 100),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u107 Z2233 107),(R Z5448 u100 100),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u57 Z2946 57),Z6717,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4180 u20 20) u84 84),Z7515,(R u90 Z476 90)⟩,⟨(R Z1604 u96 96),(R (R Z5092 u20 20) u84 84),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u107 Z2440 107),(R Z5576 u93 93),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3321,(R Z6847 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),Z4540,(R Z7761 u28 28),(R u71 Z733 71)⟩,⟨Z1834,(R (R Z5171 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2649,(R Z5680 u100 100),Z2649,Z2649⟩,⟨Z3524,Z6983,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R Z7190 u16 16),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z4914 u20 20) u78 78) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R Z5285 u86 86),Z2071,Z2071⟩,⟨Z2853,Z5822,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z331 71),Z4030,(R (R Z7413 u16 16) u28 28),(R u71 Z331 71)⟩,⟨Z1372,(R Z5013 u78 78),Z1372,Z1372⟩,⟨Z2299,Z5502,Z2299,Z2299⟩,⟨(R u57 Z3022 57),Z6746,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4232 u86 86),Z7598,(R u107 Z535 107)⟩,⟨(R u65 Z1701 65),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),(R (R Z5596 u96 96) u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3359,Z6876,Z3359,Z3359⟩⟩,⟨⟨(R Z809 u96 96),Z4691,Z7810,(R Z809 u96 96)⟩,⟨Z1905,(R (R Z5187 u20 20) u84 84),Z1905,Z1905⟩,⟨Z2668,(R Z5696 u100 100),Z2668,Z2668⟩,⟨Z3595,Z7048,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3824,(R Z7228 u28 28),(R Z164 u20 20)⟩,⟨(R u71 Z1171 71),(R (R Z4934 u78 78) u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z5303 u86 86),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2874,Z5859,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z367 71),(R Z4102 u78 78),(R (R Z7444 u16 16) u28 28),(R u71 Z367 71)⟩,⟨Z1391,(R Z5041 u78 78),Z1391,Z1391⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5524 u93 93) u100 100),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6783 u16 16) u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4408 u93 93),Z7665,(R u108 Z587 108)⟩,⟨Z1743,(R (R (R Z5127 u20 20) u84 84) u100 100),Z1743,Z1743⟩,⟨Z2560,(R Z5629 u96 96),Z2560,Z2560⟩,⟨Z3417,Z6898,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4757 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1950,(R Z5221 u86 86),Z1950,Z1950⟩,⟨Z2703,Z5714,Z2703,Z2703⟩,⟨Z3644,(R Z7081 u16 16),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39134 ok39134)
