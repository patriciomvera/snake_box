import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s28763 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 127555161325704) (lf 8633913990591875072044) (lf 127555161325704) (lf 127555161325704)) (node (lf 42336231399437) (lf 8265123239698251857992) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040935654) (lf 1130507971886301232) (lf 16040935654) (lf 16040935654))) (node (node (lf 918828892453707908) (lf 1053947873035026443) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3959840787) (lf 864790092957876276) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 9150566962934502342742) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 7453151215494289850380) (lf 2056411) (lf 2056411))) (node (node (lf 13745439023113) (lf 1053936877918584856) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276699) (lf 9150485880549023481910) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 1130491476527284232) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 1071939182068695062) (lf 3277083) (lf 3277083))) (node (node (lf 10625756967207516225560) (lf 7822194192156302082076) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 55531042054213) (lf 1008908579568877626) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 1130534358420930582) (lf 135805726941351) (lf 135805726941351)) (lf 3342667))) (node (node (node (lf 1335443) (lf 125351036649483) (lf 1335443) (lf 1335443)) (node (lf 128655344099490) (lf 8265096202707324796972) (lf 128655344099490) (lf 128655344099490)) (node (lf 8117504253868195217548) (lf 1053952272424058952) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 134706147213368) (lf 811091) (lf 811091))) (node (node (lf 1712289) (lf 1008918473160097803) (lf 1712289) (lf 1712289)) (node (lf 1387137825643986964) (lf 9150539922645040398388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101255893) (lf 1117010363788755030) (lf 15101255893) (lf 15101255893)) (node (lf 1040505) (lf 7453250294686092181516) (lf 1040505) (lf 1040505))) (node (node (lf 85232590831888008332066826) (lf 102262098051096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7084401006900703232156) (lf 8412679167994082541622) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101304993) (lf 1103463281961631756) (lf 15101304993) (lf 15101304993)) (node (lf 3260711) (lf 8560054952304818077732) (lf 3260711) (lf 3260711))) (node (node (lf 15235080355) (lf 819740901605031964) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 900825487046672448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196226605860044872) (lf 1130500274231050272) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3490133))) (node (node (node (lf 10000375941) (lf 954857684640038923) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 1026915280557473836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192777) (lf 9150611993433217990732) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 1130534361910591562) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 117656200593419) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 1026919678603984948) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 1117012562812010586) (lf 52232909840411) (lf 52232909840411)) (node (lf 3416479) (lf 675621311724306452) (lf 3416479) (lf 3416479))) (node (node (lf 18143888187405) (lf 1008918473160097816) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819316918) (lf 8634103147273783115830) (lf 12819316918) (lf 12819316918)) (node (lf 15772442787) (lf 1103496267310956556) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 8560081977201117233194) (lf 3309873) (lf 3309873))) (node (node (lf 15369347237) (lf 954848891365916700) (lf 15369347237) (lf 15369347237)) (node (lf 1477237857751474244) (lf 981890279399964736) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 1630363545428901930) (lf 1103496268921569316) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3318163))) (node (node (node (lf 13490004101) (lf 98963563118603) (lf 13490004101) (lf 13490004101)) (node (lf 1450033) (lf 8412535051706494795828) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 9150566961834990714964) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 675614714654539784) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087049461892) (lf 128650377510919) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953542169) (lf 8264979114614571089974) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832853205) (lf 1117018059967430756) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 7453277320681902964756) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 1053965465221333016) (lf 4228128799) (lf 4228128799)) (node (lf 106115624206496) (lf 900822187572265018) (lf 106115624206496) (lf 106115624206496)) (node (lf 9003074083391570215076) (lf 1130531059751780372) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391803)) (node (node (lf 126456052375714) (lf 1053928083168247836) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979607107) (lf 9150639008433912496192) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726061) (lf 1103509463195516966) (lf 15906726061) (lf 15906726061)) (lf 3391851)))) (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 58827831894059) (lf 8043645201829859950636) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920104460) (lf 981894678385999944) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584211049) (lf 1103509463866605616) (lf 7584211049) (lf 7584211049))) (node (node (lf 385055) (lf 918844280247222283) (lf 385055) (lf 385055)) (node (lf 12148170899) (lf 900818889976905780) (lf 12148170899) (lf 12148170899)) (node (lf 14967038163) (lf 1008923972731666518) (lf 14967038163) (lf 14967038163)) (node (lf 2056381) (lf 8781316788803793485836) (lf 2056381) (lf 2056381))) (node (node (lf 31337759301641) (lf 1026919677798285336) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029082) (lf 8486421108292781178934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195735) (lf 1130496974085505032) (lf 123710025195735) (lf 123710025195735)) (node (lf 3473693) (lf 6272631660065350516762) (lf 3473693) (lf 3473693))) (node (node (lf 15101075617) (lf 774704906270769180) (lf 15101075617) (lf 15101075617)) (node (lf 125907840311491) (lf 8634112156672061128762) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 1130496975293464602) (lf 1908841) (lf 1908841)) (lf 3490125))) (node (node (node (lf 1089541) (lf 819740897712504843) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 963864886713696300) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 8265096220299510841420) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023669) (lf 1130517868430622782) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 112158642372619) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675319574676) (lf 963869283820683316) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711950551) (lf 1008926170815397978) (lf 16711950551) (lf 16711950551)) (node (lf 991345) (lf 7453277316283856453644) (lf 991345) (lf 991345))) (node (node (lf 120407060603027) (lf 981890277923356696) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956091) (lf 963870384271835190) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 1130488178260787212) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 7453340379872779288612) (lf 3195179) (lf 3195179))) (node (node (lf 1351717) (lf 837755300114546716) (lf 1351717) (lf 1351717)) (node (lf 15503909065) (lf 954868681635692608) (lf 15503909065) (lf 15503909065)) (node (lf 136904835915977) (lf 1130514567882424352) (lf 136904835915977) (lf 136904835915977)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 1053936877918584843) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 1035922480751755308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716473473078771784) (lf 9150639015030982262860) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2040053) (lf 1103512764549021776) (lf 2040053) (lf 2040053))) (node (node (lf 46732801155093) (lf 1053962166686400523) (lf 46732801155093) (lf 46732801155093)) (node (lf 855784546461073558) (lf 1035926877858742324) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558295504352788506) (lf 1035951067114553440) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 7231817312605183361044) (lf 3211529) (lf 3211529))) (node (node (lf 1279038238836817932) (lf 1008922871206674456) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592313) (lf 1035927977370370102) (lf 4362592313) (lf 4362592313)) (node (lf 1603338648727339076) (lf 1130534357749841932) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424565) (lf 1071953475719856176) (lf 3424565) (lf 3424565))) (node (node (lf 125906229436549) (lf 963856090620674076) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638012101) (lf 8634085138372831739968) (lf 15638012101) (lf 15638012101)) (node (lf 130307900137643) (lf 1103509463061299236) (lf 130307900137643) (lf 130307900137643)) (lf 3391845))) (node (node (node (lf 352267) (lf 963870381587218443) (lf 352267) (lf 352267)) (node (lf 1369155862660497452) (lf 8043618184630142189620) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14430134467) (lf 1008922873220038740) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 747672308692598792) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447000599) (lf 136347495825419) (lf 47832447000599) (lf 47832447000599)) (node (lf 11511056563710617616408) (lf 7527136373262611120182) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101305037) (lf 1053968765098475622) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 1044916484390191124) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 1117018059967332376) (lf 6375596059) (lf 6375596059)) (node (lf 1614019) (lf 8486421110491804434490) (lf 1614019) (lf 1614019)) (node (lf 13208400242012188368994) (lf 1103472078725873686) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3522875)) (node (node (lf 11879637129) (lf 7822230229749414133804) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385788735498) (lf 1116998269160849472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1067481769849749676) (lf 1130500274902138922) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3539307)))) (node (node (node (node (lf 286731) (lf 85763786211339) (lf 286731) (lf 286731)) (node (lf 129204227498147) (lf 7822320301741961707564) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871693) (lf 1026930673720262728) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584210993) (lf 138001460478008) (lf 7584210993) (lf 7584210993))) (node (node (lf 1155209) (lf 1008916274136809483) (lf 1155209) (lf 1155209)) (node (lf 12550824099) (lf 8412634130898297126964) (lf 12550824099) (lf 12550824099)) (node (lf 14967038103) (lf 1035945569556414550) (lf 14967038103) (lf 14967038103)) (node (lf 1941725) (lf 7453178237092054122508) (lf 1941725) (lf 1941725))) (node (node (lf 31338296188937) (lf 900819985864507416) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685107373) (lf 8043735279319965663286) (lf 12685107373) (lf 12685107373)) (node (lf 15034212566) (lf 1130507969201946632) (lf 15034212566) (lf 15034212566)) (node (lf 3244321) (lf 7453250302382673575962) (lf 3244321) (lf 3244321))) (node (node (lf 2885984291) (lf 9150395794262824747036) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 9150639005135377612858) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642343) (lf 1130514567479771162) (lf 66528037642343) (lf 66528037642343)) (lf 3244369))) (node (node (node (lf 4630585349) (lf 954848888546885643) (lf 4630585349) (lf 4630585349)) (node (lf 1351104630041640972) (lf 981879284283686956) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 8265123241897275113548) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 1103496271069052996) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 1053958868151468043) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 981883682330198068) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711852233) (lf 8634112174264247173210) (lf 16711852233) (lf 16711852233)) (node (lf 925761) (lf 1044912086343680012) (lf 925761) (lf 925761))) (node (node (lf 119857237680274) (lf 105560632983576) (lf 119857237680274) (lf 119857237680274)) (node (lf 96114251527134608856891422) (lf 9150566945342316298294) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 7181492323) (lf 1103473177566429196) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 855775192826708006) (lf 3440941) (lf 3440941))) (node (node (lf 10773132750418740527108) (lf 864776898818342940) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 126458200129730) (lf 8265105220901695832128) (lf 126458200129730) (lf 126458200129730)) (node (lf 16712016101) (lf 1103473179177041956) (lf 16712016101) (lf 16712016101)) (lf 3391835))) (node (node (node (lf 188423) (lf 94566456066059) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 1116987273641852972) (lf 4228259887) (lf 4228259887)) (node (lf 15101206733) (lf 8043744303011894837332) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 1130534363923857512) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 123152819290123) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 9150639001836842729524) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245066907) (lf 1117015860944175200) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 6493992585651732906004) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 1117009263874179096) (lf 86322065875085) (lf 86322065875085)) (node (lf 35737953509409) (lf 1116992771199991862) (lf 35737953509409) (lf 35737953509409)) (node (lf 128108474425541) (lf 1103478675661520916) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359031) (lf 8191291228506517274698) (lf 3359031) (lf 3359031))) (node (node (lf 10847144907794593103878) (lf 981870488190664732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1908937) (lf 8634103152771341254720) (lf 1908937) (lf 1908937)) (node (lf 129207851638955) (lf 1130500274633703462) (lf 129207851638955) (lf 129207851638955)) (lf 3539301))) (node (node (node (lf 9887652997285959254020) (lf 918836583665713159) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953460909) (lf 7527136372163099492404) (lf 12953460909) (lf 12953460909)) (node (lf 8043744303020015894674) (lf 1035944470984310868) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577650871) (lf 5903624713299868942348) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279848181766) (lf 819740897712504856) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 8412580088802280210486) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 1117021358502314090) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 8781532965983954173972) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 126452293746712) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 954865383100809274) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1130500273559961622) (lf 16040927463) (lf 16040927463)) (lf 3277119)) (node (node (lf 15637815461) (lf 7084369473998944649260) (lf 15637815461) (lf 15637815461)) (node (lf 119860459299010) (lf 918844283602698312) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826572574823) (lf 1130511270018580522) (lf 69826572574823) (lf 69826572574823)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553869885451) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944578930204834) (lf 8633995055385167888428) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306155323533) (lf 1035937872975020104) (lf 130306155323533) (lf 130306155323533)) (node (lf 7583965233) (lf 138002668585016) (lf 7583965233) (lf 7583965233))) (node (node (lf 1319049) (lf 1117002666804314123) (lf 1319049) (lf 1319049)) (node (lf 31339638464533) (lf 7896161325630509187124) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577716439) (lf 9150639020528540401750) (lf 16577716439) (lf 16577716439)) (node (lf 8523735135) (lf 7453223273088327909388) (lf 8523735135) (lf 8523735135))) (node (node (lf 50029725442067) (lf 100063074762776) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559197) (lf 954863184077553718) (lf 12953559197) (lf 12953559197)) (node (lf 53332689952801) (lf 1130525561388253192) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178789) (lf 747687701855387684) (lf 3178789) (lf 3178789))) (node (node (lf 12013838499) (lf 7822239228152575868956) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 1116994970625966138) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454227529) (lf 1130534358689366042) (lf 62129454227529) (lf 62129454227529)) (lf 3375445))) (node (node (node (lf 2483200005) (lf 85769423388683) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577771) (lf 8634085127377715462188) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192783) (lf 1008918474234003532) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023603) (lf 1130534361507938372) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 981902372551442443) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1008905280094470196) (lf 34638307581975) (lf 34638307581975)) (node (lf 136353804878024) (lf 9150639022727563657306) (lf 136353804878024) (lf 136353804878024)) (node (lf 3219847) (lf 8191264172823892541452) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 1053952271081603096) (lf 1286173) (lf 1286173)) (node (lf 105565935583414) (lf 8634085132875273601078) (lf 105565935583414) (lf 105565935583414)) (node (lf 15369789603) (lf 134699570102284) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 999890383050047526) (lf 3178801) (lf 3178801))) (node (node (lf 125905692565667) (lf 8043735265026314502172) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 8265123235300205346880) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 137999715598372) (lf 1925227) (lf 1925227)) (lf 3539291))) (node (node (node (lf 9740205143286557491204) (lf 954862082686615563) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468971) (lf 7822239241346715402292) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 963886876946251860) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 5903624711100845686792) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 1117018059967332363) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279136309) (lf 1116991672091082804) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 9150621013826612281444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260685) (lf 6494019607249497178132) (lf 3260685) (lf 3260685))) (node (node (lf 8117414155484147122316) (lf 1026940568519524376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691323553) (lf 8633941019886220738618) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474179749) (lf 1130507970007253012) (lf 128108474179749) (lf 128108474179749)) (lf 3227961)) (node (node (lf 12282290339) (lf 1026906484464451612) (lf 12282290339) (lf 12282290339)) (node (lf 15638012041) (lf 8634112159970596012096) (lf 15638012041) (lf 15638012041)) (node (lf 9224435015574619766954) (lf 1103489671985922086) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3228009))) (node (node (node (lf 11611119757) (lf 981886979388424203) (lf 11611119757) (lf 11611119757)) (node (lf 1466419) (lf 8265006135112823734324) (lf 1466419) (lf 1466419)) (node (lf 186922681532436) (lf 116556689178708) (lf 186922681532436) (lf 186922681532436)) (node (lf 8121032761) (lf 6493920523659648335884) (lf 8121032761) (lf 8121032761))) (node (node (lf 14362534034) (lf 1116978477548142616) (lf 14362534034) (lf 14362534034)) (node (lf 1414162721943142426) (lf 864791192469504054) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 1130480481410842632) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490073) (lf 8191075027137100775446) (lf 3490073) (lf 3490073))) (node (node (lf 53330676293657) (lf 136347495825432) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 981886980865081402) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 1103489670912180246) (lf 16040911075) (lf 16040911075)) (lf 3457353)) (node (node (lf 127555161342116) (lf 819749697698054188) (lf 127555161342116) (lf 127555161342116)) (node (lf 128657491845314) (lf 954873080621727816) (lf 128657491845314) (lf 128657491845314)) (node (lf 110620845065368920025317422) (lf 1130531061228175402) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506547))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 837764096207568940) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8634058121173113978952) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958122) (lf 1130514568956166192) (lf 1958122) (lf 1958122))) (node (node (lf 253963) (lf 105560632983563) (lf 253963) (lf 253963)) (node (lf 12282405043) (lf 8043681235024925491252) (lf 12282405043) (lf 12282405043)) (node (lf 1540295950055694418) (lf 981902374967394390) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 2056379) (lf 7674512144379207122956) (lf 2056379) (lf 2056379))) (node (node (lf 31337759301653) (lf 94565516541976) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015911211163) (lf 900819989488533558) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 1103472077786349576) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326235) (lf 8191264178321450680342) (lf 3326235) (lf 3326235))) (node (node (lf 12953329821) (lf 8412490002516081475612) (lf 12953329821) (lf 12953329821)) (node (lf 55531042086981) (lf 8634103149472806371386) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911015) (lf 1130491477735243802) (lf 16040911015) (lf 16040911015)) (lf 3375437))) (node (node (node (lf 1597587) (lf 7516389387) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 954857686519414828) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 1117002666804641864) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 138004682096696) (lf 811059) (lf 811059))) (node (node (lf 1712305) (lf 1053954470104891403) (lf 1712305) (lf 1712305)) (node (lf 1387139475112755220) (lf 954862085505450036) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430150857) (lf 8412724223781565628506) (lf 14430150857) (lf 14430150857)) (node (lf 1040497) (lf 8191120057635816423436) (lf 1040497) (lf 1040497))) (node (node (lf 85232590957988797898440714) (lf 102263037575192) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564735) (lf 8486466144289054965814) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 1130484879725854732) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309863) (lf 792723698129174564) (lf 3309863) (lf 3309863))) (node (node (lf 12013887651) (lf 819740902544556060) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 8265060184905422045248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835916005) (lf 134700912279584) (lf 136904835916005) (lf 136904835916005)) (lf 3539285))) (node (node (node (lf 11074117765) (lf 963864884028997643) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 1026915281496997932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502292552) (lf 1026932873683042380) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1859763) (lf 1130525566220091472) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1008926169741606923) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 9150611980239078457396) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 1026943867859796064) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3449251) (lf 7231799298206673846292) (lf 3449251) (lf 3449251))) (node (node (lf 10477894764999764770828) (lf 112157702848536) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 1026920778115612726) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1130517865075179532) (lf 1876069) (lf 1876069)) (node (lf 3326257) (lf 1044928579018096682) (lf 3326257) (lf 3326257))) (node (node (lf 12148056197) (lf 8043744272225569259548) (lf 12148056197) (lf 12148056197)) (node (lf 12101532530700077006856) (lf 9150566950839874437184) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1630361895557480490) (lf 1130517866685792292) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3342687))) (node (node (node (lf 1646729) (lf 98964502642699) (lf 1646729) (lf 1646729)) (node (lf 35737416622125) (lf 8486322028001467220020) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916739) (lf 981901275455766612) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 7453160220494521352200) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230220957683957892) (lf 128650377510923) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524816023605) (lf 8633913996089433210934) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853197) (lf 125352782200932) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 8781442893991406600212) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 123152819290136) (lf 6375612447) (lf 6375612447)) (node (lf 106115489988768) (lf 9150485882748046737466) (lf 106115489988768) (lf 106115489988768)) (node (lf 9003074085041038983332) (lf 1130534358286712852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440955)) (node (node (lf 11879637157) (lf 1116978477548830748) (lf 11879637157) (lf 11879637157)) (node (lf 99739700883462732043010058) (lf 1053947874377547840) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 1130531060959739942) (lf 15906676941) (lf 15906676941)) (lf 3441003)))) (node (node (node (node (lf 286727) (lf 3219847) (lf 286727) (lf 286727)) (node (lf 90067113590792198824411146) (lf 8633941012189639344172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 1008916275210747976) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856913489) (lf 1130531061630828592) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647199) (lf 954873077803057163) (lf 647199) (lf 647199)) (node (lf 12550856883) (lf 7822338320538517733428) (lf 12550856883) (lf 12550856883)) (node (lf 1761491) (lf 8486529212276024311894) (lf 1761491) (lf 1761491)) (node (lf 2007277) (lf 6272586616372495335436) (lf 2007277) (lf 2007277))) (node (node (lf 18143619751945) (lf 98963563118616) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224218816401005428890) (lf 918834387058524214) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123160269373654) (lf 1130500272620437512) (lf 123160269373654) (lf 123160269373654)) (node (lf 3490077) (lf 738675005042491418) (lf 3490077) (lf 3490077))) (node (node (lf 123158188531868) (lf 7896017197248293535772) (lf 123158188531868) (lf 123158188531868)) (node (lf 125908377182403) (lf 1035930176393625658) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243941) (lf 1130500273828397082) (lf 62129454243941) (lf 62129454243941)) (lf 3539277))) (node (node (node (lf 872488965) (lf 837755296490422283) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 8265123224305089069100) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 954875278705459276) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 1130525565012131902) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 963886874261880843) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 963869284760207412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711868617) (lf 1008926171754922074) (lf 16711868617) (lf 16711868617)) (node (lf 991329) (lf 8560081960708442816524) (lf 991329) (lf 991329))) (node (node (lf 120409073885339) (lf 1026926274868150296) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956087) (lf 8265123229802647207990) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 1130491476795719692) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 8781559996377811468324) (lf 3244331) (lf 3244331))) (node (node (lf 55528894275619) (lf 837755301054070812) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503909059) (lf 9150539929242110165056) (lf 15503909059) (lf 15503909059)) (node (lf 16712016103) (lf 1130517866417356832) (lf 16712016103) (lf 16712016103)) (lf 3473751))) (node (node (node (lf 13221798021) (lf 94565516541963) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 1053936878321745964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716473473078755400) (lf 1117004865827897420) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2007269) (lf 1130534362313244752) (lf 2007269) (lf 2007269))) (node (node (lf 46732801187861) (lf 119854284357643) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220161190) (lf 9150620987438333214772) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610379350219) (lf 1035951068054077536) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 8781343814799604269076) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305586188) (lf 1026937269984591896) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356162593) (lf 1053942375879884854) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727339044) (lf 1103472078591655956) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473717) (lf 909834881834975288) (lf 3473717) (lf 3473717))) (node (node (lf 8412526040113556504708) (lf 8265123215508996046876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 1008911877164236864) (lf 13490495625) (lf 13490495625)) (node (lf 131407411962059) (lf 1103512761596231716) (lf 131407411962059) (lf 131407411962059)) (lf 3424613))) (node (node (node (lf 614411) (lf 981884780365135883) (lf 614411) (lf 614411)) (node (lf 11216124835161333678124) (lf 8633913994989921583156) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430134419) (lf 1026937270790029396) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 1044909887320424456) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 8456634379) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11511308769138242404404) (lf 7822284278442500816950) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 15101304989) (lf 1117019159479058534) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 1071938082557067284) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 125352782102552) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 918836586081779770) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777123) (lf 1130493676490096662) (lf 131407277777123) (lf 131407277777123)) (lf 3162431)) (node (node (lf 15637815463) (lf 8633886968994110799916) (lf 15637815463) (lf 15637815463)) (node (lf 129206375243971) (lf 8265060189303468556360) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 134701583368234) (lf 1957999) (lf 1957999)) (lf 3244399)))) (node (node (node (node (lf 286739) (lf 94560952975371) (lf 286739) (lf 286739)) (node (lf 129205167038635) (lf 900814490990870572) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510062301381) (lf 9150611991234194735176) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856716849) (lf 134703328297016) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1319053) (lf 1026930672914726923) (lf 1319053) (lf 1319053)) (node (lf 12550824083) (lf 918833287546896436) (lf 12550824083) (lf 12550824083)) (node (lf 2023639) (lf 9150621006130030886998) (lf 2023639) (lf 2023639)) (node (lf 1941693) (lf 720652909951582220) (lf 1941693) (lf 1941693))) (node (node (lf 10330428900450345598996) (lf 981884780365135896) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12685107357) (lf 8265096208204882935862) (lf 12685107357) (lf 12685107357)) (node (lf 14967062742) (lf 1130514566271811592) (lf 14967062742) (lf 14967062742)) (node (lf 3277089) (lf 747685502832132128) (lf 3277089) (lf 3277089))) (node (node (lf 2886000675) (lf 810733703289798684) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 1053944575842664506) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243913) (lf 1130517866014703642) (lf 62129454243913) (lf 62129454243913)) (lf 3260753))) (node (node (node (lf 1409392645) (lf 963856087935844363) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510409228) (lf 9150566939844758159404) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 9150566957436944203852) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 1103503967650562116) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 116555749425163) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 9150566944242804670516) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711950537) (lf 1035947768579670106) (lf 16711950537) (lf 16711950537)) (node (lf 794689) (lf 1071933684510556172) (lf 794689) (lf 794689))) (node (node (lf 119859250954395) (lf 105561572507672) (lf 119859250954395) (lf 119859250954395)) (node (lf 96114251527134608856825886) (lf 981884782781349942) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 1130494775330652172) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 882796790993584166) (lf 3457325) (lf 3457325))) (node (node (lf 11611185315) (lf 900805694897848348) (lf 11611185315) (lf 11611185315)) (node (lf 15436792008) (lf 8486466149786613104704) (lf 15436792008) (lf 15436792008)) (node (lf 15638241481) (lf 1130496975964553252) (lf 15638241481) (lf 15638241481)) (lf 3440987))) (node (node (node (lf 319495) (lf 819754091852234763) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 94566456623148) (lf 7449485359) (lf 7449485359)) (node (lf 15101206729) (lf 8634040113371674230868) (lf 15101206729) (lf 15101206729)) (node (lf 8523817079) (lf 5460866824533992112136) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516339626117) (lf 1117015860944044043) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 1053941277307781172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 123153758945376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 738671706507608084) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 116556688949272) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362477601) (lf 100064014762038) (lf 4362477601) (lf 4362477601)) (node (lf 130307497681093) (lf 1130500273425743892) (lf 130307497681093) (lf 130307497681093)) (lf 3408183)) (node (node (lf 10847144912192639614982) (lf 981870489130188828) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646729) (lf 1026926275673751616) (lf 1646729) (lf 1646729)) (node (lf 9224444023324234498250) (lf 134701314932774) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3359079))) (node (node (node (lf 9887797112474035109892) (lf 954865381221548043) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1450157) (lf 7822284277342989189172) (lf 1450157) (lf 1450157)) (node (lf 186922681647172) (lf 9150639019429028773972) (lf 186922681647172) (lf 186922681647172)) (node (lf 1117028512710705334) (lf 6051198665889813790732) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84023517546408279781031942) (lf 981870486713761816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629418) (lf 8486367065097252634678) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8265136760400524181660) (lf 128651317084266) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277079) (lf 7674755343157132083220) (lf 3277079) (lf 3277079))) (node (node (lf 35736342732825) (lf 128650377510936) (lf 35736342732825) (lf 35736342732825)) (node (lf 1728707) (lf 954865384040333370) (lf 1728707) (lf 1728707)) (node (lf 131407277777063) (lf 134700241190934) (lf 131407277777063) (lf 131407277777063)) (lf 3309887)) (node (node (lf 15637717129) (lf 8264961094718503436332) (lf 15637717129) (lf 15637717129)) (node (lf 128656552321218) (lf 8265096218100487585864) (lf 128656552321218) (lf 128656552321218)) (node (lf 69826438324327) (lf 1130514568553513002) (lf 69826438324327) (lf 69826438324327)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 117653515730955) (lf 1204357) (lf 1204357)) (node (lf 128654404575394) (lf 918828889500385324) (lf 128654404575394) (lf 128654404575394)) (node (lf 121509793800333) (lf 9150620998433449492552) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 134705073340472) (lf 974947) (lf 974947))) (node (node (lf 1450121) (lf 954875276826345483) (lf 1450121) (lf 1450121)) (node (lf 1387139475112869924) (lf 8265096207105371308084) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14967038103) (lf 1053959969005453398) (lf 14967038103) (lf 14967038103)) (node (lf 8523735103) (lf 8560027917512914272268) (lf 8523735103) (lf 8523735103))) (node (node (lf 50031738724379) (lf 100064014286872) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 9150539923744552026166) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 1103509461182251016) (lf 15101321425) (lf 15101321425)) (node (lf 3162407) (lf 765702100364902436) (lf 3162407) (lf 3162407))) (node (node (lf 15235063971) (lf 8043600157037493141532) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 7527172407557188288576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500738633) (lf 1130493677161185312) (lf 66527500738633) (lf 66527500738633)) (lf 3391829))) (node (node (node (lf 9463472261) (lf 85770362912779) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059301) (lf 1008900882047959084) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750395977) (lf 1008918475173527628) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 1130517869235929162) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 1008923970718318603) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 1008905281033994292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136354475983048) (lf 1053962168028708954) (lf 136354475983048) (lf 136354475983048)) (node (lf 3252619) (lf 8560199054298754662412) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236565) (lf 109958679560216) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935583414) (lf 1008906379606097974) (lf 105565935583414) (lf 105565935583414)) (node (lf 15772475619) (lf 137998104985612) (lf 15772475619) (lf 15772475619)) (node (lf 3211569) (lf 1044926379994841126) (lf 3211569) (lf 3211569))) (node (node (lf 125906229436579) (lf 8412670146501176623132) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 8412697187890150195264) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 1130507971080994852) (lf 61030076604459) (lf 61030076604459)) (lf 3162463))) (node (node (node (lf 1188989884648439812) (lf 963869282075574283) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4228243495) (lf 7896026217641687826484) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 8265123246295321624660) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 666607515399782408) (lf 8523800679) (lf 8523800679))) (node (node (lf 810733704834072708) (lf 125352782102539) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558553) (lf 7084387493895012302902) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224362949183415074970) (lf 1035953267077333092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293453) (lf 7231889370199221420052) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615890572) (lf 119854284357656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115624304816) (lf 864793390553235514) (lf 106115624304816) (lf 106115624304816)) (node (lf 9003074085041039229124) (lf 1130514567077117972) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277113)) (node (node (lf 15503515811) (lf 1026906485403975708) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 1035933474928508992) (lf 1663051) (lf 1663051)) (node (lf 9224444022773874507946) (lf 1130514568285077542) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3309929))) (node (node (node (lf 13758603405) (lf 1053944574500093959) (lf 13758603405) (lf 13758603405)) (node (lf 3691421747) (lf 8412580087702768582708) (lf 3691421747) (lf 3691421747)) (node (lf 14295916693) (lf 1117009264277127252) (lf 14295916693) (lf 14295916693)) (node (lf 1693419988264484920) (lf 666609714423037964) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 117659959222418) (lf 85770362912792) (lf 117659959222418) (lf 117659959222418)) (node (lf 105016045559979) (lf 8043681236124437119030) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690001999) (lf 1130484879457419272) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162395) (lf 747680005273993238) (lf 3162395) (lf 3162395))) (node (node (lf 10625612834976808796184) (lf 8456634392) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1613893) (lf 9150566947541339553850) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 1130514567211335702) (lf 131407143526567) (lf 131407143526567)) (lf 3490121)) (node (node (lf 1044931881714614408) (lf 819749698637578284) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1679437) (lf 8634040106774604464200) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332299202606) (lf 1130534359763107882) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3539315))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 32438747504683) (lf 837764097147093036) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495239061920104516) (lf 981894677446475848) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1958118) (lf 1130517867491098672) (lf 1958118) (lf 1958118))) (node (node (lf 385035) (lf 105561572507655) (lf 385035) (lf 385035)) (node (lf 12550840499) (lf 900818889037381684) (lf 12550840499) (lf 12550840499)) (node (lf 12618104422856248672278) (lf 8634085150467459645526) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056429) (lf 8191020978444014092300) (lf 2056429) (lf 2056429))) (node (node (lf 18143619768329) (lf 94566456066072) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816351084699) (lf 8043699250522946633782) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658228184424664121374) (lf 1130493675550572552) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375389) (lf 720660606532976666) (lf 3375389) (lf 3375389))) (node (node (lf 15100813469) (lf 8633850931400998748188) (lf 15100813469) (lf 15100813469)) (node (lf 125907571876035) (lf 1026922977138868282) (lf 125907571876035) (lf 125907571876035)) (node (lf 16577781927) (lf 1130493676758532122) (lf 16577781927) (lf 16577781927)) (lf 3440973))) (node (node (node (lf 1597603) (lf 774704900767711243) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 9150539918246993887276) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 109959619412040) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 679987) (lf 1130511271360757822) (lf 679987) (lf 679987))) (node (node (lf 936845490254872712) (lf 112157702848523) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 99517816152213) (lf 8043744285419708792884) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711868629) (lf 8486511200076538052698) (lf 16711868629) (lf 16711868629)) (node (lf 1040481) (lf 8560054939110678544396) (lf 1040481) (lf 1040481))) (node (node (lf 85232590957989897410068490) (lf 900825483422728216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 963870383332311094) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101206689) (lf 1103464381473275916) (lf 15101206689) (lf 15101206689)) (node (lf 3326247) (lf 7453277329477995986980) (lf 3326247) (lf 3326247))) (node (node (lf 15235113123) (lf 7527109337371195686940) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 9150503900445091135552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108608659657) (lf 137999447162912) (lf 128108608659657) (lf 128108608659657)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 981879282806915079) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 8634112148975479734316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226540220488) (lf 1035940071998275660) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1728691) (lf 1103509466014089296) (lf 1728691) (lf 1728691))) (node (node (lf 29139004497941) (lf 1026940568519524363) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322663) (lf 1026919679543509044) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275482) (lf 9150612004428334268512) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3514795) (lf 7453160227091591118868) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635348) (lf 1117004865827602456) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356228145) (lf 1026920779055136822) (lf 35738356228145) (lf 35738356228145)) (node (lf 57731139264581) (lf 1130525561656688652) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375413) (lf 1071950177184972842) (lf 3375413) (lf 3375413))) (node (node (lf 15369412773) (lf 8265105201110486532124) (lf 15369412773) (lf 15369412773)) (node (lf 14027399365) (lf 981890280339488832) (lf 14027399365) (lf 14027399365)) (node (lf 13355938164155175485482) (lf 1103503965503078436) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3514795))) (node (node (node (lf 106507) (lf 864791188308672523) (lf 106507) (lf 106507)) (node (lf 62126769446959) (lf 8633895980591412068404) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916691) (lf 8634085149367948017748) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 8191029983444245594120) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087519248516) (lf 1117021358502264843) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524279119897) (lf 837769593765707830) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853149) (lf 1117018060370149476) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 882786895388934164) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 123153758814232) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 900822188511789114) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1130488178931875862) (lf 1892455) (lf 1892455)) (lf 3473723)) (node (node (lf 11208532105) (lf 85770363600924) (lf 11208532105) (lf 11208532105)) (node (lf 99740291179273090748661770) (lf 1116998268758130752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 1103512761730449446) (lf 15906676909) (lf 15906676909)) (lf 3457387)))) (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 90068884478223274941366282) (lf 864785693971841068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 1008916276150272072) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913457) (lf 1130534360165761072) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 647215) (lf 963880277192015879) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 7896125296833490157620) (lf 12282388643) (lf 12282388643)) (node (lf 1827031) (lf 1026938370301657174) (lf 1827031) (lf 1827031)) (node (lf 2007261) (lf 693631312187310092) (lf 2007261) (lf 2007261))) (node (node (lf 31338296188949) (lf 1116991671687872536) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953559227) (lf 9150503894947532996662) (lf 12953559227) (lf 12953559227)) (node (lf 123160269373654) (lf 134699301666824) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522845) (lf 7453223280784909303834) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 8412526031313100505116) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 1035930177333149754) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 137999044509722) (lf 66527500755045) (lf 66527500755045)) (lf 3178833))) (node (node (node (lf 1409359877) (lf 900805692213133323) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279510458404) (lf 8486484153190006341676) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 9150539935839179931724) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1130531062570352702) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 981901273039798283) (lf 1812127763) (lf 1812127763)) (node (lf 1098981675319459988) (lf 8265123228703135580212) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101239497) (lf 1026940569324912730) (lf 15101239497) (lf 15101239497)) (node (lf 991297) (lf 882782497342423052) (lf 991297) (lf 991297))) (node (node (lf 120409073868947) (lf 1035933474257109016) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705591) (lf 8486484158687564480566) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 1103472078054785036) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 765703199876530214) (lf 3260715) (lf 3260715))) (node (node (lf 55528894341157) (lf 7896071240443822080028) (lf 55528894341157) (lf 55528894341157)) (node (lf 14362935490) (lf 954868682575216704) (lf 14362935490) (lf 14362935490)) (node (lf 15638257865) (lf 1130525562998865952) (lf 15638257865) (lf 15638257865)) (lf 3490135))) (node (node (node (lf 7231862348606289805445) (lf 1116987273641295883) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719403) (lf 9150638997438796218412) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 112158642667596) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007253) (lf 1130534363252768862) (lf 2007253) (lf 2007253))) (node (node (lf 83417800140907063963435012) (lf 1026943867054456843) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974220161174) (lf 1035926878798266420) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510733373595) (lf 1053965465624068192) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260681) (lf 720657307998093332) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397525) (lf 1053958868151468056) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592305) (lf 9150639002936354357302) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 1130494775867523092) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506485) (lf 936859778536783928) (lf 3506485) (lf 3506485))) (node (node (lf 1368103) (lf 8412697168098940895260) (lf 1368103) (lf 1368103)) (node (lf 1712329) (lf 9150593972437638709312) (lf 1712329) (lf 1712329)) (node (lf 131407411962027) (lf 1130534359360454692) (lf 131407411962027) (lf 131407411962027)) (lf 3457381))) (node (node (node (lf 1155085) (lf 1008906378532012043) (lf 1155085) (lf 1155085)) (node (lf 1369155863667154990) (lf 837768494254080052) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14698569923) (lf 1026937271729553492) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 5534689831825006821388) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517438318590189256710) (lf 136347898544139) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11511308769138242404376) (lf 8043645207327418089526) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 14832804045) (lf 126452293828710) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 7674728321559367811092) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 126451354222616) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 918836587021303866) (lf 14161584323) (lf 14161584323)) (node (lf 15638257891) (lf 1130494776001740822) (lf 15638257891) (lf 15638257891)) (lf 3211583)) (node (node (lf 15637733513) (lf 810742498443296812) (lf 15637733513) (lf 15637733513)) (node (lf 129207314784459) (lf 918844282663174216) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 138000118251562) (lf 62129856929895) (lf 62129856929895)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 102258473893899) (lf 548883) (lf 548883)) (node (lf 129205167022243) (lf 900814491930394668) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323589) (lf 1026930674659786824) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161841) (lf 138002265882680) (lf 7584161841) (lf 7584161841))) (node (node (lf 1450125) (lf 1053952271081603083) (lf 1450125) (lf 1450125)) (node (lf 6863008549520194945170) (lf 9150503893848021368884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761431) (lf 1035945570495938646) (lf 1761431) (lf 1761431)) (node (lf 1810621) (lf 7231844329804901122060) (lf 1810621) (lf 1810621))) (node (node (lf 10330428900450345582600) (lf 1026920777309929496) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953559221) (lf 8486457137089800208438) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 1103496267042521096) (lf 1843297) (lf 1843297)) (node (lf 3293473) (lf 792721499105919008) (lf 3293473) (lf 3293473))) (node (node (lf 11208532131) (lf 7084369465202851627036) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 1116994970223247418) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755017) (lf 1130525562596212762) (lf 66527500755017) (lf 66527500755017)) (lf 3293521))) (node (node (node (lf 2483134469) (lf 981870486713761803) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 981879285223211052) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 981896877409255500) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 1103509465208782916) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 1117009263874179083) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 981883683269722164) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159665344712) (lf 1035947769519194202) (lf 123159665344712) (lf 123159665344712)) (node (lf 3187075) (lf 7453340366678639755276) (lf 3187075) (lf 3187075))) (node (node (lf 981886983818403986) (lf 918844280247222296) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 96114251527134608588390430) (lf 8412724203990356328502) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772459235) (lf 1130496974353940492) (lf 15772459235) (lf 15772459235)) (node (lf 3506477) (lf 909818389160460326) (lf 3506477) (lf 3506477))) (node (node (lf 12148056227) (lf 900805695837372444) (lf 12148056227) (lf 12148056227)) (node (lf 15436792002) (lf 963875880890449984) (lf 15436792002) (lf 15436792002)) (node (lf 16712016073) (lf 1130500274499485732) (lf 16712016073) (lf 16712016073)) (lf 3473755))) (node (node (node (lf 1122313) (lf 900818886352863243) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 1116987274044571692) (lf 3154468903) (lf 3154468903)) (node (lf 123159329734856) (lf 963886876006727764) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121147495) (lf 7453115184498247565320) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 123153758814219) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 1116991671688364084) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675210) (lf 1117015861346893920) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195149) (lf 7231862348601457147924) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939732) (lf 117655261069336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691421873) (lf 1116992771602710582) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307766132933) (lf 134700106973204) (lf 130307766132933) (lf 130307766132933)) (lf 3424567)) (node (node (lf 10847144912193109417990) (lf 1008892085954936860) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490495625) (lf 9150611986836148224064) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234498218) (lf 137999849816102) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3408231))) (node (node (node (lf 9887797121270128132100) (lf 963872580610506763) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953460909) (lf 7896071253637961613364) (lf 12953460909) (lf 12953460909)) (node (lf 186922681647124) (lf 1053958869493825620) (lf 186922681647124) (lf 186922681647124)) (node (lf 2039929) (lf 6124985642184786214924) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145171) (lf 1026906483658555416) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629402) (lf 8633941017687197483062) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 1117021358905032810) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 720658407509721110) (lf 3293463) (lf 3293463))) (node (node (lf 53328528777241) (lf 1117021358502264856) (lf 53328528777241) (lf 53328528777241)) (node (lf 1859779) (lf 8265123232001670463546) (lf 1859779) (lf 1859779)) (node (lf 16577798375) (lf 137998776074262) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 15637815433) (lf 8486322023603420708908) (lf 15637815433) (lf 15637815433)) (node (lf 128657491853515) (lf 954873079682203720) (lf 128657491853515) (lf 128657491853515)) (node (lf 69826438324303) (lf 1130517867088445482) (lf 69826438324303) (lf 69826438324303)) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 119852807421963) (lf 1335429) (lf 1335429)) (node (lf 128655344107691) (lf 9150503889449974857772) (lf 128655344107691) (lf 128655344107691)) (node (lf 130305886822541) (lf 1035937873914544200) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 138003608223800) (lf 974931) (lf 974931))) (node (node (lf 1712265) (lf 963882476215304203) (lf 1712265) (lf 1712265)) (node (lf 1387139475112869908) (lf 8412670159695316156468) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 135804653068439) (lf 1117010363386036310) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523604031) (lf 747674507715854348) (lf 8523604031) (lf 8523604031))) (node (node (lf 50031738740763) (lf 864793387331960856) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 954863185017077814) (lf 12685058205) (lf 12685058205)) (node (lf 15101321377) (lf 1103512759717183496) (lf 15101321377) (lf 15101321377)) (node (lf 3211559) (lf 7453250307880231714852) (lf 3211559) (lf 3211559))) (node (node (lf 11476983971) (lf 8264961085922410414108) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 8043681241621995257920) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642313) (lf 1130494776672829472) (lf 66528037642313) (lf 66528037642313)) (lf 3424597))) (node (node (node (lf 10000343173) (lf 900814488306286603) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 1008900882987483180) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 8486529206778466173004) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056403) (lf 1130525565817438282) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 1026938369496236043) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 8486529193584326639668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354475966664) (lf 1117012562409291866) (lf 136354475966664) (lf 136354475966664)) (node (lf 3318163) (lf 8781559983183671934988) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 1117002666804314136) (lf 18143888236557) (lf 18143888236557)) (node (lf 12886466746) (lf 1008906380545622070) (lf 12886466746) (lf 12886466746)) (node (lf 15504007363) (lf 1130507969470382092) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 1071947978161717286) (lf 3244337) (lf 3244337))) (node (node (lf 12148121765) (lf 954848890426392604) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 8486484164185122619456) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630363545429098570) (lf 1103489671851704356) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3244383))) (node (node (node (lf 1188989885655097350) (lf 981883680853491723) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 7449468967) (lf 8043600170231632674868) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 8634058127770183745620) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 7231790284410349322248) (lf 8523800663) (lf 8523800663))) (node (node (lf 954848892909928580) (lf 126451354222603) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023607) (lf 7527109351664846848054) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 1053967664647323748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 792714902036152340) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 1117012562409111576) (lf 2214846491) (lf 2214846491)) (node (lf 106115624304800) (lf 864793391492759610) (lf 106115624304800) (lf 106115624304800)) (node (lf 9003074085041039229092) (lf 1103496267847827476) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309881)) (node (node (lf 15503646887) (lf 9150620974244193681436) (lf 15503646887) (lf 15503646887)) (node (lf 50032947060803) (lf 1035933475868033088) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906726117) (lf 1130517866820010022) (lf 15906726117) (lf 15906726117)) (lf 3342697))) (node (node (node (lf 13758734477) (lf 1053944574500093963) (lf 13758734477) (lf 13758734477)) (node (lf 3959857203) (lf 8633941016587685855284) (lf 3959857203) (lf 3959857203)) (node (lf 14295802005) (lf 8265123247394833252438) (lf 14295802005) (lf 14295802005)) (node (lf 136905708437736) (lf 7010429357724455305228) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14362787991) (lf 810742494416699416) (lf 14362787991) (lf 14362787991)) (node (lf 103916399583387) (lf 8633977046484216512566) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701911) (lf 1130485978969063432) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 999881586957025302) (lf 3195163) (lf 3195163))) (node (node (lf 10625756950164884652056) (lf 136347898544152) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 46734412161093) (lf 981886981804605498) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007335) (lf 1130517865746268182) (lf 15504007335) (lf 15504007335)) (lf 3162443)) (node (node (lf 127554490237064) (lf 7084387488397454164012) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535388921925) (lf 963880278936961096) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361574202983892762670) (lf 134701986021424) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 7379562415175108132908) (lf 58827831877675) (lf 58827831877675)) (node (lf 12248998395249496195084) (lf 9150566955237920948296) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040935654) (lf 1130525564072607792) (lf 16040935654) (lf 16040935654))) (node (node (lf 647179) (lf 105561572507659) (lf 647179) (lf 647179)) (node (lf 12148170915) (lf 9150485879449511854132) (lf 12148170915) (lf 12148170915)) (node (lf 1540295949585891350) (lf 1008923971792142422) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2056413) (lf 8559955859918876213260) (lf 2056413) (lf 2056413))) (node (node (lf 31338296188951) (lf 918833285130780696) (lf 31338296188951) (lf 31338296188951)) (node (lf 9224227824150620029098) (lf 8265060179407863906358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 105785658223678075989245982) (lf 1130494775062216712) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440925) (lf 7231844337501482516506) (lf 3440925) (lf 3440925))) (node (node (lf 123708011454621) (lf 774704905331245084) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 1026922978078392378) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394278) (lf 1130494776270176282) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457357))) (node (node (node (lf 106663500726404) (lf 810733698323546123) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055131661) (lf 954857687458938924) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 1117002667207360584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1666396739890462770) (lf 1130514569895690302) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1204243) (lf 1117004865827602443) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574692) (lf 8412679166894570913844) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101255881) (lf 8634085152666482901082) (lf 15101255881) (lf 15101255881)) (node (lf 1040449) (lf 792710503989641228) (lf 1040449) (lf 1040449))) (node (node (lf 102814874558611) (lf 918839882200645656) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244511) (lf 9150548930943806783542) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976714698912) (lf 1130485979237498892) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162411) (lf 8560081973902582349860) (lf 3162411) (lf 3162411))) (node (node (lf 8338730055520019054755) (lf 8043618171436002656284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503794371) (lf 918839885556187200) (lf 15503794371) (lf 15503794371)) (node (lf 15638257893) (lf 1130507970812559392) (lf 15638257893) (lf 15638257893)) (lf 3408215))) (node (node (node (lf 11074183301) (lf 1008900880973791243) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 1035922479812231212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716473473078771788) (lf 9150621000632472748108) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 9224480056518695862450) (lf 1130531063778312272) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46731190542357) (lf 1053962166686400519) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 8634112153373526245428) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224209946) (lf 1026943868799320160) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178761) (lf 693635710233821204) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305635340) (lf 981901273039798296) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356228129) (lf 8634112154473037873206) (lf 35738356228129) (lf 35738356228129)) (node (lf 57731139018789) (lf 1103509461450686476) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391797) (lf 1044931877552980016) (lf 3391797) (lf 3391797))) (node (node (lf 15369281669) (lf 963856089681149980) (lf 15369281669) (lf 15369281669)) (node (lf 1646789) (lf 8412724209487914467392) (lf 1646789) (lf 1646789)) (node (lf 131407546245291) (lf 1130525563267301412) (lf 131407546245291) (lf 131407546245291)) (lf 3375461))) (node (node (node (lf 221195) (lf 954863182198259723) (lf 221195) (lf 221195)) (node (lf 1369129474381430828) (lf 819754095744565300) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14698602707) (lf 1008922872280514644) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 720650710928326664) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 128651317035019) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 7379562420672666271798) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101305045) (lf 9150639029324633423974) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 936830091722686484) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 125351842578456) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8043699252721969889338) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 1130491477466808342) (lf 61029942616103) (lf 61029942616103)) (lf 3506491)) (node (node (lf 15637733541) (lf 1116978477951549468) (lf 15637733541) (lf 15637733541)) (node (lf 99740291233317385855918090) (lf 105561572900928) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 1130534359494672422) (lf 15906480301) (lf 15906480301)) (lf 3506539)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 90068884532267569981440010) (lf 864785694911365164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 8486529204579442917448) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211025) (lf 134702925594680) (lf 7584211025) (lf 7584211025))) (node (node (lf 9961593105864873558022) (lf 981894675969933323) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 12282388627) (lf 8265060178308352278580) (lf 12282388627) (lf 12282388627)) (node (lf 16577716439) (lf 1026938371241181270) (lf 16577716439) (lf 16577716439)) (node (lf 2007229) (lf 7231817308207136849932) (lf 2007229) (lf 2007229))) (node (node (lf 31337759285257) (lf 98964502642712) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107381) (lf 918834387998048310) (lf 12685107381) (lf 12685107381)) (node (lf 15034212570) (lf 137997836550152) (lf 15034212570) (lf 15034212570)) (node (lf 3178785) (lf 747682204297248794) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 810733702350274588) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 1053944574903140410) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 1130507970409906202) (lf 57731273498697) (lf 57731273498697)) (lf 3211601))) (node (node (node (lf 2483101701) (lf 918820090991050763) (lf 2483101701) (lf 2483101701)) (node (lf 1351106279510458380) (lf 8634058105779951190060) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 9150548943038434689100) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 1130534361105285182) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 1008922871206674443) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8634058110177997701172) (lf 1499191) (lf 1499191)) (node (lf 16711950549) (lf 1026940570264436826) (lf 16711950549) (lf 16711950549)) (node (lf 925793) (lf 909804095509299212) (lf 925793) (lf 925793))) (node (node (lf 102265051635858) (lf 1053947873035026456) (lf 102265051635858) (lf 102265051635858)) (node (lf 96111964126363120197550110) (lf 981884781841825846) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778806339) (lf 1130493675819008012) (lf 6778806339) (lf 6778806339)) (node (lf 3375405) (lf 792724797640802342) (lf 3375405) (lf 3375405))) (node (node (lf 55528894275589) (lf 8043645193033766928412) (lf 55528894275589) (lf 55528894275589)) (node (lf 15436677314) (lf 8043744292016778559552) (lf 15436677314) (lf 15436677314)) (node (lf 136904835899593) (lf 1130534359092019232) (lf 136904835899593) (lf 136904835899593)) (lf 3359067))) (node (node (node (lf 73735) (lf 94566456066055) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 1053936879261270060) (lf 3288719399) (lf 3288719399)) (node (lf 14027432137) (lf 1117004866230616140) (lf 14027432137) (lf 14027432137)) (node (lf 2007221) (lf 1103512766159634536) (lf 2007221) (lf 2007221))) (node (node (lf 117108525670547) (lf 1053965465221333003) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986125593821334) (lf 1053941276368257076) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245066955) (lf 1053965466563592288) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 7231844334202947633172) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397517) (lf 116555749425176) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592289) (lf 1053942376819408950) (lf 4362592289) (lf 4362592289)) (node (lf 1603338648727093284) (lf 1130496974890811412) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522869) (lf 1071984262045827128) (lf 3522869) (lf 3522869))) (node (node (lf 10846928735012479320070) (lf 8486484144393913319452) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638077641) (lf 1008911878103760960) (lf 15638077641) (lf 15638077641)) (node (lf 131407411765419) (lf 1130496976098770982) (lf 131407411765419) (lf 131407411765419)) (lf 3506533))) (node (node (node (lf 42334217805837) (lf 100063074762763) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369155863667154988) (lf 7379562419573154644020) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14698569875) (lf 1035944470044786772) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 5682263784414951669772) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546404981246148614) (lf 774704900767711256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 8265006136212335362102) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 1117019159881777254) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 8191237155624174780436) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 1117019159478976536) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 8486457139288823463994) (lf 15235326147) (lf 15235326147)) (node (lf 135805726957799) (lf 1130496975025029142) (lf 135805726957799) (lf 135805726957799)) (lf 3244351)) (node (node (lf 11879620745) (lf 6863008545114027376684) (lf 11879620745) (lf 11879620745)) (node (lf 129207314768067) (lf 9150503904843137646664) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574827) (lf 1130507971483648042) (lf 69826572574827) (lf 69826572574827)) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 112155286503435) (lf 548899) (lf 548899)) (node (lf 102266125508770) (lf 7822338316140471222316) (lf 102266125508770) (lf 102266125508770)) (node (lf 114912724033677) (lf 8634112164368642523208) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454063665) (lf 134704133701688) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1712269) (lf 109958679560203) (lf 1712269) (lf 1712269)) (node (lf 1482805) (lf 918833288486420532) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 1053959968065929302) (lf 14967038163) (lf 14967038163)) (node (lf 1126034063100707004) (lf 738667308461096972) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1269787) (lf 1053942375476805656) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 8634031089679745056822) (lf 12953559213) (lf 12953559213)) (node (lf 6510338129) (lf 1130517864806744072) (lf 6510338129) (lf 6510338129)) (node (lf 3326241) (lf 1044923081459957792) (lf 3326241) (lf 3326241))) (node (node (lf 11476967587) (lf 7527091322972686172188) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 102263038017594) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642341) (lf 1130531060154433562) (lf 66528037642341) (lf 66528037642341)) (lf 3342673))) (node (node (node (lf 4630618117) (lf 1008892084880637963) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 8412724198492798189612) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 8634085144969901506636) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 1103512763743715396) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 116556688949259) (lf 10403111059) (lf 10403111059)) (node (lf 65424767508503) (lf 8634085131775761973300) (lf 65424767508503) (lf 65424767508503)) (node (lf 136354475983060) (lf 1053962167089184858) (lf 136354475983060) (lf 136354475983060)) (node (lf 3195139) (lf 8560172032700990390284) (lf 3195139) (lf 3195139))) (node (node (lf 119859250946194) (lf 1008916274136809496) (lf 119859250946194) (lf 119859250946194)) (node (lf 106115691405495) (lf 8486511180285328752694) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789635) (lf 1130500272888872972) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 936839987327336486) (lf 3522861) (lf 3522861))) (node (node (lf 15369281699) (lf 918820093407363100) (lf 15369281699) (lf 15369281699)) (node (lf 1646665) (lf 963875881829974080) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 134701180715044) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490139))) (node (node (node (lf 1188963496369373188) (lf 918833285130780683) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4228243499) (lf 7379517383576880857140) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 9150548947436481200212) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 5534689829625983565832) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136348821) (lf 125351842578443) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813337) (lf 98964503134260) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675162) (lf 1035953266137808996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 747678905762365460) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939724) (lf 1008926169741606936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691421857) (lf 8043645209526441345082) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307766132901) (lf 137998641856532) (lf 130307766132901) (lf 130307766132901)) (lf 3178809)) (node (node (lf 88859811120685952352403462) (lf 1008892086894460956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638077641) (lf 1026926276613275712) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023324234301610) (lf 1130507971215212582) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457383))) (node (node (node (lf 9887797121271134789642) (lf 981886979388424199) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1581233) (lf 8043645206227906461748) (lf 1581233) (lf 1581233)) (node (lf 1531270608053633044) (lf 1117009263874408532) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147497) (lf 6272559594774731063308) (lf 8121147497) (lf 8121147497))) (node (node (lf 12215050386) (lf 85769423388696) (lf 12215050386) (lf 12215050386)) (node (lf 1414164371814563866) (lf 864791191529979958) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034775) (lf 136347898544240) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408153) (lf 7453205264187376533526) (lf 3408153) (lf 3408153))) (node (node (lf 53330676293661) (lf 128651317035032) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 8634058113476532584506) (lf 14161633475) (lf 14161633475)) (node (lf 15638257831) (lf 1130507970141470742) (lf 15638257831) (lf 15638257831)) (lf 3547567)) (node (node (lf 96768164659336) (lf 8633895976193365557292) (lf 96768164659336) (lf 96768164659336)) (node (lf 1053962173263995074) (lf 9150539933640156676168) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 69826438291535) (lf 1130525563669954602) (lf 69826438291535) (lf 69826438291535)) (lf 3473779)))) (node (node (node (node (lf 1597573) (lf 123151744958475) (lf 1597573) (lf 1597573)) (node (lf 1053944578930204834) (lf 918828890439909420) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854109071898132676) (lf 1053952271484534856) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 134705744511032) (lf 974899) (lf 974899))) (node (node (lf 1450145) (lf 981896874993221643) (lf 1450145) (lf 1450145)) (node (lf 11363446580124630417428) (lf 954862084565925940) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16577650839) (lf 117656200806486) (lf 16577650839) (lf 16577650839)) (node (lf 69826438225983) (lf 765688906225369100) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85231410240267290920763402) (lf 1053944574500093976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12684992669) (lf 8265105215404137693238) (lf 12684992669) (lf 12684992669)) (node (lf 123710025113761) (lf 1130534357481406472) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 8191120070829955956772) (lf 3227943) (lf 3227943))) (node (node (lf 12013854883) (lf 8412535038512355262492) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 900825486107148352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 1130496975696117792) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473749))) (node (node (node (lf 13221568645) (lf 918828887084204043) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 8634103141776224976940) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 1026932872743518284) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 1130531063375659082) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 117655261069323) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 8634103146174271488052) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 119855224062042) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 5903633724897170210836) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 109959619084312) (lf 15944730714125) (lf 15944730714125)) (node (lf 12886466742) (lf 8486529194683838267446) (lf 12886466742) (lf 12886466742)) (node (lf 15772442819) (lf 1130514566540247052) (lf 15772442819) (lf 15772442819)) (node (lf 3260721) (lf 792726996664057898) (lf 3260721) (lf 3260721))) (node (node (lf 11611185285) (lf 9150539909450900865052) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 8634058116775067467840) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545429098538) (lf 1130514568150859812) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3277151))) (node (node (node (lf 1122437) (lf 1026919677798285323) (lf 1122437) (lf 1122437)) (node (lf 7449600047) (lf 8264961099116549947444) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 981901274516242516) (lf 14430150867) (lf 14430150867)) (node (lf 8523800631) (lf 5903633718300100444168) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087519248530) (lf 126452293746699) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 66524279136281) (lf 8043618185729653817398) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305051) (lf 1053967665586847844) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 7231916391796985692180) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 119855223881752) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305052832) (lf 8265042167208377647162) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9003056068993060733092) (lf 1103509461987557396) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359035)) (node (node (lf 127005875298467) (lf 1053928082228723740) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 1053947873438023744) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726093) (lf 1130525563401519142) (lf 15906726093) (lf 15906726093)) (lf 3359083))) (node (node (node (lf 112711552966797) (lf 102262098051083) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 864790092018352180) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 981902374027870294) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 7231790286609372577804) (lf 2056427) (lf 2056427))) (node (node (lf 18143619768341) (lf 954857684640038936) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276715) (lf 900819988549009462) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909938767) (lf 1130488177992351752) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 1044917583901818902) (lf 3244315) (lf 3244315))) (node (node (lf 10625756967207516225564) (lf 6641602571436743295004) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 55530505183301) (lf 1008908578629353530) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577847527) (lf 1130525562327777302) (lf 16577847527) (lf 16577847527)) (lf 3195211)) (node (node (lf 127555161342088) (lf 8043618180232095678508) (lf 127555161342088) (lf 127555161342088)) (node (lf 44535388921869) (lf 963880279876485192) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040935654) (lf 138000520904752) (lf 16040935654) (lf 16040935654)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p28763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40a636a880b0e75409e341867f15ca27e41038b4aa04b40740475019a032023a811c7fd0de1408633f8be717be17cc5ed501f86a23f9a80ec6f120371ff437150198dca3dfc0754741811e184c373826b0d7b1af43a05017a02e36540b68d64a02f05940b48d7e8017094c340867f04ce3f9c39c800b00a21ad46b78727188a08342dd8d7aa02b019c0348d88a027362c0b28d70a02336240b28d6ea01f2024376500d80a200bc0828fe180ae023c7f086c68e031fb43804fcf8d121a0c0498fcea0171a0c33f9009833a0882803c02f00ad3e267c48266a00b09c419e5003849e014c341808f1fce1b8c1a186bb06761c7c15781cea0030594075414f829e213a7ffc35104cd3fc6404871a9fdb1a243418fce9fbf202c37e42758d121a14341867f1fd900e601c86890d0a1a0c33f833d04ea3f7c7f6c2471fd7092c0cb82209fbf00e4341833d04ea3f5634481ab81260d8a01ccff51bf600e40d58a2d1c1a089c0498d489fa31a0433f8c449f97023c37e880b0dc128d628e850e945b1a0c1ac833c940b1c3c0be41ab9b5e1a243418a2d035628147e74a2d9b5e388c0888d1f0d121a0c7e841ab9fea37ec7eb81ab0586379c12a819300a60abc6d78feb0d060cf41a181cf02f61c6c404870e94333f8438741ab9fae0abc6d78feb1c461a243418d8100a2041c19e834306c606ac07586ed0d6a1c3c0bd8a058272213c6cc813d012a3522427c6830d0204ca422c6b50d8e015a3abc0af01ed1bce37987ed0e410866075805704131bb440486c680731a0401c8a3504121a9c504420984123fd410c8dfa841300e47ea8a410d121a0c340863f0c660d0416781dd145a08241b181eb1462162c728420986863fd46fd86810d0600e44ff867f145e08244228fed00d20d647068fdf0142392a01cc0391f7d1c6631f8633059d1bbe40787f280733fd46fd803904ee0d0c7fa8dfb0d06281433f8a4f0412213c0348fed1c1a3f7c725868905d702841b140399f7e00e410cc3430d060d0415782c31bce014c0c98255039e1c6c35a873904ee099c70641b18d7606be371808e80731a0c01c833c8357029c0568fca80730d0c01c8e4d1b023fb47ea8a410d061a0433f863f0c660d041578e23059e076410c8dfb0362366405681af03560d9438c83f91c8106ae37786b90d6e1bb435a86d3015a01a402881ab005200640c88dcd008e010c6b18d49027e01c20d7c0510d0203cc0758481020e3fc428641ab8686014437686ef0d6a1ae43ab86b71432072c17581af1b9a06ac00c4a19868618fc14b8c4105d207940848d1e835f072c17581af1b991c666cc86830cfe0f841ee8a011432046c7d0898485d71a8417541b19c46014434486830d0218fc31581370036029c0588d630552040c0e580eb1b9a1bb414c86b50eae0ba201ccd8100a23fb47ea86890d061a0431f862b0a023f642608d99026e3fd400d8021014e02c46fd8d6306820abc0798e2305521bb40e586b51b9a1c640c88299007206c27fec6f50326073c7fdc6bd0e453f66340867f1fb11f8640687e09ff31c8c04786bd0dcd3fde34186811fd13fd6341867f04393fae341868102ba057c7f54fed8d063fb419e4ff38326073a7f6c6811fda36640b281691b0239347f7c4910a253fb63408fef1fda143c7264ff18a3a36ba7f7c6830d0204cc09b8187016e36bc0af8d809fdb1a0c340816d02d23fae6c08d991fd302dc09b4fe784ce3f960478fe38e723f8640486de9fbf1a0433f82670e721ad436f808f08563f627eec1f106c53f6e340867f08623f666228e409faf1a0c1a04fd59fa618cc31585b10cf93f4e7e68fc89fa3026c7e7c36306793f363508fc09f973f0c6cc4fc994aa3f1e3518a509f8b07146204fc38d061a0409b4fc18d52294a7dfc68306793ed67da875e9f7b067c0d086469f430c642788fa09f7701ec2144fb9823605123a3c80d0e8d3ede3278fb6890719842414fb785060aa23a8c80f0ea13ed640787449f67116c23a4fb181d20af23fac7f50c4d1e7638386f990061e72360c0e9098a1ec436087a709091b1636286f89f5f1e643d7c80f0f5d1b0e3d484c30d861eca7d6c7990f4b203c3d24fab853a290e3a686c50f4211d2520ca430d4629027d4c29d1f4f1c1c3a4c8030e913e9622e84c49f4713c403d818502ad3e860c1807b02ad3e7e3328f9d81d212127b3c63b0c5a3d9a7cdc3190d2d3e662ef84e307da107a7cbc45908e53e5600d802307393e4e0cc81971f093e467c28f8f832e086a11dc1970476085a7c6c49b092e03027c5c2a50166036a623c37107e131161b883f89883193c18a82a6987b30f4620858b0b2e311a620cc4b0b1a311261ecc41187e164461e4f898e363e1e404873886171a0c188830a9f0b1a0c185476b90121daa7c1c3170d2d3e061d7866d07593dfe3f686f29efb0ebc7bdc56d0aea191a7bcc30f050a0a9a0cdc1990336191a7bbc4e908491eee40487ba9eeb02bc06e4f7389d210a2507ca0f06222d727b8c67f0d062e4a291c5230d2d3dbe68984c11a313db61e28f6b86d20eba28fc51f0a1d07260e481bb004d3da6278831f0d2d18be31e862f1ecf0c647b2c4f10d2d3d8e0ce82168f9320343e44f6189d21a5a7afc3df09913d762c18f569eb702fc0984f5988c611940134f57833a07827aac4f708ba130a7a9c43b0781) (ReplayFast.packedGroup 6 0x1a04341906b1b1e3fdc6bb813701623564080906d009e015c36386c91012202c38d86eb1fe6375c0668d3d0452089c6dd81e31c0103363408683026a35640668139026504d63408683026941b63408683005600b469e8d59026b02c40a88134a0d71a0c8339069867a3f5602783431b1a3f541ac8d8302220ba43ae875b0f821fb4367872100ae3fcc0178d8703c636127eacd8b044e3f5469450679fee4154344862b0c7e18cc33f868306820aa416781dd159e180456390658be200e282bcff70c7e18cc33f868304c204741a09057059d418e13f832d05e941866c485bb1b213dbe7b78cfea0bf098482ec11d20b719fc301505984c2047433f86830682415e0ee8600a0ab02c47e14d2f9a5e35940ae8d669b67202439348c79b66231c69a50538d0219fc6228df2a0071a0c33f821d0442088c0c69002a0a3023c80d8ff2a09f1ff438f504d820203aa6d9c22b044e36ca825c7110d971ff436546bb80a61aea822c5bb1bb5410e082817aa0430144047901d01e54046407875e9fcb19fc5ec90210be22f8a697c15f02ca360a557c103122d231e1128d2e8fd719fc5a78b4b0be22d1a08ec11d001606c238cc2cf1fad1aee016805683631a0c31f8633059e0d0208ec00b0d0619fc3f5800b0d0219fc08e81b1188a376a35cc80b0da91ad67f28268836300e47fb811d0362231c80a871904a61a0433f8053188a3fb471e843502d2023c37186bb0e3e2abc7f9433b855e3fca0d8c6810cfe40d208ec8c71fee405438c800b00721a0433f85bb023a361c7f68d950362089c694833b196e33cc2808495192d0cee30990428363064c02982530d06083439387290d6a1ae439c871d1fe60abc19d834304cd047601c88c7001604742dd86810cfe41147f68dde823b00e446385bb08663fdc80a81b10e32094c33f80530326404408e86b50e72184413686a719e5047636f8727011e047410750118d0219fc80850479fda390a377c6270dde1f1a822c4c120831a6465d48c79fee40540d880390e32094c00586830d0219fc6e78d8900a631147f68df31bee10cc0b484c1011e1b7c37086e30d6a1ae435d87390efe1c7c46381cf055e0cec1a1826d206f17c42f68cba918f19fc3408c451be610cc00b83e90bda17cc65f41b19fee00e438c825300161a0433f8c451fda06c44638dcf1bee36246f984351fda37dc0b4806b00a6023c02986e30d761c7c0ea8aaf855e3f5a463c6830cfe1fae10e9037012209d20d8cfed1fee00e438c8253001606c43f585bb145e361c4638dde945f01a402981932026083438e88e190161ca2463c03900161c640d887eb0b7610cc101806904a61a2434286810cfe18ec31981690982231c6588a2f0b0e16ac12181bd19722abc0478fe70dc60b8c35d8dd50e3e404a3f5c0691fda19fc3408c451fee36446ed8e3d02d2064c21a9002836301a47f6867f0d0231147fb8253044e1fac30988e10361406e80d871e91c31a0433f85bb11c241040299045118d410621988e100d2410482386bb0e3e404c04b8ddca093061c1b150478dc6023c0b49043812e364a470cd45012e390a3f5cfed1fee094c82184330b7617e43f586bb0e3e23846ef805320252386340867f11c232dc80990458982361a821c0691fda19fc3408c451fee094c0d8cd911bb638f40299013086a06c2820c0691a6634a46a281b1202540fe0ae813d011e01cc81ec6df10121b4a81bc6830cfe087481b8274a07708ac1344b8d8d0619fc5c685ef17111afe04786bf0dd106c638f8169036140de341867f043a08f40fb502d831a0882809c19303a1404665d85f1196d3fb63408fee8e333f3c38c4e479f8628d601082208e331a0c1a0800b007228d47028dd104ea3fd46f4819304ba014c15781cf0e3e1aec3718d3700ca370c38c808e9b871a0433f8433188a380a38cc6810e323fdc6c5816902ba381c28f8da0946b374413a8ff51bd2064c12e8053055e073c38f86bb0dc634dc032842f011e1c647fb8d8b02d205747038da10e831a0451a400b80721a2434186811f9e09d4808800b067a0d0416181dd06c61d046b8901302da213c81d8e068e831a241b1834304b201a43a0822701423fb4309860d1afa391c0b281e71b26370c427813920593fb633f8a47207e292a3a0c68906c61a0433f8d3b1a4e05940b68d291a8a213c0a6851f1a46350c081861312da25ec2f98972801700e4808825900d23f3c13a8ff50d061a047f6833d06820d0c15782c303ba40dc0058d3b1a4e1d041128d2f03ca33e4818842f086a350c28f8d448e83349c028825900d21d040508d4280170d0c340800b085e10d405081890a1e390a81bc25900d21a0469b8dff1ae2014481e851f1c0a10bc04790370dc2342c35c81e503da1ca46da8e0b04520644305820d148e40fe2f98a52a07b35c46ff825900d2381c21a90370132342a81bc051005604247f0400b80d2089c00550119f9e09d47fa80391bd234d48088fed00ca094c3419037067a0d046f68343055e0b0c6b7800b206208ac68481e51b6540467e782751fea1a0c340833d06820b0c7f68d6f202205b44278df72077061c28750398de203aa81bc681085e10d46fa851f1bed40d66228d90a06702b480c503180a2042404786df0dc61ad435d86c70de240be02b800501d51d062178740a05b00d4815c07104ce)) (q (ReplayFast.packedGroup 6 0x19f46cb8a450b222932375c67f1b0e095451785650dd5245e0668fbf04090ade102867f0d0640145274205840a18ac31f863b0c661a1433f82b71b1e245c138887d123e0ca467982cb03c607ac0ee8d970aba33a42c58cde923f081415b8d8f122e09c443e863f0c66247c0ee82ca923f19fc3008fe51b31245e15b8d8f040a18ac31f863b0c661a1433f8a4f065a27dc52582cb03c607ac0ee8d970aba29142c58a3e90fb19fc43e8325065a2f8a43ec67f169e0ca457a475f8d4e1ac467942b79fee0814340863f0c6619fc34182cd056e09c452789f7065a04dc6bb8e11016235640818900856f18fc31982cd040a18ac31d86850cfe0adc57a8bdf17c60cb46bb8e11056a375c0f181eb0cfa15747168be10b2e2f4215bc63f0c660b34102867f056e0ca41928b4e856f18fc31982cd0c5619fc6bb82b713ee1d7c0f881c10cfa38b45a08b4d0b2e2d2a3afc67f1c221a24315863f054e29941708916856f3844344862b0c7e18cc33f82b505aa0b746eb81e303d60a9c83942058d1218ac31f86330cfe1a0c7b88a0104e22d647df82051fee0b34571832b1aee384415a82d51bae29ac0f182a6840b363c3af8d8c819b18fc319867f0d0603347b88205056e3fdc7eb82cf03ba2e3c5c486eb8c02419215bc20504463fd415b86830cfe033443e887b1b121bac6c382550326083c1a0872b055e1ff438f8ff28dd71a24315863f0c761a1433f868303c607ac6c282a70aba247c5354205856e0334375820494fb0cac57142059b1e19fc34182230d1218ac31f8d8d0ebe2d6410e8d8914fa41a41588d85054e361c114820514d641bc6944a7d8cfe088c3418d8f1b1a1d7c10e8d890c7e18cc5718abf03c60b2a3afcf710d1218ac31f86330cfe1a0c1958ae30596078c0f582a70cfa29ac1718b908dd73dc4344862b0c7e18cc33f86831fee0b34571827716b20cac6bb8e1105aa0b7415a8a6b1722375c15381e70cf90ade06682b70ebe1baa48fc1ad17051d7e11182991fee3dc4344863f0c6619fc341835b059a2d64571832b1c0237bc7088351044e34ec6d346eb819a0adc344867f0d06363c6c58d8d06b60d145ac42b784463fd4557867f0d063fdc82a90571ae2354c6ff8103123d033631f86330cfe0adc0668ff71fae0b3c0ee86eb0d0609dc19e42818d5233ca102c62b0c761a140d482250aba07ac6c540cd84463fd46c480cd044a08a46c580951a51033611182b71fea36241028d8d019a0a043af880f0e8a1a0c6c28a7d06820cf41618d8700a63fcc39187c10d9e2b1c1ac81ef1b0633fc0888fd500ae09f401682a0958f088c7fa8aaf9b12362c1138fcf1a5129f631f86330cfe1a0c1a082cf03ba078c375c60102390bde13e829a856f03345578d8f04460a6417b8dee819b2abc140876310061d54157827f158e3fdc7eb8d770dd6384415b907101991bae1578fd71fee35dc15a8e108577389c2198e2e853319fc341906a819b3fdc1578fd71aee0144111862b0c6619fc3418dd705760a646dd81e5032a079c0f18d11043e19f4700906d021237bc11380571a7a1b2409a880b1ab21bac05480cd05aa0b645f042999f8618fc344862b03520a9c1578fd7044618cc33f8683004202c410f8d591bde0a641128a7d1c020b740f590738cfa2b42838c2af1fae088c344867f0d06384415a835d06b6375c0f1814f043a36ec69e82291bdd34ee0a78d3c958f0abc55786830682363a557c2230cfe1a0c5638aaf055e34ec6c4821f004206746c382b901ee359269dc67f04461a0c7fb8d3b20d7087c0108fc29a7735bc1598dec955f2b1c19182230d0218fc319867f0d0634ec7fb82cd026e08740588d6f1bda2abc6a75067831a087a140c28106462b1c17c827f04fa34ec7fb86890c561a0431f86330cfe1a0c1668a65055202c409b4d3b844619fc341821d1b112b1e1918d3b20ce41ac1948abf044618ac31f86330cfe3634563907103c607c4165867d169a0b9448b5071957e1a24315863f0c6619fc1ad8af5059607740f38bd90cfa365c5f0859117bd2b1e344862b0c7e18cc33f8ac706b629f457a81c505962f440ee81e717b219f46cb90278b1a2f82563c62b0c7e18cc33f81e303e20b2c33e8d9714ca2d340e290270b2e2d0255fc6890c5618fc31d86330d0a19fc6c282250452362c69482a720e20b2c0ee81eb0cfa365c2ae906f157e2b1c2c68ad0a0df1a2433f81ad20de2f42838c6890cfe2bd4837c09306b941ae191867f169e41ac6c282251b161a24315863f0c7618cc342867f05960a9c0f58ad30aba06b466f506b86461a2431f86330cfe0b2c6c681e31b160d6c1a28be2a0cf34ec33f832d064a2f8c833906986461a241ad8d8d03c60ac46c350678c5618fc31d86850cfe36146208ad3035a337c2ae85b11b1a0b6467a4d3b864618fc33f9067065a0c945f1906918822b4c344867f06ba053c4bb82d71a7608a46dc50698cfe1a24315863306b607c4679867d0d5233d2833c32305ef3fdc17b82230c7e18cc16686a3204d0bde31f86330cfe0b345a742818d1218ac31f867f05ea0bdc140827f04fa08148338ad305520a9c82a86831b1e41ac8348cfea0d71a2434181ef1b16089c19e81ab1a51419e835906f20ce33fc0488d290452089c6c281ef1b1541be688906f012234f2837c229044e36ec0f78e00a0d7) (ReplayFast.packedGroup 6 0x1a0c8058ff51bbe08841a0833d044609740c682af0686073c391871b0f8220243738739011e099c0ae8e07145a36b200cd05b0666393400c900b20f637da00cd05b06663934219806702ce013c12f808f0dc2202c3948ddf003237dc2dd82f10326083a00cc33320b63934219806702ce013c12f808f0032381c308825f011e1b7c404909680331b8440586b70dbe2024369833300ce013c33f8683046e08741108d4504460634015834f00e20f7408c8018866719fc3408c45066538be01c8e2e869f00ac03a4333869e416c2608e411b0a05a4033804f0d06426c6f9825920ea389c1a082af011e1b8c37287fd0fda1bc438f877121320cca83ac0a320e9426684c800aa137416c2608e411b0a05a40338d28869f130482d8e411b0a05a4033804f0d0634a46f98259011e1b8c37287fd0fda1bc438f877106660d3c713834100160abc84cc2c3145a423483c8da8869f38ec720868305e21a7c1a7809f1c06184c5cb434f9c761a1c34185271b5214645c0433384b21a0c6ed83331c4e0d041579098866709640b482f10d3e0d3c1998da9013e0d347014d29809e19fc341900b0442376c012818d032e09746df808f005e1b7c7fc88090aca34a284cc04f1fe51cae365872aa12f1ce41a6826ca0eb380c6f983230d121a1434180a1012e36a41af8d3f9a7e091c1139074a12b1a24342867f0d0608741108197012e092a849c5651ff141068208e26a123360471780ad05e20492847cd771af600541f44fcf8d3e3f3a374c6e9011d41ee178867f0d0641ea846cd7f098235ea845ce4d09823f621f0d08b04ae09641f08e2ea117402c6f783e11f85422682984331bf542167e19084a10f17bc5bc50859bde09647175083811e1b7c40486c700b54206027810501d9418606690611b310fa62dd83e8a0ff1a0434f84c113a53f0e12b8fc2a0fb1b2c3c8507b8b761a6c5c943e18cfe3f5200ac25705e2005400b812507c2083a81cc105015a1ff481c4a3f820a28fa83cc10514d541de36f808ea0eb0d2c17889fca0e73f6c1288dee9fc73f8c136507185e22dd2837cc451c4d41ae835825d04be375a835cde704b638ba834cc451c7941961a58bc49a531b1c694434f8d3e0bc41a78332a0b316ec5bb4ff99ff20742820c5bb2081415e215808e97c31a0433f843317c134a61d783b700b527de03889f70e450c9634086831a520c941958b7ca07b1a043418aed178a0cb45ab5007809e401a817c2f1065d40b6365873ca04f146c714501b86d20eb202ec04f00b93f96082824f043137366fd8af51b99211602788449fb7095c1268e009faf1acc0be4fd58b06181a7e7c5bb1c7904d6015802d1a6604d46a64fc384be37ea7c3c34b04d93dc671382b31c29366e28c84488433013c6cb87c10e46073c00980070431365e02786cf0dea40ba6c2c4351fb534ee80d81d49a531a043418b3306522b7a5f0cc451b512f666cf8af51b3528660478a190301211642286de90fb21f45ac4b919722366257ac19715e92f4624880f897230bc46fd42378cfe1a0c11b821c971340f40474b838dc2023a5a0cde905e2380257ac67f0d0608d410f4ac7a09605ea55fc6a119c52abe027807100b229f636586d694d702b40754a6588ba13dc2624a4580d2082a406cfc30162056a3b0c80d0ec128fe027815f02f603ac517d0230e21282e3cb87750db927de3e086da93d71a8c5f146bf8d7e1e5a48fc7ed0dc91ec640687b092031b9c047479b9b1e3fdc6bb4275945a09d239dcd751fee3632193c80d0f350ade13e829c840b09f417a40cd819a081415b83271fee24046bb873b1b4e057c0288e010d0219fc34181370042008c4f58def20b638bc48f843307f2389a48fc24d00d2247a4f5c67f0d06088248fd01f1c211cee480873b1fee1a0433f8683026e053c01080b104421a24315863f0c661a1433f824714160b3470882a913ee0b544f5473b9c021a24340867f0d060d0c1af81370266053c01080b1027234f46ac8065006601c436a880b0e76099c1268917844237ba480cff70d12245c480863f0c660b3248bc63f0c660b3443ec3430cfe1a0c43e8a7d1ee124061ad85f68e4f1c9c7c382668bef19fc34185f691033fb46ca46eb8c262e3a193c2b7040a033437583271b0d1bae6c786890cfe1a0c80586eb03ba22045008a4f06520d6c50548819b16363c344862b0c661a1433f824303ce07046c6835b0cfa365c1a28bd1204e2f62375cd8b1b1e1a2433f86831b1a0d6c1a285f790fa2d62193c205056e1a240e6835b040a362c15b8d8f0cfe1a0c1938b59068a3632193c5f71b060adc6c382051b16363c066887d055e014c128867f0dd60ca419386010e461f04373888111ce023a440c67f0c0602846cc842f1b251806029867f0d061802375c0530cfe1a0c133873d0ffa1c7c300cff3039e40b46c445f7856e361c02982051b16363c12880cd0cfe1a0c0b0834b16b222045f182671fce0cb439e87fd0e3e075482d85f71b310ade10280cd056e417c6c542b78d1218fc31986850cfe1a0c7fb8fd720aa3f0c19e8021059e0d8c110814f20b2091c4808d711aa6040c6ff4205819a18fc319867f0d06081415b86eb1fee3f5c19e82cf04e20774525860120ca2912375c0cd040a1a0c1a080cd056e081431586330cfe245c1388ff51496362437581eb03ba))) (q (q (ReplayFast.packedGroup 6 0x416c8358067009e023c36f88090d8e1b9c7ec8de70012016c1db83bb1c720da41d68481092a00646c0400980ce013c04786e110161dfc37e800b00520024002800700560f8c0908b911a920fec09c8223010135de340867f1c5e37bc3098c451b492e46033804f011e1b8c3fe871f00163f9c0e782af064900567ec8dfb172200546bb8b79087a0f8a6e6c6810c261a7c65f46e78072416c00586810cfe38047068c451c061c8c703869f215e059c033804f04be023c37387c10fde1b943f687bf0dc2202c3bf86df10121b1c005869f0a0a17ec220843f1b990f860b3816507c136ae3098b929b4b389c2dd8cb69aef002c033804f216d2e4e340867f197e32dc2f98cb2823338047e78e0c80730464805803906ca416c6c28d771c5e10cc0518b929aef36146d24b938d02390c71d90990a1d0d96217842b20b63f6201cc11906ca00e40b390a3145a2e4c6f8403986ca04648058067009e1a0c6bb8a2d06820abc161905b00723fbc12c808f0dc61ff437880a3009e36ac83c8d7c9aef0d9408c900b0016416c8298ded1fde1a043418d769fdf028c6fa4fcf8d021a0c178869f16f935de1788b7d0d3e424a535c6af197d0d9608c868106ca059c0b290a3145a0f866f88fef1aed0d9608c900b0d021a0c1f08a2d06820abc1618a6b20b600e438d8067009e37dc1b28259204929ae1f081190d060d0416182af067a0d0c5168323201619fc53590b287c304641f0905b1bda1c8c7154deda016369600587231aeb1a0433f86831bee393462282f120b238f21f0c067009e04641f0808f2016002c340867f20b635d46f78e2f188a41026bac09f0dca1fb43df84f50232402c00586810d0641c434f8b7d0a0a0bc428c8d9e86cb013c1b28dac94d7019c0278ded04b2023c36f86e310121ff438786f11aea29ac08481051b4937b60278ded1b3e35bc81c8710945f28bc0c04d759ace41fc6ba4df182ce05a47154365a0f235fa08cc63f0c661a0c1b28341059e04645eccbd920b63614051904697b342a46f8411982323f3c1b286830c6618fc1a082cf145a1a045ec8fef21612f661b2811920b600e40338bd90146386208cc365145a002c34386810cfe10dc8548527023236746ef85191956329c3018ca90bde00e208cca2d21620c8c33f81192167180c7174bd98d060d04157804f04ba023c36f86e310121ff4363871f17b20f76027811100ae001c0e7411984ba019c027808f0dc61ff438f8bd9086e1a0c1a082af145a1a1c29390b307ba04646fb4bd98d060d041578a2d009e073c7f9818f17b142ce033804f04ba002c340867f0a3232ac65385f31a7734ec04750b182d205746d6509d84aa3fca6f6cd9f1bda41fe28c8111030134a662282ba86cb0d946949053814638a2694c6811a521c6c340867f20b63614726843320d134a63918d289f9f028c6ee4d2986ca416c00586810cfe1a0c62290931a520bc45bb8fcf16f934a633f8681188a059c033909d20fe34a4829509d8146390a83fc1170d121a1c0518095013e42746d58157027a41fa849c0a31c9541d6405877e86cb1c8c1b24dcda0ea0f8a1b2c00b00ce013c340867f1be237347158dd702d23114713905b20d638bc04786df0dc2202440586c70efe42e41b2801720ea0edc8494df18d0219fc216842b20d137360b3800b00ce013c82d906b011e1b943f687bf1b9a377c6f3869f0a0a146404f8d9c9b9b19fc3408c4500ce059c027808f0dc2202c3bf800b0d0637c48588dcd05e22df4859816700ce002c370880b0dfa0bc409280a7212242d624a80f89b9b1b943f687bf0dc2202c3bf81670016019c85a8dcca1630edc0338167009e0d9400b9093a1260eba6f8c6e110161bf436f88090d8e059c0058067009e42c46f882f1216f0494002805aa1670fa485b4df18cfe1a0462286e50fda1efc370880b0efe059c00580671b9a42cc34f8505181237c469483e3087e32fa6f8d05307c60f1c1fe8df0a15f42bc65d50bb809e023c36f88090d8e016c0038ff8a1730fa41f18def07fe08dc69e50b78d3e38f285ac4370d0e1a0434290b30d3e141421d83e3186a414c11b8424a16738f46fb83e3046e0ffc6a245078d3e141a858c6df10121b1c83a50af8bda32fa838c4370d0e149c00586810d0639346d78dcd0a3241c2856c63f0c660b2c07e50ab8d02405a854c6810a2618fc31986830682429e24882cea03b023c80e80eca14b1a04714851f1b4d428e08b868302ba34bc6d390a185860d025c9c6810a3e28b47144b8d8d0219fc1fc4b8b8cfe1a0c5c985f10d062e345c5509f8d02368428f8e04a13b350c11b8df4a13737ec11b8d48a1331a0433f83f906d60fd434280a3012a3dca84bc34b16b100660b38067003141d6027800900b541460c68ff880171c8c005503384be019c0b386811b9e3fb46b78513015a0ae42409020a02f146c2874dcd8dc61ff438f8dfb2016379c191906b009e19fc3418dcd031e08840e78021055e0ae407b8d808e471a0438dc48d0a251ade15c82188667094412d8dd0803302b415c902080171a0433f8c4520b60ccc7268e3d0866019c08b804f0d06006471581191bee096435b8ddf00160d045168e1d055e0b0c6d68111202e40cc84646b7a0b60ccc72681191bee096408e83dd80ce013c3418a2d068236b4157815d20a10466033804f0cfe) (ReplayFast.packedGroup 6 0x341467c825b006a0ffc35dcb8900e90fa6260908d0572377a1eec1f50b0d00560048015026b026c67f4015826a0f74391809b0c7e18cc16980090d021a0c6838cfd1a223dbc00a43dd8012026c684433b8a32329a09ac495215900e616580f6802f376c1588e1480131a0c01c813500120d04161833b145a005c697400980120cee82e8038801304d401c80090c7e18cc3418a2d06820b3c7fb8d8302c6220209acfd100721a0c19e8689026a213c00b81b183060d8a09ac1352016416c6944135807218fc3198683026a0d040d88ff7059d06c60048d8704ba416c6cc4135826a3fdc0d88038826b04d40048d8b1b22361c19d8431085636548558d92867700246c8806b0072013c341808f20061b8c6c487fd0e3e0cec1a0413580720024027863f0c661a0c5168341055e0b3c0738ff70e7636446c38d8300d604d45ec808e826b1b7c37188090ffa1b1c38f83dc80731a0433f803920de002401c80cd026a375c1b2d00b1bde16ec82d8e2e864b013c7f0413580d6002401c879b1b1e1a04341813701623564080884f027241b435d86c910161b5409a816d02be38ac6d390a5029e34f41ff8072826b35d401c8e0100121e6c6c786810d0604dc0588d5902021aec36388090dda1b7c127806b014e013c04780ed086212042898e2a8233184c22240398cfe1a046228009019a416c01c900b1a523fdc5bb905b0072402c69486810d0604dc0588ff71f86013c08c8d7b1ab637cc016810100d221140478d850e3638f208cd05b0072402c69486810d0604dc0588ff71f86013c0358119011e10c4219871b1c99046600480cd20161bf402786df10121b1c09a85bb0232353a09ac6df10121b1c02781191ac500e6004868100721c6c00540399aea416c83586e70d021a0c09b80b11fee36bc82d906b1aea1b9c7fb863f0c660b4c51a8039086210cc21583651c9500e614c806b0d021a0c09b80b1014e3fdc027808f0dbe1b8c40487fd0d8e1bc45f083e9064a04d46b680391a990c96035804f011e1b8c3fe871f0dbe202439c86d30446002406682691fce17b41928ff903aa0f7c003818f057201d46b5823d1a4d0fa60278d711aa60fa46e84a358d021a0c09b80b1014e3fdc6bf8da48dcf00246cc8d291b1636446c3806b08661b9c0b5800b1fda3592373c009019a013c33f8683011e1b8c3fe871f146a359415c8d3b039e17b40c686e6946b19fc3418a3521691bf637e8d809b87380c6f485bb1c1936be6ed8d7b1ab60ae408082189b573f6c8398de89aeb1a0433f8c4520b6005c6ba4da5809e36046fd8de702d60ae47fe8be09aff1a0434181370162029c7fb8009019a013c03584330b76373c6a78d6f02020ae480c4d778dca023a6bac67f0d0634a4139821c802f1a2434386810d06005a694c00920c12f860278d811ac60fa46f34b7782d636046bd86fd8b7635ba1f4c2b92099005e42781370162005a08cc02d0073040402b4017812a027c0ad400b82d605bc6bf8ff71b29002601c905d002e00e400586890d0219fc34183e920b6361408c80090dfa0bc45bb8b7d0bea393428f835f1b5e1dfe1a58b568dfb005c82d86810cfe34a2283c35b064a40f21f4c0170072002c34486810c7e18cc33f905b1b0a046400483650866422480583e10a3e0d7c5f08c451fda0b4c713834b20790f86340867f20d10d9634090171c99002600b80090d0219fc7258433188a38ea08ccdc31c19005e01c905d0232002401c800b00ce013c340867f07c20d948059073011e1b8440586fd0e521dfc82d85071aea38a47178c451c4e16ec1f48017041a089c04b8d3c9aeb41cc1f0806705e204946bb8013015a082c1138fd11b4a423c7e78fed1ae9369604b8d489aef1a0c3408b7d0cfe2ddc8438e4a8a0f416c00483e100ce013c08c803906ca402c839808f0dca1fb43df800b0d0237ec6f78df50a0e144c6ba869f172237e43068cbe97230f3c2bb83b28a0f37ec0058481091a141c6ba436580120f8408c800b00ce013c340867f20b641ac04786df0dc21b8c404880b0ffa1ce437e877f0e3e0d945c88e291bae38bc6228e2720260fa42b283671eda38925c8c00b20d61a0433f868305e22ddc7e88b91208a379a5c8c00907c2019c00582f1024a029c341868116fa013c7f99013055e369407b909086cb002401c83651c5242546f74365801200e41b28dcf212a37721b2c00907c2019c027905b20d604640058b9106ca35da6d2c6810cfe1a0c2f985f11b4a2dda6bbd05b023200e400586890d0237ec8198d750d3e02841af90651b3d2e46340867f1bea392c5c88565206e2e4a5c8c08f0dbe202439c867f0d0634ec7fc82af031a0c9410f822304cd0d9608c867f0d060d92373c21f04461ad21b2c22106ca08721f0c16702ba42946f84365831a088c5c841198072417400480391c0a416c00587231c0e046484a8de880130d94004401585e20ae456f40098072416c08e905b00161a043738009201635dc00a8dcd0e3635d200ad05b0012402c8428067009e002c3738d7702ce023c370880b0efe1ca437e86df10121b1c08b86810d060052004c68107c2416c83586e70016019c027867f0d0600247178dd71aee184c6d585650d6a3fe411190668013416c8358067009e023c36f88090e721b9c00586810d0600243098cbf16f23696194826c8013)) (q (ReplayFast.packedGroup 6 0x5601c81710016402c344862b0c7e18cc342801506660bc409a81ed03ca19f41ad8243069a0aec82d83dd1fda0b3411b834887bb19fc3418e0b1b86383484f860b171d0d363418e031c2a0f746df42bb8c7e1a2431582a705e21a04341834d07c213044ff82bb044a36e21f0c6831c3a371c1eec345044a27f21a6ce071bfe130415d4135802a00e4005900b20b604d21a4c6831c4636041a282b315b504d60048d0b1a261a0468f873b0a3e04d2199c00b201600e400480991a110aee340868316ae2dec1718a688073002c80580150072389c6f782b1a0b638bc2dd8e2f201637bc70080091a221a24342867f03da07947168dbb048618341128a4a82f332ac3538bb880731a2400a835f0016402c00480391a2636a404883dc82ef079412140398d12002c00a835f0072027482d800b002a1a241af803902f202440bb4179885610cc72541778016402c00a868906be416c15882f10d0e1a04342867f0d0610940bb887710f60f7c43841778d121a14005900b002a0d7c01c81e5048618ac31981ed0cfa416c15882f102ce36ac80a82bb02ee07740bc82370dce1ca215dc63b0c561a142ae8687084a0f840bb85bb17150ac66f48dfb1b3e37d41a586130d362f9a0bbc08f0dbe202436981771b4236d469b813d006a08a40384177918e1ad201cd00b0012342c82d8506802b002c00480170016002400a905b001607a480580091a3e41ec684401783d2344200ac1e91a25002e15d87410576005c6c8806b002a36546c58d871b1e18fc319800b0e360b2c6c68177068a0ac457c84f90a4a2bba005cd951b1e002c6c380530666364c1f486e30ffa1c7c6c380391b1d0aee00b8d8700a6364403580151b1e0ccc6c580cd0cfe1a0c6c181610696416c8308d990866023c36f88090e723f9c7c382230bda414410f40399b1a0ac43004017802e00e400480991a2100e600b8dd7002a3804127805300ce1a046d3815d20b638bc15d808f0dbe202439c83491c220d44136861300710d266d3815d00ce38046eb8053049e0aec04786df10121ce4717868906be389c0048d110d0219fc71584c1069207cc6dd8e11031e0d447fc826d0bda2efa1a4ce2f1c0218ec31985871c5a18345c94039a04e143a00bd05b002a1a0401c80170a3e18fc319871b0dd60d24165834d0ee2184c2fb8ddc8ee31a0c5ad8be7065a2bda2fbc5f70c2617bc70c82b115f10d2638d863f0c6637441658dff05620d243bf42378cfe1a0c17882368e531a0c6fa8d431c320bc4113834513f91bae00480991a3d082e04786131fc504d6004867f0d06342468b82f10b761baa00bd05b002a18fc3198729026a380c7208e3d0d3e0b2c70a8017068a2be209ac72920b6005431f86330ee204d41058ddf059638741a282b10efd1cee0048d091ede3f3c68c4729802a1c6e344835a82f319fc3418dc3168221f201cc01520b6002401c8d130e36380c6d4834b1c821a241af867f0d0637cc1788b5916ba17bc5ad4039802a416c01c872902f21cec376477f8d362be239dc33300121cec0488d068e771cec048843300121a04289848100323fb467e473b8012024468f41798d1200541af905b02f2024439d47718416393239dc0090d02347c6808f6f1a320d2c34f8bc482f31a241af868702ae1dc41a581790e76014c442869f1bbd1dc61058dac82f30d2c39d843302f2351409e869b13611cee3408e4d1a92130409e89ae8e530024685871b81221bb20e8c05303a11bb634486850cfe1a0c7f5821c82f30ccc0b380670d02130434f8bc512be05e4282808f123e1efa373c6171ca1141e004867f0d06347c6848d010b760bc484b43e9885a023a1eecdf31c061a2434286831a7d04d61058e06807300e434090170d1200541af809d00121a043418d091a1634047b782f10efd00e600a8135013200e2105c4c102ef1a2431f86330596141a01cc015026a0244344801506be1a1c340863f0c661a14212815702ee144c24882d3007105de3448685048e1a1c34086830a4e082c17883dd0982269c5b38b7516ae27fc03781771a55082e34385271bd234d46cf8df71bea0ffc1a58519174504d6199816700ce00246838d171a12342c029842b05e2064c04786e10dca202c3f687290ee2082c1138cf901260bc40b380090d02340409a834b0a2640bc15c849119f90f867258d491ca20ffc61e42378b7621f201cc6890d0e1a14341842502ae0f84178803907d20ae46ee8d9d046e34ca1f4c6831ace35f411b8d2687c337d46cf8dcf1a6a35bc1ff813d0572265a1eec6831a8a36b47218237827a0ffc4d241358d0e149c00486810d063dbc68c8d171a0214645ba40398d0219fc3418ae315be0f7c56e4015801204d400480150136344200ac06720b61a0c00a867f043a088c11b8af5040618fc31981670e46028c373803905a60f740fa83e91c7e376c7208e3b07c2182c2b3869f19d90fa63428687084a1bb439d871b07d20ae45c98ddd0c16378a38dc71b0fd617cc2f68b528e77379c15c873a87bb18ec31983dc8e771a04725909b21160ffc58246e780121b9c6894039802a1a0c33f803904411b9e0048d1f0866341c02986e68e371a0433f8b2d168e0f7c58446fd8d5232fa376c6850d0e10943408683211a35f469383ff16ce30d41968b048073008431f863300711b9e0048d071a2e) (ReplayFast.packedGroup 6 0x17025f0c5350ba52f660c3835c977f138c1f684d4977313945d1c12b09ad2e4e27c84c69717019c0358ae308b62dee3d986f908e92dde29c8537004d2dd6188869696cf035c1554b5b86761d925acc0cb02912d5e39b8230968314d42ae4b2d84fa0be2584c06b00ca2bd2582c06b00d22bba57cc27106b52bd621f840895df14b42e14ae388b6132256fc30306812b7627184da95b70da41e383ac958f0fd41fc836b1ee527fe24b89ff09a206142854aaf84a20d2c1974a7d80620ef402d4a698a76174a51ac4eb02b528b605b80f6940b179c21349ff89a23d6a4fec6050a76180a4fbc2b301d527c623384df0a1213524f7c037080601d2401c5dd100526c6017805a869b15041a6457f8af215fc323437589de1a5a1b9c37506e6191a4d7c3cd0765269e1e683ac934b1ecc2614997867608b248fc34706c9245e14182a6918f0f241d74885885a1dd2440c02b0776100c02c8a7d00e521f62ef85d890f7403c50248778a6a156a438c02b00ad219625f8124908b037407280b3054d203e24a80f900460eb2405c2b50c55202612785670c1a17e2401c5350bb11ff6825817c8ff712341d647f984fa0bca3fbc40300e51fd615783388fe73f5c0bd47f18aca1f923f7c6490d2d1fb63ba8a048fd7176429a854103951f961b483b48fbf0bbc1a0411f85de047a3eec4ed0d2d1f6e0cd81ca8fb31b2c02d47d78daa1d123e9c5e104850916171890a8483091434982408f9b0da41e483a08ebb1d7437047cb85de0d0c19c47c58d9601723d6c36907410f76113824d00d21eb400383dc8f8709a435882668f8302bc85a472b8412015a1b7c72b00b50db61b7836d0c8d1efe0b487748f6f015c104862a85a31d443a242c9859218e416843dd849a0f723d6c06520551aee03286ba8f53014c7fc47a180a634ea3cdc15f20191e5e2168d9a8f1309447c3401984b600623c3c065155d1e060af90808eff057c7f2434f80ca0d3a02dc04f00b5015e027805680b3013c02c411f80ce047a0e7c053039d01d60328074841b01a4106412180ce0482092c067024901c6032807087cb01ac1f241d380a6074a0ebc05303ad075602981d481e7014407940ed80a203b2077c05101dd03c602880f081d7014407543e380d60f8a1f3c06b07cd01ce032807280ef019403b420f80d2083a091c06702451df640187f48ef7200c3d4475590061d523bcc8030f951dde3fe87d88eb31ff43ac4775901241da3b9c8090ef91da63bb87688e9f1ddc3a747378eee1cda386c7770e191dc63e287b68ebb1f143d6475b8f8a1e823a0c7c50f111cee3e2877a8e171f1438547398fe21f92399c7f10fad1ca63f887868e4f1fc43bc47238fe21f3236ac80f0da91c7e40787de8e37203c3e947198eea1f72389c7750f851bee3ba87968de31f043f746ed8f821f6a375c7c10eb91b9e3f687be8dcb1fb43ad46e38fda1c4a313c7fb0c4d1b863fc86268dbf1fdc31346d58fe6189a1b2c04f06c919f6029909c8c5702b402890008c03011c7c5455d8c961572155c64f0555175633f85d486131a0c18444d78d02135a2ecc67f0bb1136634084d889b71a0426d44d58d0213522adc64b0ab5158e32585628abf192c2af45618c96158223fc64d08fd175e33f85d68bb719fc2ed45d38cfe174a154c64f05510ab632782ac854f193c15345f78c9219f2183c683060d137634084dc802b0f6c00a45f58c9e3de228fc371075900260048d128a0f002468743e98012342a1f0c0091a110f76393820c86cb2b1c02b434d8a7e009a1a4c5df0d2d0d163a5833b8fe21cca199c5e30d2d0aee128834b04cd0ac63578180846f15941d9418b8a4a062a0bbc48d0a21053e3e08772826b042410c408f856a086200ac00b0c7e18cc00a8ff70e31005604d801480731dd43c040158d06002c19e801504e23fd200ac0150e46002c0048a2d1ede028c0048d191a021a1c340867f1a2e149c19d401790121bea00ac009002d002e00486890c7e18cc34286830016045c7fb801506b60b3406680391a26389c7018e151af63dc41a28adb011e402c6f9820702ee04d2047c63f0c66002c7fb82cd002a1a241ad8683007235ec7b88e031c4e38541a28adb00a2094408b80cd1bb608dc6d4814f011e1bb46f94237807200547018ddb0d120d6c31f863300163fdc1668d7b1ee2389c70a834515f21a0c56d886502d601441288117019a023c6f982990446407c2fa905b1c81023e7f982071f1100e60058117019a023c1b2800b0072053c0478d3d109e05346ac8033022e1e6c02880151c0238443408683026e008409c806b0cfe375c15a8917049e3fcc11389f6826b1a0c4f889ef065227ea047c00b002a00e404c808e8073002c00a80390d121a1c3408683109e04dc058809102b500e60048d111a16023c1288038811f01ac427814d0272053c7fb80090d02342c67e8cf919f60944028816b006604d403886d510161b8482b808f1a2e10c428f8d18826b002411182270532342201ccff70012342c67e8d0102d60d2c82a8cfb015203fc0048ff719fa01440358681109e04e40bd87110e261ff43f686f10dca03b404784810862144c68c40179a12416c2dd8d1e802b002c04d8117019a002433f86831a26416c68f85bb1c8e3422005c00b2016005482d9060802b002c80580151c4e37bc1588009002d)))) (q (q (q (ReplayFast.packedGroup 6 0x21263548898908316642cb8898907f153c0d68fe4907b1aa446c47e98d522392308c5a90d2201ac0328069119e17842ee8847119a06b411887310e5e1cd43a487af0e82102c1bd837f070622bc3f4847f0c22030c469881f05ca0a8a3f4c06700d6115c23084c911851f8e0c38dd08b8304ac7c3422f8b5208bc03580690b822c1461a88510bca236a2e0c5a900d601943f38741081210f420586a9161208bc2e087e3113223644698383095a22d23f1c06b00ca1f9c3a08409087a102c58486118c1e23344488383096222ba307c4b3095e224c1c1888a8b83179441e884709662132117c06b00ca01a430785c10fd21f9c39b87411fc608ba307c06500d2183c308822e8c1f01ac03287350e82183c20445a98b52178c45286a3115116a62d488d70d46236a2d4c06500d216a43f188a50bbe238c4258b05035a2d5c3f447e38bce22922d4c8a10b5220fc2f085e71146222458287e30df2210435488a6908312ac44e84b1113637ec40b45a99142019403481ad04621cbc38f8b05109214ac46e86a91082199c2fb85a91112177c44a484980d201940d682310e5e1c7c58287310ef2152c2c4858b0b2e23746d4884191ca177c453483f914220f441f85df10922c143f186f910823f96354884c9fb30a2c16548418962210425588431bf6204a450cfd9114217842ef883e91433f642cc86a90d5e3f942f388a31142229c58287e30ef2376c257889a9fcb21244268847160a1f8c3bc8ddb095e21027ecc59900ca01a40d682310e621cbc3bc871f0a9e2c141c086a90d5e3f642ef88e5116212bc4674fd99136228425788a690c33f644304fe38c3210227edc6af10c13f6635188629faf14d42ee855c9fa3191416742bb844a0aea7e7c10900b13f0e02380e29f5b0e0c2a64f8b8cc2195c32e8cee99b316642c9859d19b13e266a78c1d0bda30826a7c5f10bde305a60dc671214d304e2c585990b2e306a607cc131a9e303a268c0bf09a13e1e23084d69237246c48782d912f90f8e1b383fd07c53de62b883ae9ee3067410d4f6f8bbe14fc1f585d2923f058448f4f65832a07827a3c4f102b53b660a08ed89e1713b423f4ef988b611ca77ac1391ac53b8e269813085f70bec11d4ee1855e0ce276cc22b00e13b1e0a080729d83190423f4ebf845601d2732c5330ab51afe35f84469cc3063c0e74e578be215a2728c7a30e9e0a8a726c24f0eea3464363800500ad392e0c987a89c8706b41518d950a9d3906299855c9c7f019c81f46b784b61ada71ec02b1fc138ee80780ea9c73179c03f84289bf3063c6fc4e2f86260cf26b3c1651acd38b60d6854e9c170c4c7054e2b8a561522714c0c908f1389e3eb829a9c4b237c6854e23a05a09a270cc1071cad385607f8e609c233844088810502163b02708ce111d9a042475f4e118202043c77a46f383ae1bcc0794e0d8cd617da705c4e502560552703c7470539381627286969c0703246fd8e019b060ada6ffc4591bf63eb47cf4dfb81923422557c161155d37e612787a8811f0424047431186220c226fbc4430fb31f643c84df586d60fc26f9c253035d134626881369be30c4c7b24def898204926f6c05102da24026f4c4d3188d379e0b580f29a1f06242288526937706146e8498d8e721ed24a5c30d1a1d15163a2874f0daa201c2a2867a91eb26344a588f5019226ea4a5c0c50196252a4c6c909131a031c54e4dc380de370a6f1c683061a1a5a6efc45f1bbb19c43234ddb8702375e29685488c3b187430f8faa9ba313ac2934dcf88ce341c26a4dcd86fe166c2a44dc78476200a6d6c5331b590e962f7852d074a16f21c9c3850726009a6e1c14b0f3a11da6dfc045010136ee296854b11bf237c3e84db98cce16a42fb4db59e863ac41138f469b5f031c6844dad8b4a156a6d5c0c308e936a633385f69b4f03a477e8ef9022239926d2c5b50bed368674682291e15367e3708d9d8eb611ca6cdc75b0dc1109627884249b333b34763813d1cf53656391874a9b2709ec062829c9b2309ec14e45fb8bf61bc44804d8f8a5a152a6c6c6651f61362e3a6875b1a11362622d8d8781923eaa6c2c29d1b071d3c3d14d8188c2136a6bfc4f5098915ae2b586469afb1ce43b24d7b8e46152267dc64f19f50b4632c827f05b20a7416882bc9aeb1a541b14d71841203aa6b7c1a3034a191a6b6c647034a3e126b5c51d0a21231e1b488c69acf02b468c4d6580d610c43ba4d63860604ba6adcee707763b9211ac2351ab3065c10b4d538b36165c60c4d4f8b2216542c68c109a9b1aa46a4c6a1184935166a18d450d461a9c5f24d4599ee1ac45f44d438d521a843568be69a7f119c5d1454d8a5a153269ec3ff07fa39fa69dc6b1197934de3548bc09a6b3b8477185bb1db134ce05080931d0534be02380e09a57160c0f04d29a0fa1112693c0a9015a39ba68fc0bd026d3466028901c8a7b14f43378646841b09340c882250419345e05b80fa9a2712341d9433986060ce2688c303042d343e19b828b060d342e295854a9a13116423a471b8e361f1a072c46709ad037e072801b01bd341e1b883ae874b15243bc87e287370e6c00f83a491bf1d3c14d48dd91be1a8c46e4d0587da27c2680c3270f921524310847299ff118423f4cfd862a07141564cfb862a1a5a67cc3950ac130f67da82b68617084c1854c358bde) (ReplayFast.packedGroup 6 0x3dc41654e919d221f3a7f2c66b05953f8e29885f30ad13ed613d829a9d773654151412d8626138c096812b09ae19043228f910ac20e5c75d4f938cde0b3a75dc07b1d753cae7b88fd89b0b36146fd4f298cf2152a78fc6491bc53c4613d82d5035a0a6a786c04301013c2613d82d905352086272831310413b1e2c485f69d7f0a74748874c9d7b14c42f985bc9d7703840ac4cc599ca1a946624eb9861a0a2c19b83089d6b19bc7ec4ea99b2a0a82750c7cf0fa21d3c3ad8ea105413a8e0e082429d43189423b4e918eb611e2745c0cb070611e2096c46f025a135a732c3831f2d395e1b883f29cab032c5c5488786961a7c4434b758d062dd260fc317183d26ce2cb859b1365394618b87ee9c7338e435386a1178538e65e286ad1981389671286a30d4231da712cc790d5231ea6f9cdf30d461a946334df398f21abc6344def9b5a377e66a86a31ba31a846684cd59b5a334c3548cd49b5b1a9435786ab19ed21be4378d538d4a1abc6794d4f979e2ae655c86a315752f3e35286af15ad1a6634c8bcd8d561ab43508bce8d331a6435386b319a91a665f486a51799130e34c84c29a7f008c00f80e0999b030c14e4bdf8d5a2f7a60fc27104952f9e7da87f897c711dc5f0c75b0f9d2f2e1c68dac97930b3405b8130976320043a38327053a189423a4bad9eaa3ebc6844ba98d462b625d1c1c10ac52d5e2d18e6494f309c40e0824a93ef13dc6ff49eb8bde17cc60c491f8bde17cc63748fb8196032447d48e7804e0a4c472c46b0c8d238e22d8ae311b33ebc23948d78e921eca468c5011b4d18a6314869691972cb47da82f6917f22fc5d686a3175122fe35386b118f122d655186a3153d22ce2988661115f09f46cd45c58a6217cc2e2487f915e1ac4359887e915f22bc35286a3179522be5f386af179d229e5db86a5176121264248abb0d4e29e2451c3811f2d1d7e3af88a2914b353c60f48a393d62f7a450c8a10d661ac466648a197921a945f1489985b23642140c2810d461a846784281850233d244bc8970d461ac4540489795ae1a9c53f48958d421aa456b489390721a8c3548ad89123331c3518cc290ff334c3538bca90df333c3518ccc90a3394423c484b8b32376a424c6b30d4a2a0241ccad70d422b523f3c58b1c491e1e088891e8e83196c72b472f80ca37ca09ac24f02691c7e01a8ebe8e1305a46f7469d8c9a377a308c58d1aa5183e0b589f68b8f00ac3c345c189c217021f1c42b07c516a60198ec68a5313c471c4517816e42d2263c58b1a1508e62728d3e845f019c33f868100d640d210ac5dd17c1051e430806700d60194034822f047217842ee884b11ae06b4118872f20221e2c43f8517028e3a8474885c706063af42948eb4828f145c11c822f0bba235c43085a900ca01ac03485e1109606b411887350e82102c1bf8897070622cc39790110f1621fc3d785b907f6019c10a8f111e3a051c02184f50102131c09588ca842b145c11c822f0bba235c430806500d601a42f0884b035a08c439790110f1621fc03385c7042a08fc7958f0d06063ca4294c69b11d5145e11c822f0bba235c43085a900ca01ac03485e1109606b411887350e82102c1bf8897070622cc204872f0f5e16e403385c90a523a2c28b84f509a6131c465451780ca01a42568ea30a2e1842294c2390b9208bc2ee88d710c216a4032806b00d2178442581ad04621cd43a0840b06fe225c1c188b30e5e40443c5887f0f5e16e43498067028e13d426388cb09a63c247c9823f8086072a0a3c06b00ca16a4034884b04621cd43a084090e5e40443c5887f0e161ebc1fd8067095a18440a388491196145c263414780ce019403488390102051c02185191e3d08e611788610b520fec033806b00ca01a438f88e310a2183c75c8ea11d2208e442585e90a521d943c5887f06063ad434e88ea84730194034806b1d4216a400180850446179411f823911ae3a647548b0504d21f9c39e87410d96102c2a3837f1d76225c02d83d91ca9183e430822f0e3e238c2d483fb0d22183c42585e90a521c243b2878b10fe224441c886f10923112448c06700ca052406580c3116622261fa83f308c20dac23f486f87ea0fcc01283771746087a428c22f0e3e1a4404b80930a4e213646886a511d521263498691104304ac26b86451f09183e471860f0b511e2e033806916591e0e10d802507e51c7e11788e310c208bc2d4860f07f6212c38f85e88a5301ac032806906761ca439c82310816170c0d4837b0a5214c42af85a711b91c7e035806500d21fa447488210f061e2c38f87370b8608c42948531035223742d1855f107f123456d48218fd223a427a806b00ca102c204882111660df444b85af0956208c45f8dff1c1a21ba410c4b1095e225c21d88d08fd31a84475460f80d601942f288d7160a1f9c3a0840b07060dfc4598897095a12c446886ab11d108be430860f045e1a8c473460f8bba1784430860f0f161cdc351883e8c1f21842d485dd00ca01ac205822f16121844204843d0fd2208430786a911691fa62d4822f16121fa430848418d461ac444348218706208241fc06500d2214446d883d835a08c2410c06b00ca20f4449843d06fa10243c286f908f20324410483d896620f23f4c22f0b5201ac03284ad095e1fa42ee883d0bc22104424843d06fe10243c28779107d)) (q (ReplayFast.packedGroup 6 0x327c5a9897b197e14b433284f708ba09ec7cf4da788c23e5a685c87f1fce369c7ee906f0d5e1a946a78c7916a625ec6858cbea0ef0e0c1c08beca0df21fc0958fa11575369e43f8fe71b4e41ba839cc6312be41c613d82d71b0941be35786a51a9e354c64f8c7916a609ec296866508b21b543cc8dfb12f5369e43f8fe706260a145d38d17054e0aa408b812b0352030c0a683630a1a07bc35786a51aa6369c65f4e638216398a5f9cfad17e51f3e1c18fad20de1f3a4d2c501134941be3ad8ef897d70e0c1c08bea9fdb2f842a64d9d9b3a3eb26cdc5e90d2d054e096815298030c4c1428fec9577192409684e50bd2378a54dcd9b08ed2a3e2968a8f15362aec52f838308b6197c6cf8279163d2fce2a6837f17e51b9e6bb86e70a052ab62558aad1656255c600885118b53f6622d906c860f0a2c1838fd8a0db16647fc49a5a0b22692835cc8919a631a4684879f0e46363c26385891b52332a7a6c31300423d324b2cc6919122aec6fd8964a0d31b543e38d8ea0cf0e046cf506584f60b5c064829ca0b309ec332877ca0a3045c0aa473b8e761f3a7eec66906260a145d382a7055217dc0a68fdc9a2f345c07d80210526404a7cfc75d1f3d369e82884f714ca1ecc37c8d09163a369c4a9505198b2327c7d9879f0e46131c6c78c950b1236a2815c3db08413fb606b82a88b7f13e427e8c7e868b14b42df4231835a08c41a282a29adb1a0c6b690129f2f14445dc4ebd8822055a6ddc59904f60b5c6c4c1ad1b7526363a386f68b7b2b8c4c685bc9b0311dc5f08dd69a1709ec16b8d889993163c6854c3189de04ac6c04b7b85ae06b47da48518702032416b885087871f3c39d83c2963f0f7c1c18ef911c61e7c08b87391fda3e120a9c2850c920c4c34182a7055217a47c881530d2d21460d6885088e31a0c8098f85004211c22abc373076911c601284711add06ee5f0854e825b37bc0dd8df30aae2c7c0958117025a20845bd48a1914230c25bdcd4f10de3eac82b8f9708b603245bd4557963e21fc09681bb0aae332258fcb1f104206ec18985b11d7a414258fc87f1fce04b441081bb095616bc8158117025633246a7886f1be6415c7cb87b30df241646fd82d7163d3e5e7d58f9720721a8c61c505981921d2437c829d1bf609ec58f505792c641063518964999304ac08b882106260a1415485f70186199c4378df31f56116c23a879f0f321ce43d78f970d463322815c5af0626415a7f9c01d004241627d5ccab175b1a8c6544ba7850a4192450cb2b155a255c16b88a0914f09ec22d8faa91432cac5568957180209ec064837d1d7d21260aa815700820382096c1bb1be640ac410812d1bde212445088a693ef032442848a78d5e1a946268cbf1aa6410461248a19fce12ac35786a5179e327c4bd8cbf13ee2d4a424c6b30d4a21244508ff3174e0f7c8208ba10956229c5d680c91265417622c8d9ea05706ec6f986af0d561a9467b902b050a1abc352882103760c4c43f855720c20aa425580c3189a327c65f8d5307be2eb2815c313050a04ac832412d837604b46f78313025640ac272864b0d06144433484670c8e136c149905ca03b40747aa446988d2191a832cf91054d155e1898683050a0a9c1548f910aae054c67d50618bee19a425a505d87e6007c82cc0e12079415e81585f70c723e448098f850abe06741ea81fca0ab1a8c513505388ba13dc7cf5051a056404c7c8801d004a0e742af4ebd8c7217da6c2c0c91b0933266548c3919920f7c75e4f97987640e465544d986fa3e5a096c12b09ca04b426c504d81923eca823c5330abd0af613d82bca08b200433d504188b60df421d83df08e6101481fc7290f3d40f60aa809302b140e622d8f5ea06f0074012839ca06b071c2b14aeb85c62baa819c539036e1582817c5b30ab540ae32185392025409e5508a7305ba29626ffc4fd1bfd3d4619b8cd181f20b220ddc313204e0e2c1cc8cd1050a035c15581bb1ea1409e277831319a20a1406b847f0556118c23281c899a333446a74f5186260a440138f4d824e404a148c2910526009a781c097084d37460e3855e99ab258416b8b3899a333442e08511094a335466885c10a2212946e84cd199a23c0c66a8cd11e06374635186a51ba13c0e252850c99a33114410886f10fe334466a8fe719aa129425884551e061abc65f8c4d193e30941ef84f71ea13c0e61d8cab167a25941ef82d719a630ec6068455087a3d32668c8210d461a943508ca919a230e41ef8fe71676129464389630a0203a407e8f028b47168c6d44f5188763d422c3c66f03ba14cc2d38586999b115c3128ccd08fd409608b8f5e9797178c5e548218c96178c51b47838b5636a2096c8210f06178c0964f2b92960cdc795501f85361d1c3d3501d8ef61eca30fc61f11bd22660628898a02f05d40a250158c460a82183cf71060d404e10d8f84922b0b6417289149f5309ec06282d71f520522806c0c31b21402e29c81b70ab9400e023847ea00336746eb4ffd88b23fe61c08ddb1b3b36743e74fbb89e23eea7fbc38311c53fce65586b31789331e3558cc69d6b032423a4df188b60e042394a378d0637c24f9c3831a011b7e0ee8eb489871a9451589f3146e116c13d865f0a5a1b7c3be87390f66130c2de4fef818e243a7f6c20315dd3fae6fc8e749fcf0a2c4a583370cd6) (ReplayFast.packedGroup 6 0x45c26287b30df23be41c0894d984e1a8c61149398f56330248fcfed1df11ebe254812c88e728245068fd9140d0c1e82a8a2282a304b4275831302a22a3c6a28187129a24e41838c99189233d465c84590706140423987990f5e131408b8eb9169a12144ba4307862622441838977022e265c58f83831466320448f8ab2932f30cc6178a950f9e140426287b30df237ec4a24307825a061c2758313060e265c58f838319021164239879f0e4626947d64997986630bc4a28b0d0a021212448c891198125de09684eb06263fcc8094939825a05445478d45062613ac0958938929b05445478d4518ae31ec6398c2d129a045c0958c610f9e14041ef8f5f0f6a1ce4577820312962ab24a6c12d09d60c4c49ccf91202631047f9491f88b206b46ce48d983ce0b3a0a8c1510502351455b84c311b21f3c48f86a31939247e296812d030e13ac189865d0a0238943518a51123e224c0d6893916a2252c75c83370406045c1af84c504c2265c3da4939a0b209ec3d986e1098a1d6c08b8f96923f04b40c384eb06260c1c4bc848516a1236655b87ab8d4632f22dec4f50fc6113425c44c3825a061c2758313194231ec6608cf708b241b4613844d0fc613d44be848516aa0c1c75c8ad9022e28ac6fd448588b2199407484c3090a045c3d38155064e36aa238c65d0cbe2c9a0a8c12d1e9a2ce446c8fe70966194408b815108e216f422d87ab070211cc3cc87af098a14043518c968f572fec57e8c39127116f66298b17186e2532238c4b318ea326c6798b4f184225dc22d8665070216640748d010f4e121a0a8c12d167223647a68651022e12cc7f381510d4616f422d84710cce30ec1c090010b1e32445a48c3912d919460968187062613ac5d3884888e316f422d8fe7097e19241898471022e300461d45bd8a5a31545fa865d0a0211742de8667123e31bc2c784830ad21ccc3d545bd98aa11747f38b19097e19241898471022e130c4a741518a5a04b427584b31fce0c4c513845b17e619443338c0520da2c0c50a8c1d1f12162c8008c5b06f62a245d382a9022e05442de845120552fce7f3812d180641b45f98b0317fe24fc62cd0711511289e09684b31fce0c4c5fc8a2718b231e458e859908ba199462d8aa3174e254c08b84c309ea11443f14c5b8a5a06b413d906898772ff457f893b187314042614c378a0230a622e84c291b323643af4a2b9f5e131246ccb39025a22fc22d88d90cce12cc5bd8c050d4e2e7c5158bda980b30945158cec91b322fc22d84bf025a0c4c3248471022e12cc5bd8c030d4e2ed45cf8501070223642624c03984a30061c08ec720012f0e0d68ad696f71ac4351906d17412ce60968b39156e2dec328866709662f0c6018cbb18ba32dc65883810b3214ac2f88d010faa15a25e1cbc3180a1a8c6418cb518023022602cc7f1966301422c8a2a980311642c58ff896f73f9c0968b7b19761a8c65b4bf3830e0c4c153836303e217da5bdc31317862fcc5978c7f12b611645bd907115612fce3518c8308b241b42598c089787317c3518c6296f70aa42fb80c3096616246c0838118092ce655b8ab995722c4e3538abb8d6232fa55ccbc50d462f0255bc313025a04ac7d14aad9636130c4a84a8f825a0c4c27586830bd21fba51ecbab0d6231da51dcd3b178528ae1c0858f20011f3e22d845d18ad034e06987ce922b245453082df121128860d68ea90a99187e30f854a8a8f19642a349a5835231024b2cf5912c30e1c23f494997d20b844be48a1862604ac450901291bf3dc416948d1836a070c013477d84f6197c3be48a182560094272846709b63e841f9412d825a377c0968dac91232c7c6274307850a3d34189894b066e3dc418386711ea11f5e50584428f9f070c155454784f60b6436a8d9f0a8a1ffc14d85470cf51b0613d82d91c4d130e33286c082a7130c448412d82a604b44488153025a130e35286af19c5054e0a984a510fe054c6008d0b1fce0c4c6d38d170a1a130c6428ab71672258466a8ca7199e03a42808efc8987054c6d3887f1fce3004685852d1a9e415c7d587cf035a1f5c22e84c310df2cf43518b3a898709ec16b84c31c4d1f5e6a98c888f9f28f43518a3a8987197c3328c8882a7342c43f8fe702a63f743eb8abb098628e46328c37156e2ce44b08cd5194e06b422d838304f6032414d8d8308ed130e096887f02a63f743eb8abb1a163f9c18984ab10de2a3c450845b0986234458344c387be1f3c0d684c31479234613d894105ae361a450cc2914422c4c4a481ad05ae09ec46f8bf290df228462d47d790de21fc0a98fdd1a163f9c2968f9f11a237cc6a7905708b603244b286a314762cec0d6865f04f61f5c150496599a641b42558c0c91a32ab451541539a1621fc7f388d102a62aec55c886f1be63eac296845b12ca1a8c61c8c8716760f7c4d249658a5a322451e8b3d187619940d6827b0dde3eb20a9c15311a3342c43f8fe710de37cc2968f9f1f56116c4688d4f20ae25943d1875b0e9e41ac3518a3b16f62cea835cc89167a199413d86e091a3342c1898f9f1f561434437887f1fce0a145d390571a2e0a9c154814d0352030c1b1906b03de1a8c64388d116753e7e43f812b1f413e5e6d5815492cb353c6f9905712ca37ec6a9c6a3190d342e68584a510fe342c6008fe71b4e1abc3528d4f1aa6))) (q (q (ReplayFast.packedGroup 6 0xfca5c6c17b209601625bdc4ef1f352d3e13e86d494f30c5c53c4b4d80663b6209ac2b50269287607f8a1c914301fc4504a2b8bc633e2072c4df01c906e62f281b8861f0c3c5154b39815e03e2211c051203110862118691084128760af8a1c96630eec593c03100b12c7e39086cd00ae001c0e8431b80ce359a0dec31b037a0a9a58bc55b20160e4a586c0cb056d2bee024839c95df3ee47d382b688b7116c06384750f3a3ee2575c28f051a14cc1d383931ba22592570c0f5059d2b4629b838b0ab511c623890268b87194c2e145818b02191a55bc319030e28d2559c46108ca04da0dcc53903721572556c15b02ae02c46974aa580920382234c67108d1212e7c5884a8a7b0a0c29e4a8f840e08b2072c50901c92a1e7088e671c2a396a1f4d05f07d12a0e3a788070cf52a061c58a7788c611fa52ece991e4a089c78e4a4d9e7e3c6c1158e9e947b119c6ee47f7806e1fda519c197043d28ae14282a8901b20340ab4a2786d6009a510c3f70a6e0dac2b04a1d815203b2506cb8d001528261bb83f092ef03e416745c39f16170a32fc97714a90af632f82bc940f1394237812907e6136a502c66f12ca191a4d2c2cf132f02ec323497799ea081c5cc48e58ce223924bac2870512009a4b2c28d051e009a4a4c0531c991b0e3618ab4926719c4235828f0c8d1d7e03f842486571d7c195894915b11d7e4998be905ca2a02195c2e30ebd0af619582d50579257621e83c0927f13ac3f7491f816602d432349138bc219fc34b48df851e0b2a450c4f11409135627284d486530bdc1948be6912309f413d8ae090a301e40ab484b8caa32523b8c6a1172d1d7632585e1063e19fc27586968d872aac22e84c88d831a8c61046518d46284a2a3c5470d621a9c4bd454792621a8c499447195d619d416c9026883324ec11cc6a3127d05465fe86a317fd034e09684eb06261a0c0a8864d0d2e17a409683130a8e061c3b8812d09d605442a381870d06193418986970832128411c80d3112a19d4140852d0d421bf47e084710d522d4a238c1ad0cb21b04354845d193d1066230865084731a0c09684eb02a2193418985470d2e1b0c2f4812d030e0c4c3b8812d095e128455b8419149a32e45a68cf5193225d40d6865f04f60b5c80f8238883312b4257884b083211c43518b5105ae25e2238cb5505ae25f220cc52d095e1284256894d083211c43518b51193a25e413d823908ba1d7220cca5519ee2d542cc8418909732f45198b3112ba36ec60346c382a2034c42546658cca11741ef85010d8608e2425c12d0f9f12bc44947af8a5a37323d5c6530cae327a3c2c6530cb22d4a3bec58d0b2e2b223afca8105ce243a377c6a917bd16f610185bc8b87196c64945bd87b6170a2a3c151025a12bc6a244c397ca0b844bc448586d20ec2208c58f19d5034e0a88313025a193427586830d2e17a4189828501ae0aac7a6812d09d6034c0da896511a1054620881510cea0a0211cc501047110460a886a90d421044242877d16a512160a886751c4a1aa4350812d0822061c27583130d0612143228631050a1a5c56b85e90986194422d8cbe890b054433a8e250d521a84242875f15ae151c65f448582a219d471286a90d4204b420884eb06261a0c67d85e9156e32fc22d8485094e1bbc612448592f6061c2758c9f0b7a12123bec12d030e0c4c3b8c33706b91d7e09589768ddf0e042cd90008a8f116c261c52d0a8d106613d8d888823350c0a8423988ba3e720a8c151082218c409684eb06261a0c6cd828508323894140812d0472129c261893908b625341c0906d123e06b452844c395a22b545598fd9150d1066145863104f2191409684eb06261a0c6a281870d2e38943288281025a061c27583130a5a130c23887ab0f9e1b5437087990ee211d40618f4702aa106408b8d7f0fc51946189812b1d7a136a208ca8f025a12a420845698d462ac2208c12d06260a4c2b4875f025a0c4c14984110ad3061c328830106b913d63518a1488e71a8c5444411825a0a2c1428279117e104427a845b09661bbc2b4847316f61a9c529456988b606b448f838116f6153661286a7173d13d627a84b30a9a2c4c239454d835a1df41c08a210a9a03243e8874f0ad23c44494477d98121a9c5ce44f5896613d2208c31309d61a0c3f7864502562ee426d84110a3a055a377c45b0a5a1bbc5548a8514ce199483346ef8d6241b4537456995f6244c1c080c9144113d62968aa51562297454184590cca1bbc425448f94ee1ac455844058bda15a20a8c1510f5e0a042028151091e1ebc18984f50efa1e1458f8a1d17de0e0448f81a9035a310454a47858626101424781510f5e04b411c87ab11211df609684a702a113d609682390626224471c8b1f0d4e2e92202c151091e1ebc0968239144a31cc6168c6107be13d421b8a3d094e2fdc1bf84050f0a1de42a681a9035a310455044f5947a12343f142398a1208e2223ca0b088d123e0a887af0502265c6a288a1025a14b4712848f089a24e422d894d070241b448f84c594a206b456a448f825a22840c38f4d09d60c4c3f184f5091e129c5e8884911be045c2628a33156625745988851180d131622d84c50f661be477c8381184e2c043be8a8691bf252c19b88de932f35144508e251272193c096845108b604b418987e309ea122424784a71ada) (ReplayFast.packedGroup 6 0x12547368a451d0a05b476c8e75026a3c9276cc4951cda29147428481132e05b408480f11efe1b3421a8ed91e4b027c73c4ed98212094c818800300ad35ae0f18e7303d600bc7e78e87076e0ef41d783691cfd29162468d6a932f3a242c1860483af05ac02882b90de606bc810904f0026075a379c00f00221bca3cdc48d1d09125e0af81611cda0b0c73e42098172265a0cfc09b1ca600bc04f8e7101463a0c0af8105148a39d40cf842b092e3a040f08c61055e120402b82091db1067e04d8e53013e39c45228e75020a057c01780691a4634840cf81e1055e015c3cd86c704ae403c73e80f1057e0b14240855683431814744419f8136394c04f8e71148a39d40cf81a1004a348c69088ff0769125e6918d21085610b47408e85092e3182522c15f04aa023e0478e7a93d304143e5c0f71cd903be1268225194e1f2c52240e79a46348401080bd01ce191c472866d03c1039e05380230042039c240857b03c20abc73d8f2501de3dfc36683af076e018c4f44f259cda041c0848e710132394a78ed00f1eba0abc1618e6d1cf604240784f1b879a3a0a265c453099610bc74144cb84a60edc28a84531d06184c22484cb0bf13c462e78e9f9d3e144a268c30309a20d046918d21057e0b14323857d091a155a783c01303a10cbe15782c31cda03fc315408580ce02140018e6f065e2e341778f05827204ba77ec16104a21dd277cc06904ae06ba54ac08b085610b42178e811d0a3a24630809f152a39e2779c24f0add392e28d851086db348c690900700ae39cc01481950062009c1b68e7e94e3057c0ae8e6d14e239ba6fcc1f31ce5366668985650aee3faa5d2c24f1749342e1a88180974b07b473a48098c2e11223d4c0691c951e562698c4485f7093c02987a9120237e435a818d03261bc473982231cee17e417d8d11042e16e417f901286f3022c741837906e2183462383f907f616e4222880909971bc43ca43799d060dc413085670116093c6918d21174a39bc0b281691cda3a1424d84cf0996318407c80fd00360abc50281d50a761c941bc86fb07f604625d2c1cd09a63a140b18e71013216240ff4a958aca160c2b88e751d0e093c0508e830132394c1df8ba51d022a546e84ba580d610ac85d4a95875235aa538c49b18c927a602e8e529303182c3068e830adf028c73c456b8ade15aa1e4c3c91ef125fe18f807902b5241e483897f05ca0b845d2497f94e20b9c54a49459a163662493ced51db6089476f48ff8926122c3234497892e12647de48fd91f6254a477c8ef11fa2604064897e91fb031406389e891df23fc47780cb11f9241e4a2890705c6249a61dcc3b1de610047414c3b88060ff474047d98fb230ea76cc10501e1397e02080e29cb301240714c3b87fa30ea708ca0b088933ee29284bc937f01144df48fb91f63fbc4c94a87817a04ba086ccfb0632037a081ce11150e043472c81031cbd3b4600e80250741290e52182a09d8f07740ff4a798bca29e2760c229044e3b42205c4090772102a75ec5e71ed13aa6321855e9d3f144474cc4df09b53a5623e83a08ab7178c2ad4a2b89da0e547608a2a9d1f02541244e1987763862746c2e714f5399e325864903ba16da726c6a115ad2af6350897a8efb1df455e85911581074e0c781d29c4f188c14d4c678d46319a711c90b0d46243a603cc0713ad386671a804b137d38560c78bab849e074258dc0cb152911c6238902716360b545d54e07807e1eb24dfc64b0c9a1eb24c8c9bf019226424eec9dd0b16278a17cc27d040e0be26efc4ed0fdd3776326831f06e93746246851e86ef0ddc26783f89b9b193416789a50d3a03e26ddc041010115760e085e50ab936b62338a08880b164c2024dab8a3205fa6d3c04f049a35da6cfc6910d26055a653cca7200d3676326868109c21a5a6cdc4df09d604c26b6ca0d06d6002a179c32d04fe0bca685cd6d1a1604fc7824d8b8d6611223e1c22b209e1cf43e14d878bc6158a05ac0b1016a135a6c0c4ef08fd35fe22686989adb05046854d678bba40ba6a9c1dd03f134ee1bf85489a5f34bc09f813b1d2934be74781411e0d345e764813d1d9d342e749813b1d19340601780588e7f1b8c39f4cf9805601c2649c6a11925335635086a913c9333e056812099730c640ab4cb78ab230e2658cd6f042d329e81682669433094450c4ca1878a406a64cc02b00b132564be86a312f1324e354897a99130b644854a0393da0adc501410d821a05c47088e19150d32160258027071630e2640c2c306c1082e129820a98f723e435488f6945f057c51780ea81ff03fc0838e7a98eb09341364c73863e178449f4c65816e03e2070c03d01c131861b883b4986714cc6194af9862e2be262ec09103ed2b761f68adc98b703247034c578196364230fc61b0c3d314e711805a989309ec16c8d84987710ac2224c398096072a61bc0c708f10de632084db06f20fca29ec64f0a791fbe33f85df0fdd245e18a89169867169c2ae4c2f862a071448b4c078d462752602c7830b6238347ab81f89807012c5134c01809e420a5fec577118d1d0e37d874297f70ad433e4bf78156057409041a5843a085c0d285d297e702dc771435786ae1a5a5a0c5dd0b662d025f7c5e10b6614d40e0855c97d313847c34bdf9b1636425e8c5b51c192ee63668058974f045c1024b9d8b9e)) (q (ReplayFast.packedGroup 6 0x39b401c80a704b203b468c8f7f00062ee212cc12505f639b20eace7502bb0ad473d40f383aa3a0c079809d1ca503ce0ea802302ba0eb42358481075e049473680a7091a3a140b680f31efe09640828d331ce109662b281251cda00e46918d21163e39d40738583017a3a24737843506350756011815d075a1e6c011815d075e15941d6846b090204947368039014e348c690816d085a408403386f31cde39d405e80e682bb07547bf86cd07a6394c1e383d102ba39fa10dcbfd1d0d083e09280211a463484217842d1d123a146958259051e1e541bb80c083ab0edc0928e6d0622022c0b6815f02ca3a147388e6f017a02fc1078e75091a34cc10d8e790072008c6918d21076a15942bf81d51d121c9430986fb08920de628a85108623049473680a701d60f4c72982fb821239ea10dc1251cda00e405380231a463484051809b013e3a0c7298e71020a057c07584231efe019c00186cd1cde016405e80bf076e0efc7be8e86841f049473680231a4634840b6815f02ca3a147388e6f13fe02f4073848d0769064e09282b31cd9059e04f8e71020a08620aeca7d1d0d04d615c81ce824b02dc73780bb0172008c6918d21026a39d41078e8903263a040928e710142027c73c815d02d23a1424d83b5075a0edc1bc8f7b1d0d05760928e711a66083c744809f1cf2184c21781671cfa04d473a80b71cde019c10d82fa824b064c740820f1d12008c10d8125086a36641d18e851cf216e424d83ad09961442092c0b71cde057410d81931d02083c74481351cea014c0338039014e008c0108d7712021c0437881250f5217f473b85b910c9086e0c98e810aca12546304125816e39bc0ae8067007204d473a80530dd21bec0c98e81041e3a2405c8023024a15942b385f118c20ebc7438f8d076e0f3c74287971d05049609a8e7500a602dc7378067007224043788d770e02064c740820f1d12059c73e80bb0172029c0118d231a421e843d482af1cee0d041778125097e0fe42dc85d10bf2191c4c0849f1d0e15d41da4193841e3a2421981671cfa04d473a8053016e39bc03380b90072029c0c980f51f1a0d0474282ef02d23f2c3844193841e3a2421983db02ce39f409a8e75016e39bc05d8039014e008c1da856503263a7c742420f8c0a348469180b9017615fa0c9c05300ce05a43d08d77055e1c043ef416782ce02ec05c8d231a4215fc302816782ce125401183b482cf059c336866f01f9059e2b28e89016e39bc0b38323026a39d402980bb017200e40108d231a42191c29d821b1cee064c1788311041e16ec74087a9074702e405b8023086a10bc1f98e851d06113c7c683ac8623019c01c80a70e5a23843808b83024a10cc25f8c451d01086e1108311043504d609a80b90176348c69082c70c8e03d4011857d076904d605d80b90042348c69081e101cf15f42c2864680730f9c01c8d231a42039c74082591d12097c09a8e7c84b3008c0108d2b0b06172c147856e826b094c73c813504ee0cfa09ac0e71d020f9c12c8e770ba200e46918d21051e0b1447281dd0aad039e01c8089014e0e8c157828f0b0239f416181351cda39ec0738e8904b2094c73b8e79046a39cc0f48e5302121736017872b01d5039e73680230b060ed423580e70181160614783e70072008c6918d2104be095c7448e770b0617342b7c8e5076904d609a8e530072008c7c580631d12160c1d74135874600e4161828f004604d4741856f1cee0c0c78d80c108d60eb209ac089074600e41618e6d055e029c73d810901d63dfc3668055061e0f6c01184370b023a242c183b51ad604d4052458187ce00e400d80210bd6096412982151cee39e41098c3b03963d421d1c3db07ce00e4011801b0042348c69081e11a5614ec53485770b0a3a2410a85db0bbe17847438253042e39e414889810146078c0f486471d0639cc7298f59077e00bc3ec83a31cfd0f9e01c83e71d1209641298e771cf209cc7b8457b9d0a1c24740449d8af616021f3cfd5007339d412e8e890c0639d412a8e7704b639f46fc83030046006c148825d1d1200846918d210b9a00e474283e708d6239c24e80c087cf3c442378512807339d412a8e7704ba3a242e78e810b72096c73e8df9060639bc177824f1cf2027c7388ef31d06023404480a70a321304384870300721c4c1f385031a7a3be62408ada9bf339d41278e7904b639f412a8e770042401410b47df8fbe1c226ccc42f01463a0a3c3ce7303ce3a1a1b2c10502be029c0028d271e0a0d92372ce711cf6057c30780eb1cfa0abc19f433182d61b2c0288ef91cee1b1c0078005015a1dd412d82511cea39e40f48e530b063d5c73d82af05d2027c73842e98d9a1b94363876b02d604141a3878705da0cc41744c3b80b20efc5f6c1eb1d0d29c601787048ff710bc12f81ae88431fec2108e87013a07d473c83711d0201ac741842b013239c45388d991bf110863fd837106d239fc04e8e83084230ec1dc809b1d0639e430b8bec9f17094c7c3c09b1cf13da66b7822090cb08841fc82ef10c93d7e12682251ffd3c961298f249ea300bc7394f4d89ce11fa7a3c435085e10cc7428e831d020f346e842b3856639ea79fc0691ced3c96306826c9db30964744824d1cf2160c0cf456f849a15ba382c1e31ce50d9e215836707c90cc60a4870520222cb43508330826b) (ReplayFast.packedGroup 6 0x67c7368039030639ec5fd880b0635021e00c8e790022021c003816b0d8e1b447f886fb033e39b40af8e711a6605b474281651cde014c72980391a4634844ff8135031a39fc18886170c260ed40d0418d80960da4013818d0336074424c87f0826b067c736815f1ce234cc0b68e8500a6394c1dd813482d7067c736815f1ce234cc0b68e8500a6394c5988135907e39fa003c0191cf2067c73680531ca6013c3ba81af1fc22524363904f000e120402e81d1076e08da043c19f1cda014c729806900ce020c73b8e6f1dc2086200cc19f1cda014c729809f1ce2057c0474013833e39b404f8e7102be014c729804f1fc200140188d191df239fa008c0531ca6013c0cf8e6d1cfa05ac04381af209e408c3ba86c7002203fc73f80191cea0ae43d081350aca004c6f384810fc90066008819f1cda39f40b580531ca6013c04387750d8e03fc73f8019005200bc0a7ce73032a00e40c940198022067c7368e7d02d6014c729804f010e1dd436380ff1cfe00e47f089e91ce2006469940ff80a6394c01880fe810f004473e819f1cda014c729803900d201ac001800f1cee3a040438e73032e300c73f80ff0d8e403c73d81090c1d03fe0298e5300720bb402b8d3301fd021e73e80531ca6067c73682fb00a6394c007819f1cda05ac15985cc8023067c7368e7d02d6014c7298039055e004473a81cd00d201ac0078e771d0206740438e7f180639cc0a78d331ce204142e6414f801e000c157819f1cda0064363900f1df2379a00cc0531ca6006402d4087839a003c00182af033e39b40b580531ca6021c73c80a3013e3a0c73883bb020a35c402c4087839a019c737800f055e067c736816b00a6394c01c821b1a6639c4082834b01d628fc37a8139029e021a10dc2af033e39b40298e530436403c17d80ea8437014c72986c705d907360cf8e6d02d6014c72982af206239ea00cc3bf043500460cf8e6d1cfa05ac0298e530d6e0abc0cf8e6d1cfa05ac0298e53020a39c4699801900222b6c73f401180620bb41dd8c010d8e00447f881ce8033014c729819f1cda073473e816b0072348c69084810ce200640eb82d31cde1594322828b025e04dc272848d09aa373c1b883b7078e2594014804d037e30046588f3e85db00c41dd805a85d3057c73842c7810a3a12161c03107761f6207fc9e91ce1014e7c38053013a3a0a043c2c3025d014e04c8e7100a639d473d8351033e39b40af80ff058e3a1c30b80991ce2021c0c087110e2a408c35e8c750f1209bc7928e771cfa088c744819d1eba34441978e6e810f0264738851905d23a12029c03900a642d47364053813239c40af824f00a60b1c7438617010e0f4c17689010d7a09b41a88e7a85db10ac2168e811ba23a12043c06b1d02019c73780691cee021c04c8e7102be093c1e9851f1a0e12042b286f303ae0abc56f8e7c85d30f4c21042c7813239c40cf8e6d00a2057c04e8e8303ea07b40f98e791cea39cc73d80ff174a0d4415a8e610e42413c7fd8f7f0dc61cf40758d0b04da003c21c8900833f00e485a4085907e067c2468d131cfe31841e880311d023a1c0428e790c2e1f620cfc3b7077e067c74342c385de2aba0cfc5771a25044673b8e79058639f41638e79058639f41a58111092e05c415780391cf60d840ee891d125a0bc4737812f027205ec38887150eb21af40cf82ec858709340348111092e0abc01c82c3058a0afc7368e7b20620d441b682af0d8e1b3480786e301e20604240851509f61444742427383ba39e473d83510222125c157803904e60ba473e82c3058a0afc736836d125a1b1c19b900f06ca03aa174c1dd1cf209cc73d8351022205c41918361125909ce0ec8e7b06a2044415782731cfa0944163821704463ffc653873d1ce61b2c3ac81e700ba0bb42ca8e86858f044424b82af00720bbc1458aaf0ede053c3658d9706da0b1c73642739cf60d440888497055e00e416182c5057e39b46cb86bd0dd60bb40cf8e7706da1b1c366900f0dc618ac8218ef51cdd067e1a88c751ebe16443c34085813e39c40428111822239ea042c1e31ce600e40428f571cee067c3e5408597da028c741809f1ce239ec24b82af009e00e41df805d0d8e1b2c3b582731cda0b0c73e8347010a1fec4cb427381463a0c1df81e31ce60174363900f013e39c473d82af005e067c3158e771cde0ba40ce8e7d04e634421dace870ae23a221d1c5350ac103b60768e84863739dc6b18e6e84b31244725419386d2009a0bbc369079104962f0824a81e7058c6b240ed8a3605da01cc0f30072064c73e4039824a39b402880ed1a42348c12c831b1cea0e8c73781650072019c48086f117063f7c2bb8e870b063a242c2857d0aca03cc15780a70046006c010898106820bbc14888e701ce11bc2fc85b9188a144c2bd43a3817a02fc073431b824a39b40ae80f283ab0acc73e40ed81da394c031809d08423a0c2168e8481db049473682fb03aa022c12c8565024a39b401c80a7004601741db83ad090203b47bf8b1f1cea160c107cf471d11075607981251cda0c6c741842b1d02083c0ea431b8046029c04581251cda1b1c80780ed0902269a12cc023075e3c6c01183b504b21e6a0d0c61303410c4601887d9088a3a041fd8de884b3008c1d781251cda05b4216825907a6394a12cc023075e0edc1da8481024a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc3ab80f101f1108631b8fd0883f05bc34f85fa871b13a42f1844d071a107a208c73b1ea50fe609683e78bce28da0d8c31904ee06c21e1cd3b06fe0f0a1e4c3511145067e2d9819e876b030c82843a3871a16cc5d1425d8b6609721bacacf0d462b4a1b6c5e716e90d9626c837d0f3e1c9c1e04357870639941a8cd7b0f3d0d1e2f2831704e23a8a19cc0cb08f10516065814486630e6c1d080451eed0cbe2a58d9505d10c7665f811b13c90b767a28eb3044e3d2216ac2d514fe2b5416e8a6685ab0b5457b82e316a10b5616a82d917c90c6e18d8ceb0be633c218dc5ef0be2339a188ccef19ee17b467a42fb80ca013c71e42f98c0a174a179c0491d290bc630286030cfe1272177c17501d2074a174c27d05410b4e75d84c6859b16c470642cb9e263bec0828e68858f07840fb42c58bbe28da15fc5dd07450aee0d687c90e8e40542a542b9835a1f243a382b59c4e152a158c5990b2e309a155d07717ea0dfc61541df83be0c64139c27706c509b633a8dee83bf181419f826d04e60cf409585130ce21a0c14581df0d1627f4323826d04e60cf409584890a25077e1368273067a04ac287833f0a260c4c0ad8303024e1a0c14586030a761a742ec82ab08a210a40248a2703be0ac2159c15f02f90ac61458c1a855728241f8853d1a7d09ce0ab8cb91c5d09b627284eb0a1d09761c68d8684ab012469f83a0846f01b41138a4c84370dcc1d6401d803a008406e42198b563832107c5e11ca10756058813083a7031416b8113131a36420e8ca6b1955001e0038cd903a2166c2ca8cd683a33364670854319b210420e7c025042d07365bb855e83430cdc75c80b70599067e58b900b16ee0e4c81a419d9f8a16cc75441938abe158c3218693055506461c18548831b008c00f80da82d705ac06380c9131d05ae4de80c5153d00460088eab1d360894752416793c6031456a41658d260d6a0aec4f7193d053e65485bf197d04d6186835c82230c645ec410986320c3409740ff9c1a3f940f5835a81e314fc23440ef80ca093411386b481db09f40d682f9040e20f409f82a081d7032c700847881cf0c745b3408f840e0bca045c1171659021e1f6887c810b0c4c341864d06e9020e2f3875e80a7190c31a82ca807317940e08c32803310b40b7877480270c641af401180223d041148f26802308ac1138f20801f0c547db4007981e18446098c22800b067c736801903aa004473a819f1cda014c729800f1ce204140028039000e078c739802f1db2015c73b86c7033a403c00982771a4e1b9200cc007002239d4002819f1cda006473b8ed90e09006600c8e7d002239d40cf8e6d00a6394c0078e71020a00e40ce80131cde29c43db4019802239d40cf8e6d00a6394c0078e71020a0014046808904be29c474480570d8e0cc471d40138606358c688813709ca25fa008c19f1cda014c729800f1ce204140028089049e097412d82551cf23a2473e8e771cf60ad46cb8ffb002239bc18182351ce6074c2b286048023067c7368e7b056a00147798e83049e39e40298e53001e39c4082880b0f6e3dfc01786cd1ce601740f883bf1d0d003e04f80079cf200141288e7d049a39dc1298e89049e39d4044819f1cda014c72980391a4634842c18f5d057e0b1473d8557021212041b68f1d0d8d001600380051a662a54216879a800b001c0298011014a003c7408e71033e39b472980131cea0014363900f1fe20f3428f8d07090215947838780801f10c407640059ce2004c73a819f1cda014c729810500220294007805701fe0f340028e7f1eda406c2b28481163e3dfc3c04013801e001c0098e73032a34ac1074013833e39b40298e53020a004473c800f200e1b1c3678db30d7a004c73b82bb010639f2009c6cf0d7a004473c800f1eae3d742bb8e891d0e1834792878906860cfc73e4011800e022c0cf8e6d00a6394c0518e830022023c73a400f800e022c0cf8e6d00a6394c157800f1cea059c00382af001e39d4009842d1d0a10dc02980a5091a2a52009c19f1cda014c7298e831a66028c738877f1cf1003e157808b033e39b40298e53001e39cc0088e831a66028c7388105200e17346cb81110d8e349c35e900f01e212045c88e8700263a242c189ae8027004474180a31cf234cc738860d086a1e2474284d11cf900460298e53085a10bc7428e890b060212007c0531ca6078c0ee800f1ce234cc21682c6801f014c72982730221001e0cf8e6d00a6394c17d819f1cda006417480190022001c73a800f057e34cc0cf8e6d02da3a140b28e6f00a6394c6918d21010a27fc073400f9a6600640b586cf0dda1b1c6d9819f1cda05947378011000e39d400780131cf2014c7298039010e39dc0418e731eca079c73d85651d0e185c1df86790b41021e6b181830671020e0c880ee803300440038e75001e014c729804f1fc200a4018802f029e39fa007c19f1cda014c72980391a463484034806b00ce020c001800f1cee3a047378057033a0c0c6b186c71a22402409b900f0bc21334075897f06ae1fd2003c19f1cda001c739818f00321b1c7f8815d039d00660038e7300a6394c017819f1cda0bec02b400780a6394c0cf8e6d05f600440cf8e6d003239e40438343000e1b1c36686cf026a1b8c35e8e7104da057c158400780a6394c02b816b0006001a09acff1201e) (ReplayFast.packedGroup 6 0xe2c14380d0811f0dd44f68a6d011e2b5a0e2c3df081504de273846107e6136a06ec8d11a8623942ad80dd0a6e071433a8589208e39042f18f950ac60dac0c3879b0bea025425c8d9f13e204da06ec8e50ab607142c48e410bc6411c7ca8315055a012406e48fd822e01b465c45638ac62bec0228ab691c317f475f455b9a9a23f40d488e50a6619d42c4859d11261a842ad88e112f5156e1bd837d0ab6313247ecd4d11ca16742c4904706f6003c33a88930d4219e45a9827b1d7e03244bd480d84fa203247dc37d187d23e63538bd291cb1a844728c150b3a338a472c5970b3630920e6c58908fa033c0e646558cae19543568bb28a7319d425c45378cea12f20c9c3950ab503660e28192801f1aa4007858911ca126429b838f0a72003c2c488e5093214dc2ee8ad10cfe402c06c853c91cb14dc47288f78cea239e2568dee88cb118c23281b691cb14e429e800f0c06161a29bc675001e2194354853691c30b944fb45378a6e234633a8e248a6f2af429b867504da1a8464f8d4501920b946848e030f462e5c38683371d72212c088811702e205144f2487789d63e6a432c893185e351229bc6a90a6d175e138879a8a6f09b400785370a7a165435084a71849157e3518c1c8a7316546a445378c9614cc2c383ab20b624cc29b85dd0c0506de0e381b7004d14de2c48c332016071c01341938b12157c0c985370a72034206cc533073203622a2c64b0cfe14d449943a989be1a5a158c3f5001506960d285d681b319347ac8a0481a30364068400f8fba16342cb853d0cea003c3ee859b07520ac2007c7dd0b2e1634007853d8d4233b2007c7dd0b3619d41588d430a7a07743378675074e003c449453d8fba165c29e86a1193d14f63ee859b0cea0ac46a187dd04da14f425682e50dbe165c3508c791c062e5a29ec7dd0b2e350c36f853d04da19e449087ab0a8a12b44a7454584fa1164586854501d514f60ee866f04da1f742cb8d4310ee2194139853d131e0e9c007487784e6271a432cd430dbe1f742cb826d04e614f447b89a904fa219425689bc90cb0b946c242e785160cdc5e48eb8848b091449882e514fd0916173824481a30344013485184ee0d82425c33702691f763548abe84e70c640c382728dbf0cdc36f401984a20062007c283001e1f74167c0af059d20f624b8976901b11640658a428fbb234448b430f831209ca0e1c285061a31040e18f91061e02c406e475f8ebe1702168c27f01d23634168875301861f722e9c3ef0ba5202e3528c0a8ff709c462e8c1e8027061c00942b18d420ac22f6cd4d12990ac660a82b118490fce2f683f28feb0dcc7be47f1818a17aa3f3c64d16f51f963f283ff07fa3ab23f2cf4b08063aba22fc47f08be12ea124c31f049107e60fe809b03f10b164dd8185012e28d2069c36d058a034a3efc9f320891f763b08ba702a91f662f38e508f9b06b40658fb30f3e1e8c391874f05420a8c3118f288f970b9416c89108f8f0c6427887ee8f7f1abc5af42498bce01fc1244043810236fc02182be86630cc47cc47b7835a1f9a149c293050a036a086c69302191ea618181328413082407c44058a6210123d0c27b053d1e6e18c90488f2b031c0c8478988b241b21e4c3810a560f223c3c4e119fd1e0605684bf024114262848dce8eff1f246eb476f863e01fc2f3824a8ed7162c2958d7a8ebf147470545498a56152438d87408eb33a442a7473f8a56064239bc38120b91cb6295858b0a911cae0c1885081db1f1c3e890110e6e1d3c07647258c8e0c14658472184fe09f452f434f87fe0d3a092c2410b02049480447158d42331a384c9cb138a14044eb4705972a16645b1420b885e082a381c68f06c51c0603780048deb089474b456387420e742f18e4086730ce406585628de7133c50444ed8cae13b2375c42b07fe110c50580748dcb33943518ce08d6f1a843548c4c8d6b1a04323846f88de11b40134449885e184c22446539f8639642b042e385c62f544b482e115850f1e1e38d0685f7040417d463780ce1efa1ecc3d91dd118ae1808a868c2319343ee460f875e14fc1f785da8bfb05ac47b80cb121517ee4f386a313c517ce76080048bdf33bc67b858b19c90b8e1718e8d12110c6e29d88fe80af00b40858056835f01a412681ae86230c6c188419187063a440c845ed831a22222a0c58f0a5634ea0d3c541034d11de1a884768bd72a0c15b45d18e3e40a481d40f591f623f44e080c515450306321864101ea03022e6c04b0ab21f32133c2670e7e06022e5cf951cb116ee2b688c68b030c5c2c08d448b0b16144c880c7018a2a822c2c95111f2032c486416782ce25e22c0c4a9062e21fa2bec4a910fd15ee1c080ea8adf096c12b8f2c8acf11e46c182e88ac7360c1504557825e0392171c2e305ca24aa288c6390c62144229ec9b313b103ee05c80fa8a2318fc3228f6889f704bc26d44ed8cb2194c59443f9858a0fe20d0c28f034106760e2819c89b301a46d34119885e0462069c54301a50d9e1fe836689ab0efc4d843a38bce0e8a107c67f041d13462768960899b14d46b344cb8cfe31ca263c02b00b5127e09d8bf6889f19d4227449d89d2343a24dc14d03a912662ee8876892f0a3c4d2446b8d122032234c6811479113e329884a88630da453b4423844e33e2078c197015e011c01382171f1e)) (q (ReplayFast.packedGroup 6 0x22664eb87df83061aa43c286750d42224c4f28b5305b219ec40087470a22324a133c2510696099a3cac9ed130e27e444c89028bdf08842f7461b8f2a186c3ef49bb8d4226ea4ebc5891fae00724e2cc2d00de28924ddc6a918f21f7c35b49b38102006c09749af89c60cca4d3cf5b202525be0378c4a8b4b2d0c3578b34842b169410a496189ce2a024a0c3ed1b8d24de2c48499003924d65e884b48f3b1e746d744db89b625e247cc65d0cb6322a444c1d906291efe3df8c4a8d67222435886b3198522265e386af17a510fe6978d17000910f621e843e8613250418445d3869a174c013487d895a3532308c5df0c211b862a686a30d622e822f8c53b1ab21762272c4b30765136e4b785f112f911b62548d4487d704ac272846d07de136a0e7c53f039e0faa2f7ce8f0485164635188f889f71184270887d111213ea0c1c6e10b2212cc0c1431d863a17ba47dc5df1ee5236635886a718491b860c186e10b210d2633f834887531a041d4418383063512308c67f0c2121f601184e107de13ea2c8c18310fd0c7618e85910b2e336a18ac2170ba9060e18a830f0305116e0b886a908b62af2164c35b03c60b2222dc6a1172e279465f845b18f121161a08110830700240c185c997a237ba1f5c3eb10f906d62e48f848307211413b8def030606d400489610b6a02640f04845801236e46f747bf870631da343cb530d4a2cea1fac4b11bdd060e62080090c7236946f7400980120c5404c83630136002613b8009030625821f4c4a51bdd0aa647d8c6a854f0dfc1c08a1680130c541878008802b1a1c34086850cfe002c6b683f480130aa418a863f054e1a0433f8c45001600241f481e3002910163df8b6086e71e0c6f742ad8d5e2e02154c405062a0ab448b82830ce237bc2528e0d05522362156cdef055a101433485f7062a193c3c181f106b60ebc4d38372855b10142528315055a211400f8783075d16fe2df8f4e8adb15b447f43a180460e8221fc93b126a10fc49b49919d720cdc4a0cc65059110f64c88963087a25024d3c2850681269635486a112f60b7c5a9499792122d424a4c15d09751c564a48b028b7f16fc38a4991887611044a1498d89ce3e0a4c0c27106c525fe2f08c1e92d31e0c25c45d58c0a175210ac51f0ae208524b0c31506c5254602483a0929b3c6474e82291e590fd621483f4843715d410d49498d462bfa499c6a30d5e30322dfcf890b7d07860f081fe92630fa41ad440582ba1012496c6a3189d101625d8315061d063e0c78405175524ae2f186108f4b1e94605415d8f060eca0a7c15d029d247664386a5193d24464bd86a512c524363578b3692131a8c5aa49018d462c0a452c6a3163922863518b44878710f41e14885818e1f0e1c08e911bb516fe4f58c24829f321c6698501029d05762df815d029d1e963528c2485530a9c15480471ee906ee1c081bb11451cfe0748f008e573a443964715914a3082370c7830d3b12a41d94365887a0d9233bc58b0e7d16f634085bc8bfb2ddc4b2869c8b7b17943258e048b3b1a0470245958d9e1af4137452981aa033c5bb40838a52289c041416b8bfa05ac4a7458d894e3532069c4f101a5158e18b872a87270edc1c9410d8d12043229ec7151989144616b8d9289a3008c503446b8d0e11aa231c2ff0a2103ee16080fa88c3118c2684405849e1f0a078cff501e108de130823684b7058c44241d784b6075a1c9c3bf1c310d767fa8cb08513058c6d542738b5a2baa0e1c661080906f612485bd114106761d5897481b30704138820081a309ec6c6401d8d5209b400e867504e6351200ec0d108c206f406c81bd08c2034400e8d4281b30e3c06c401d99fa3f140ce801d05120e4a0dec35d0d4219d44f28e250d42003c5a9826d1a861a844bd80c708c21a8433b80d1094e338c3508675193e342422c875b037a0a0429686e0837b09e413f81bd03862e5a230c89504da034425684608a6f327c22e8cbe88c31aa4068826d094e003c20fc6a116a631e464f8c4912f50fde5a18c6b12ce3124646435d91ee034218ec53d0b1a338a168c6570cb22c8214fc27b15c9072662b8b3a826f10d420f40e7808e009a06ec1ad00de3a5a06bc0cb1d7d03466a685950b3a14f46a680d100721182068cd4301ba09b4273864d0a6e0b441868de30bd203440c38137050a035c0738a8102aa049c0e44137801e03742ce826d0a6e0b44068855b094204dc1ba8a9312162b5c55481c50cca2ac209bc0dd04da0b4429b864d09ce378c2f484a101a2061c186800f0b3a1e1433a82d904f61a84140897b189a327c0e280e9197e0f7c22e8137150205540ad83f7145a024477b8e631d8904de09b8745039b1e9424341c59cae30c209bc0c301aa0a7c0d481cc81a314dc06e864d04da139c1688de30bd203442ce800f0cea156c350867911260a044f2897b189a294c6c9806f0e963ea43948117026e071465f42d18b3a03742cd8abf01a216743508ad701ba1674136831d0ac619e425086a1030e0c642738b9712f6327c168832306b9239604a85f58682004a2b1c59d001e156e3508b52863b037423080d101ba16741368537001e19d4350889316a627945298c4d00de25ec7d48117026e0c745cb45378b1203742308533032511862ce859b157d102e35586a119a50fce53382e51231034606c8cfd1f8a) (ReplayFast.packedGroup 6 0xb6409581870a36116a095c4eb0256158a068c2d90b9635343f184a1086e13b433d88050e4e0f041bf86b68027150c00985e905b20c642e587e7010a36741a082b0802709dc20f867f05b20c642e587e701a20f7c00940d18ebe04ac1f58c3101aa0a440da4013894213b433d88010e8e0b6433f864d083e004c1918319030e13ac33a87e30b820b1404b809d0186033c23d80d519720d3408b83010606191c33980d107b6176c2b582f10d521a840fd8b5315ae06a43d040d189da19ec3ff875110021ec435086c3057227ec51480d11209112e25685ca883f09dc205c5f505b3350c0c1867505b21f7c2cb859b003a102c6a68def062e088c2ef867f06860fec28a84e90b7a113434b80df02d635741388d5104de1d0c225440b883e1f7c2cb840a883f1f7c2cd887d0fbe165c35089e5083e2b5c5298cbf0f9a31e220fc01d0b2e0b64682841f15ad0fde0d6861e85bf13f44e142d983060b6435b40ed81da363a16cc2df0cf219d46f782d90a6e0b7c2cb80dd035219d43508b531f6a1d343ad8e8b07ee389229bc2df0b2e1e1a16fcd43025a1a8444a82df04d90a7e13e829e85bf0b7c06e81a90cea155a16cc6a105b2165c4f242d98a6e0b642c685368c372a0c7da458d81ba06a42c6827b0cb22a0c14d458d8d52268216cc2d905ca23c229bc6a9131d0c862c08320889f031432b85ea81bb03746a1424183062b5a06ec0dd04d9049613881f7183e0904092816506063ae21f9c18910a10b46295874081bb0b4448b80dd054f22541728c9281bb16342fe82a705a2245c2aa88950d421aa435b8fcd01ba2792153c2a705a2003c48b83f304e2129c22785ad1aa5113e22789ba87e714dc1f942a785a2003c48b82a70bfb0c5c18742a787e600441cd80df0d4203d47698ee513d606b41538a1087e71a845518a971326186c48742d183060b441f9858d07ef166c43e43f387e600443ae85fd0d520fda3aec2d107e61c962cb841f0b2e39321f9c3f30b1b00443ee43f385a2166c2c642d180220fcc25081830e4a1aa448a82d115061d72392c3f305bf1aa40c187710b7a1e1c16f87850cf620043e487470f2a375c3e884ad0e491f464a18b0b0a2226da3cac97313be14445a54787830639323b8c2df0f0a393482282df0e8e0ae43ca472586fe35322a9c183112914de35486a118f231344f28a530706154a1f9c183025a14da16fc3f305be1c923aec96713b22b042888b428e4b32241f945378022060c2e58536873319fc1cc410d8d2a0432332c1830fb5195614c8724826f097c09b43c98b320f2229bc6a10a6e31b2329cdd71c5633a22fec6a91581155e71282970706153c3e8874f0aad172e3548785137516f6326867f0bc226322abc0f5054515566df8097012636ec3c3845a8aa7032c72145398706153a29bc9db13da2b12294c6a902d5142632a867a87330afc2a28398843f11745a740118022350a047c6410a523602008c277043e09b400884ad011d0e661cc838b0bf9004613b80108913247c329408f811e060c4eb8c930cea1aa44328e2502d60b944f5445b89ce149c1efc4a10a25004604780110757169c6a943098912149a121c3ab004d0046008821f8cea1e6c6f740118a6e023c00885e5062e092c0488243043e40240fb421f8bca0c5c12583370357024c1b040118cea37bc0088537011e060c4eb84a1089e013435486a112f6279456b8b9705ca1fc2060c33704410046008826c809b0a2c186833712963dc4184403b91be3342008c79b011e19d40088693043e0d8c1ef845a802319d425c864b011e00442b08635035614240c180df01822ddc026803b012607dc6408103192501360088561011e192c31a81ab0a12060c06f80c116ee017c02645098cea0f7e25c81c589be1422060c133018106ae0d081c480231e6c00885e50355087e19b8164802314e46df8f95206e14dc04789d70c9619c41ef86850d26154c2aa85570b7a087c00845bd8516269c32345578aae0a2c23443df8a6e023c2ff8dbf0306172c7ca90370c9619d40e2821f0aae288435086a905023f3435b816b13d232fc1ef8d3504562972008c0111f9914de29b826c8ab70c642ce45378a6e177461982bf071e3daa29bc5dd0a6e09c40d5c3170356092a29bc5dd0c9614d415f808f168230cc7ca81c509a340dc18a41c59bc6366c75c408f8306023c096c12d0d520fca096c6a905b20b7c485408f811e1aa42ad4127824e40f2047c6751bde2264275864b011e179409681c51a8628847c18de30682002a08ec27102390716047875d113104b6268808f8d52023c44c812d0b7a350c0c3831913ae196433d88010306071435087b10e8e13ac6798cbf189a364406184a102aa14dc81241c595622a4c56b8375121619942508aa8811f04b42de89d70cb219ec40086a91132350c0c387610e8e060c04781c5201a239455b41c5a01a382a047c1c5011d04b644c85bd1a86061c4eb86590cf620043d8832709d604b43548d43063219d446886a105021adc4f88cbe825b275c0c186590cf616f444c8d430632061c09684eb10021aa43b0808f0ec21d1c6c880c302aa045c3b89063165a33cc1038a528b7b177444c864b0cfe21dc6a144d191320c7c2de412d825a061c275831909a204ac42449f1a0720ed47d949ed819627ae30e8bb10cf527a606f816b0009))) (q (q (ReplayFast.packedGroup 6 0x404454783450ff2185434d8cf6832306445cc40ed91263f240d682810a5a03b419781918d462e52030c05303060d344498061028b059c351897d018a279a030c183086e04940298893069a3f240308e25028a1b7c0c883d304ee0f7a0c8c1ad0bda0e047508e2d0ace1c120a2ce250306224c1a68fc9035a069c0c8833712963ae4186884b0406045c1ad817104c208b439887350e921de438582a1028a188c4ee854a832338944498fc9035a150c0c8831d0d462e5467582e904fa14ac32d874f0c4e11642538c9c834f060c1a681a680c3060c4498fc9035a19fc2a184e7094207c433781dd0a7601846e6827905421d2c391820b0b1207e417883ac841719fc33781dd0a76373432284a10a86139c03081830a9e0dec7a6818d075907c62568183034f150c0038191066e0fca0c8c8931f9206b40c886a3172a33ac295845a83232e6420e8cee80a710dc0d88125086e17f40928437095e060c19884af1c1a16242548bd10f06060c0298355034e06441ba87c3037f06fc5444191834e06440f8820b076a2ffc3e18c9a84171a8c22683f70a560cbc4d48b8f110a2d820f8c1ad06ea1f0c20581bf8d462a120c8c191142a293c7fe8a2883231a8c226898714262214525405381fe12bc0c180df0cd612a40108e0d0b122f443c186490a86069c12381f1042e014c1cd81bf012a001414681911daa0e0c105428d835a08a410583831db5014e27485df00a60d22123c1830f062f442548e0d0b1212bc07f81a701be150c096839b037e091c0c8820b07061d620c8c2bb0faa0644310862314850646197819116d22db41688b6a848f1e0c7068589037e03fc3358021030606a40d6820b0706085c493420b95261a8c54b41bf837e06442958a470d4629220dfca1b0d46287a096c64909d204b41a441a7860e22d40d682bb0faa069c197852b18de1a8c63841a796de2dc41688b72825b12a43c180ff0d26069c2578bd1039e04b41464125886e06c4092416592b61a8c4af4125886e0c540b28247041637bc0c18bd11c1a24d427985890126026409281a9066206fa105c3731bde060c5e88e0d1fce1624105424782ca0c5421b8def03061e0c5e88e0d0b1201f47f3820b8662353c6f9820b08f21e7c39186531bae38b43528a3880fb0c5c1388af90bce01f4123420b84160e04296852b182d059621b81b102c906fe6f982ab0eb105966f784c302ca119c21b86710c921e0c706819b01fe0d742f084f3012618144bf81bf03ce174c1478ae086bb130c0b2878308ce19c43248bd106ba181430741659bde0c540c180df098610dc2a1878317a2059442584f3080a0e6c21f80950a7e04cc21e443f893a069221ec43f180e10f435280f4887b11547678eed0a3210f4777810709223b0a279c317130110164258bd10f06073c1d7420b9a9e37cc1c08405065e102c0d6865082cb10dc5e887830c920c540c180df0686150c30280a10a3613cc1cd820f0a6e051c0b2833706b2143c09980990a7e0cc4105453f855637ca105ceed1dbe3b247788eef1cba05a4027820a8a6f378c0d2451b8f0618145e88f6f075d130e18a8935096d11860c683b0815f02bc1d840ff85160cdc18680fe87ab2dfc3518b80874f24843518922862b37bc2528bd102b90ab635182ac815f063423040618b5a0e9c337802103ba060c0308f59004e072c05781fd07aa11fa123c2470496065c06041a58c0a06941f880250a7e0c5224ec69306c511ee0818c9482cb09dc0b2445b95aa1314197444b8312116a076ca5519ea279c56c80ed17310d5619b8af900990a36289849c80a70c341aa81eb00a60c52096c47b0259069e33f86411112112a0cdc67f051a07640cd8d6f034d11de6ed871b0385113649d8955129e25cc208896c889719ac32486410c8a20f221bcd450afa35143358183089621fc25985f7043216242a38437089a1a8c23b8a8907922aaa23bc2e101922e845db838108b22f8c396444d8a56225c17080c9173e2ed41c0845908ed10de2a384370d46113223dc51b177d11365ed82e11591112e6a2887f095e22fa21bc971159a0b845ee44118cc2163c6ed871b1fc50e461bf84110a8101862d681dd0cde006c030839112ee07f43229002815f0a3c05783c0884f130c56a40ed835a03b220fcad50b162b2a20ec52b065d0fde5238c9118320fdc56442ab85561abc5f5440b942a06b454443f7835a06ea1f6c51f2036109a1efc5ad1d8d0f060ee8f92876b06ec5b2880d13690e1e02381ca869b060c153433181ea1a8c0b542f18c0210c2010c021051a07644bb42c5819a350a096c3ed0bbe0cc2095cbcd019b060c009c26d0026166c6a684a7095a1c92009c12d05b2004c095864d019a01fc2f3826d030e11ac4c640cd85b203340c3826c819b04ac32682d9002613c418c854304da12b4162837b070e128417984ed156e055433d841d022e200443b877f01990b1609582d90c9a004c069831905e204ac13684a109da04ac16c864d0026034c06183190c2219ec40087c90e8e0b146c786a914061a845e142f189e205545598f0a858b0dd415c85eb14010ac604e8fba836b18cc314412b8cea37bc16c801309e204ac03f85e7030e0c645568c1e82572254095880105723f32095c6a10cf619641fb89fa81a30adc1da8204802719d46f7844b002609c42e5840b01a2) (ReplayFast.packedGroup 6 0xc9c0ab41cd839a07662578bf4839b07340e7c1831509073649d804304fa12a46c28150839716c42fb415b818a05d45774157853a189475a40e182b6055c05880e0838b065c0c181ca8373356440141a18196046c17488d715c504263258108833f15c41d9418d8602347a0a5cc110d463052091c01b074104262f18f6081b316dc00386051cd63d3c7748f170216136a054c18d01b62594167405f90fe01360218021009a264402f83b70b66052c25685fd04e6003c06c80f903de1e6c06f80a881f3097400840d980863cec15781ff03fa39ac11a8f430cfa3fc436384c7012a3ac202fc021048e0eca026c02100be018c0f681e51fae07a40ee82cd012229e47b884b91fae29e402682cd008603642ff83111e8a0b747e3865e80bf0084166805f021203e4086830f096d04260d881dd08c2017a06cc011072a361a02fc0210086017c2d980d90212048c0078ee90362010c16685b3001e12dc47782a90022078c1648d591e1a36d2091c273059a12da084c02100be03e616688e680bf0084166805f097102ee13881c10edd017e0ee802100be25841d8405f859a12ea010c02107a6017a054c52907b1017e13b802100be029e1e881fe80bf029c02f8021015206c406f40a980c60fcc19b90a10a2a2f441a18043055e02ec00780f903d60d647748eff02063c5c0548a2e81f31e6c29483d11dd102ee85080bb06b211ea05dc4530f36161477385851dba0f447748617192a2b545ca8c9d1c0631da053c05f095a008202fc5c9004309dc084819f076619bc010833712920684279821703ba05740538f93084212e43cd828f00be0274225896501b613ea053c3630d2a1c0c3cd809109e619bc01081dd0686010c1578c6501f22ce410489450036029c05d853b039602746a985270b1212e42898f4d097e3a641bd83db037225345268da10be619f438e8fdf0246127c1038e9307ba3c520dcc987130626241d2898482130ecc4a481a102ba09dc08441ab99aa17ea084c4f30cde00840ee804306c61e6c0fb81cb047e006c02380f90212040c4a28c7a834306244a4419f87e625220a5c2cd1bdd010e0c1804280170c8c00541458c9607c2060c6a513c901f627c82de80a716bc70640438086014c236807c808701f42fe804280fb010c029814500fa052c34c407d80fa179433882bb0b66067c0dc81a080fb17940e087fb03b209c41a38c05097a29e41a3827103820e6406081aa80a7010c0e2807d0966014c2f28bef0b66067c0dc855d0c6a06846a24053838a01f42598053039901f6021807d038a0b342fe8d44815f02bc351832a815f0914213407d815e0714021805300fa0736105813280fb09c40298af9066e0c5c1b184af1c1a1e0c2c48521041e01f40e688f90d460c1c56041a1868e06841104133826633820e2c1cf038a0b3434c41cf838a014c35941c58b92010c138814503820d1c60284ba80870a9c021413395820b944b341078a6a134415f40438086041c1668d44820f010c057c0530b2207e2021c2a1015e041c253864b036212a433882470942161406f813300860a2c026822d05cd010e2fd81c5051a001402189b3062217fc49c81cf1d950a367e4806f125a312a099c1b1048e128406f84a90b0a192c27485e31bc607140cd83110bfe04cc76589390bf6073e08d8190833713a432585e31bc619c429a85451112073c14682f9036e40cc0cd827703ee103404c8308820f0a8405784a9020d0aa65e582aa815f0a8405782a904e712b413981b105e109ce325827285e32f442c280df0b660aac1788a5513ce313c037800501220254786820085e30aac5e885c305e201343518c9d12f22b546758c77172a0bd467842f197a2161406f8043000a3f24351896f0bf50b2675c8337061a319416442ab98c20e32154c0af17a2014c6708bd100a6082e35182aa82cf19fc2ee8876820f014c37240af820e0b3425c81b1020e0b3444982a1020e02bc2aa8247059a059c52a897d13ce313c062820a82cf02bc2aa82cd048e1a8c52889e302ce312c105c06f08c20012057c247015d041e0298107025b2b043518ac4820f0bc4029812d0416014c70687830b1229040e681b111ea041a0e6cc15191e338c63683651885041e47c86a3182232344b38c6b13b20aa461f84591bf6370c3cc8107039904b60d8805305e20a8410580530f0603fc0968315191e31b44ed8b8712d6336c66f8459116636ba18ac8f90d460c1e646896718d6335c5c28cdd05eb37ec22c8531115d0bc61508053095e2b0c105cce10d46082a15dc4cd168215141c281b684e719bc13981dd0a66161c82d883c8557082c56242a1829637ba146c1cf004e06dc1cb82be848f09dc119c1dd0a6619bc32585a70b0e416c24b83ab036e0da424c8602845b14d4234420b92d60b9467241f9958a25ac1708bd683e313c419941a787120e5c4b2414b80a60b340a9414580a6054a092cfa7029504461c0835081db0634218406189e614841074053886e04940c1834d00a601840c3879b0222212c279826106460c64275818711263f240c881ad04fa03b417480c3156e0554036811704662d6c17a40ed8e961d1419d9011046623f41024061886e04942fe8053086e060c1a68061009a224c0a280ec809b3cac338804c81db224c7e481ad050203b40c882e9040e1d2c3a2833b0e72)) (q (ReplayFast.packedGroup 6 0x15e448f40579e5a008c04b8f371ba602440498e691e2603bc79d805d09aa015c1658f191dae08f407840ef9e7a025c79b8177016f0bb479940498046025c79b844307fe0ff474e8f33012a3cbc12980488007025c79b8f39085a003474e8091012a024c79780511cd2013c78980971e6e10b4011878d000618dc16585171e1d000e02787910f1a1b2c12d800300b1014601180971e6e11244048f3d1e7615c4302400d812e3cdc79c842d004601940068efb00a205b43ba86e90f1a1c4c22183fb08060ffc7998f35188e018e25f8ef90a05003604b8f371e7210b4011800d1e26026404f8e691e5e00ac02d8df70da2100c37d8f33089201264048f3d02ee3cea006c065012e3cdc79c842d0046012424080b70ee6096c0278001001a39a404d8f2f00c63cd41ff86eb07ca088c11582270b723c647c78f2c80c7013c73480630a3d02de01180971e6e1e34221840315b63cca024cf3902c6019404b8f37085a008c02487750dce1e3425f844307f60ffc05b40498046013c7348063092a223201fc0511df5008e1db80971e6e374c6ea80231e760efc1dc8e691e66026c0488099007e0da456d883f1e5e3a7478983af090212542458f390c2e14640b18efb00a203bc1288253049a3cc479e8f2d0af215fc17f8a05009103be04b8f37085a019435f86e707f60ffc25f80b7988e3cd2024c25106823cc2011c3b7012e3cdc01181770ae23ccc0f88d070136024479a87e51e5e3a7407986d30ee60d9c022c5b90c0d008e1db80971e6e374c6ea8f3d085e008c79c819f1e66231c1b48adb0b7615942b685750902125477d805102da02dc0228f2f012a027c74e8f130596019428c81371dae11f4024891f033a03bc72c8f310272097c3f64137828221ec50e40ef852225941a0404580a23ce479e80971e6e098430980ef1d3a0114049829112ca3c4c1a083611e62221c09b40ef812e3cdc79e861304a63ce40b68051085e01946f681370de23cc42fc85b908c603bc79640b7812e3cdc217809b012202647978e9d1e26094c0328b89016d067e0118f39012e3cdc21783bb1cd2026c04880991e5e3a747898613080603cc28c84468047025c79b842f076e20fc6e8848d1e663cd41d683bb00d60ff40118e690132026c04890b51e263cbc74e8efb01e6094c028815f171102de01f80f307f60ffc79a836b016e0e7423e8ed681e71c7c0f98f18816f082c5a685591e31025e04b809d1d3a39a40fc80b710e102c609c813d1e1e02c477140b7816e3cf404e80a3079a088479a80f31e7212340cf81fe8443028c04e80b71e7a0f341b88f7903fd03ce0508f130442028c79780971d3a027473481f9045a3b5c36686e30d8e013c0798251049a3cc4796823302f604e409e8f0f0162358a119c0a31e5e02841a98f12845b1b3437181410fe508860b1815f1e72096477d41f9813a39a405082211e2502de1198f3903f23ccc0518f2f04a60274734804f012e3a7401580a11e2612341e6822d0a3e3cd421984011c7e3c3c05b8870846707e479980a31e5e094c04e8e69009e025c74e802b00ca0284789843502c61cbc3658a7d1e760f5c192822d813a028440782ca84430b2c08587c11dad02de36486b90d8e07e479980a31e5e094c04e8e69009e025c74e802b00ca028478982211dfa1dd4798815f1df602dc11684011e6a134c5f98fe90272108c1818f2c845b01d403982270272358c796422188663cd46f484d308a2143a105c39f05e60fec0fec5a91dad07e60518f2f04a6027473480971d3a00ac03280a11e26328441f84951e720b2c21a8163064907c67348f370776231c79941599e2639a4165810b0eae3b5a08ecd611abe1a5a05dcd9505ed022e3c18af90bfe047201cc1590406022a012c6670cda12e200fc03903820e8c05d8d87003e1604242401f8c96179400f81c10176361c012810910fd009618b8271004902ee1d1801f0b6207c418b8109017507c62d88d44817724ac25e40838d5226f2012c6970836092a00fc63d0cfe18cc31d863f007207042ff81e51ada04747df40158c9601fc00a846b1d790056278831f0c960d2400a80bb004a008c00f8525010502ee00a807f063e179432580bb0a4609d450640bb80fe17942128015063e1794325859d158d005605d807f0c960fe475e833d01420052092c0c50a2205d409241678c96059a0f5ccef0d4633aa0f4c4ab0011079632585610d0a191a0f1cf570ba9077e0218470834b11f4552419b883e2b0a083c6ed0b41039604881de81b3182c222401b84ee060c33f804d03b2128400d85350bba0aec11985fd0baa066c6ac8106803717f40c1879b0cfe013425080df03b20c3c0c4869500361234293401b8ce212a40c1804308a2114c04e801b01ba07dc0ee80d880371a3c349867f0476006c3f58dad0cc9006e00d801f025e03940d283f10be10766186833704ee0d6a0e7c0430f96010c58082d7127906fe0df81130472010c16b8900837f073c00481be839f044c0c181cf00861ac457382d71249073e3588a6e839b2f9c15b41138bda24ec0e78c25039a044c40541cd80860b5c57f4113839a2d842578bf509520544612811315fe03fc2a64113819209ec0748c5b0dee1d4c0898d8d057a05c41918135173d0736612827d0f4a07342548aff02a20b5c1968d8d0ea6316c0ec41578e8e) (ReplayFast.packedGroup 6 0x3b5c04c809f0076011c0fb403b800612fc00680191e1e009c74e813f1dae02cc00b8be900d9009e00b80030c8a12fc00c84d709c61a543488be909ba3c3c006813901263c4c09d8ed7016601046dd8e5f054a0a144ba828707de17ba00cc00d0272025c79b80171e7210b400180bd0c5604bc7988305051605bc79680191d3a024404a80931cd23cbc78984d90a320d2c371815903010066001800d027202f409783051e5a01a43158f310ade005c79c816f003239a404c8f13028200f476b4019812e3cdc00b8f39085a008c0158c00801b025c79b80171e72000c01180271d3a01940068f130132027c7348f2f009e00ac01d803f1df6015c6678f0f014a018c0388f3100321b4a02bc0570dfd018e04f8f2f013239a400180230c5602940a685c702023b5a01dc0171e72000c0b4816d02de3c3c77d8f31058228b2006c0271d3a025c79b80171e7210b400180230a32058c0068f3100763bec02a8f331df2140c3de9023143a018a02ac4030fae1fda006c0171e72058c04b8f370a3205c40138e9d000600340be828906963cbc04d82cb007f02e485a400d802e3ce40b180971e6e146421680230e1e1c5c3dd86fb0a0a110c34f83ff1e7a180c79a85cf0ade0032013c0971e6e005c79c842d0006024404a80931cd23cbc789804f0a32058c01b803b1e620d2c12882890e1e1eec31b8503004e3c3a01dc0b9058203da01bc0971e6e005c79c80931e2614640488efb05960acc38886cb0111005e0018023012e3cdc2468a451e26036441f8f33007639a405a8b2700621b1c36486cd002e1ae437180551e1e00dc3fb8b8d02fa3a7428a80950a163cbc25f834b02423cc405680b6806f1234289803f1d3a291478980551e1e04ec76b8041000602cc41f8f33007602d401180971cd22c9c3638773006e3cdc25f83e31e6a0dc44ba80da80ab20fc7998023012e00ec05a8e69164e1b1c3b9803700063cdc05e81311dc602c201fc83f1e66008c04b8a45007602d47348b270d8e1dcc01b8f1300063cdc09e80551e1e3cd405e8131097e0f8a01dc037148a3c4c00180911d3a00ec09e81411e1e3b5c543803d807a0a4a01dc83f1e66025c79b80911d3a00dc001848d148a3c4c06c87f70da6005c01d80fb0c56144c77d87811e1d00ee04b8f3701223a7441f8f330fee1b64371809b1e5e00dc001848d148a3c4c06c86430c72374c6ea8f3106c20d2c4d6817b041200ec77d80e9132900de41f8f33148a3c4c01180971e6e04e401b803f013602447978e9d1b3e100c3fb8fbb0dba1bec08c8f3d01ca3cc41b0834b07a62e6a01fc0371e1e04e441f8f33000612345228f1301b2008c04b8f371cd202d4593803111021b1c3668b8d1d3a005c371809502fa3cbc28a834b0a163cc425f80fb024202b477d4037827220fc7998003091a291478980d90c8618e43228023012e3cdc6e980371cd202d40278b2711021b2c74e809500f201ec79786551bd23cb479a842b035d00de09c883f1e66000c2468a451e26036432186390046025c79b8dd31baa026c0488f2f1d3a00dc20187f7014a1b6436d86dd0dc61af437d81191e7a0394798834b04a205fc1358439041200fc35d40d982c2057c79880b781f63bea02ac14100a902d6522848d0006190c31c8dd31baa082416540b1897e02c2052c0030c8618e43228dd30446089c05240b187c63cd2052c6551e590226734802300b901b609c818301c5018e76b81830166069202ac0b11dad01260ea8f0e8007000c6e98dd500aa012474e8091012a07fa024cdd51ba6000c02a8f3b107e3ccc2468023012e3cdc20180631e5e027c04d8e690092022479e806d0c09022621780d880db3ccc04b8f37080601b400180231ba637542bf80891e6a10ac1bc844280933c4c3c8878f0d961ae402481fc8113133c379837711f6142a031c003107e3ccc04b8f37080601b46ea8dd300aa3cec246802304c2185c08983d31cd20294031851d0a160b0c2178f351e7a3184267857e80ab12341e880b48007025c79b8dd31baa3ce421680030a323c4c04c8093013e39a474e8f2f00aa018c1e88089016b086c1d9408987a2124c24587f480c7008c04b8f371e76131c30b8d2880ab000c04b8f371e72146478980931d3a374c6ea83fb07fe100c79a8f331cae2b6c18d83c680a30fec2018b9d06d63cca013c48118c9000e04b8f371e7210b400180271e6a0dc402a8e9d012202547348f2f04a609340288f3d1e5a1e445ce86cb081e02da02acf39012e3cdc216802300aa1b5c36e86cb0df60144797809f01363c4c7348c990092042c76b40559e72000c0138f3506e20154734809b01323cbc7898253049a3cf47968b9d0b9e0fec622871f0b52138c78c8ed7016a065c07340558112025c79b842d0046018c797809f1e26015476b810b02821ff464c4063804601443c880578d96131a02ac0271e6a022404b8f37085a008c02486c70da21eec37d844307f6100c62380631e65012602a802300ae3262013c0971e6e10b401180490f221e3c36590750d72009c7978095013e026c74e8f131cd20ffc2d48c991dae015e3e082ca804f008c04b8f371ba637541288253049a3cc479e8f2d00ae3a741ff871f1e32065c0778f330096131c7348099004e07f478940ef87c61fdc25f84c102721ea4787402786d20f2c01383af1f02)))) (q (q (q (ReplayFast.packedGroup 6 0x16d46a784a9009e1f1c25781bf0b1200ec1e486a3154500ee54c803b1315013e01c82d70092353c25780250b6a06fc2d885890952013c5608aa7153a0d94548404f80720b5c0248d4f095e010401285b5037e12a4295804f00ae2a6454680770ced015e1e480791515013e54f8aa900ae2a4a023c03905ae01246a784af004a01042da81bf0b6216242548375025a011c1208a9f08222aa2023c6a3155611dc5514041804a00e416b80490b5602ac564403d89d21fba01cc047007a16ac01c80431692243401c803d00820b8403d804f008e162402184a9095e01642d885ab16462d2459f878903762d1c0d6806113e901ee02380430b562bca02cc5ab1629013e01c804105ca011c02781eb0b5a073a027c0470b6a06fa01dc38106a230da01cc03d008e16d401e803b009e06fc25784a9008e010c2d8803911422d0a01cc0470b12010c2958039164a2c640888dae8073010c01c804307922292027c03d009e02a4324804300b20fe40524059808e16d42d880430b4a06fc02180d300f62cf4583837f00b101ee02181bf01a601ec3518b0e81a72cec03d8b0a8153013c01e864900820b8402380430b6a16c40df80a9132a2bdc57880d315d201e61bf85410e7601e2054c047007a16d40df85b1008612bc06c899f1342268c054899881b300f425780470b6a12a4021879b030e07d407e80ad820634fc1d6404f807a010401d8047008616c40278b45008e16d40df80d90952010c25780ad165103660218b52809f011c2da81bf0b6212a4170804301b214ac351829f164a12bc58c80c90702013a06cc04315e221144cf40a5814a268a01ec04300820b945a8804105ca00f2020c04700860364531804114ae16d402440d98f060122020c043008e353c02485b10952010453084af14b60f2452c4097812e353a05ec5ff0b7d02ee1f885d88173178433f8ddc816f12841f440b58536353a059cd551aae1a5a04ac4810e1213f404a40b185de41c400c40af882a1152056c3c9163902ae3518acc81530e0402c40a58d4a267204fc0ed0759026e400874705461aa441c4097856e0f5204ac4f713a501de087807681270dd400e8d8e811f0df420c405f8306129402f408b8086141a03fc07f1ca1022605d8cc880ff19fc045407b8b1e0e4201ac675006901e62c9895c80ef16641e14075818a405a039c2790615007e0e0801f002101c63518112806319a46d2402b805600c475b406f895a0fd2036d01d20a5018e1c7893680b316642a4405791462f842a0403f89d20db201ac03f006901564e2806f163501466848e2906fa0542027c65d08b22a6a024c18311250096023804905ae009482b4049804a060c6a74047804a00ee01d804310dd01060c18a66807f010c06689148077010c35286af16a500de0c98395011d009601b8025069a25e402181830d46246a01bc043134a060c01b803b0952224a01dc03709520b5c01f403783060d3401b803b05ae2b5401b834d00760b5c5d4403f80862d4401ec043121100ee021834d006e265a01cc6a3165100de6d484e4806b060c057403381220382012c5f7096612bc012869c802719d4021801305a900a6278831f00fe00e412440278efa066a011c20d005e0dba00ccc6718d1005e18f8912801b384403940038dee0452000c0030c72006478980011d3a024473480270272003408581591dae0a0c02080a8801b000474e80911cd2013c04a8f2f002e3ce400c8f1302c6025c79b8519001a10b4001802300663cb4014822300ba099c36386cd0da23cc437186fb031a06043cb8f0f04ca18da019c04f02c610b43e281ae8053000474e80911cd2013c04a8f2f002e3ce400c8f1302c6025c79b8519085a000c32186390c8a374c0d182170caa0bfc7878f3100ce0d2c50c402780023a7404a8f2f012239a400b8f3900323c4c0b180971e6e14642168023004e1c4438b86e30d961bec26c88091e5a3cec0198b271a0201647998f190052156411e81c48067000c0008e9d012239a404a8f2f012e3cdc00b8f39085a00647898163004e1b8c26c8f2d034600dc05c810b02b23b5c14582830082085c03c80da804f000474e8037012a3cbc04880171e7200647898163012e3cdc28c8003051205f41a58f3105820562000c0171e72006478980971e6e1464216802300ca009c221878f0f1a1e4c35c86e300660a240398001006a00ac12d8f191cd207bc797826300ed00ce0198ed700323c4c0068139027a0122013c0971e6e100c0138f328067025c79b80171e7200647898519085a008c019814100aa3ccc01387d700e5009e00680971e6e0fec1ff8df51e69006600b8f390006024c04f8e9d1e5e006476b80270dfe00ec1118227014a3cb478781690346085c09f80ab023d00ee01386d701263a7404c8e690056003404b8f3713de0d3c03a8f331e6a0fec6fa402780323b5c0498e9d013239a400180230d963264080803f1df5006600680171e72126c7878169000600640cc80931d3a019404c8e690056027c79780971e6e005c79c842d0046131c60086c904a2094c12686b91e623cf4796846305fe085c2e78223069e3cd200cc0931d3a019404c8e690056027c79780971e6e005c79c842d00463c642638c0104561b24129824d0d723cf4796834f00ea014479a400d897e003400c8f0f004e3a7409e813f1e26) (ReplayFast.packedGroup 6 0x12bc0a8835717f102162f68783037e16c405e407d8bda1a14089800900e21abc60684a9009901ee1f582910d69011e52680470dea3a9a03cc23f070e001203bc0950e1201f44e4400b8e8e0adc06184f10ec20c640848ab7030e103c00580d080db19d46f786a9001e010c03687ab0cf501b600780430d421aa44bd867b0306225403684a118f101b6064861c80d7192c2444039807237b2034c0cd0fb9019e352804e80cb1a8c0274061809e1a940bc405982e6270a01ec6ab0079015e8388b2a80a7251c58889b901623142027c183156a014459986fd1982013c60484ab096241cc641405183062ad437e8cc1009e30240218abb178a03fc25884ab16fa318c6418e0312bd013e65f804f0d523302027c18312be009455a83b7009e320c0288c6308b203245898bc50f0612d465a8cbf00a61d1c62d82b704f62df407f8b3280a719843d387d5090e070c0748cbb00362cca028c4af03a1013e4af84a5009e32bc0c18ab518c60e0471487830f3e32fc3b58cb4809f19a40e540498192055a023ca4d046e08a479140418ae216da010c183016e008201ecd4f112202d2014c0c3005100ee00e867a807300ec3f4803880771aa401cc03b00722104475403b8d4e00e44418841007300e401d84b3095e002401e8319030e13ac019804700d2132c0298683045e391c1f0403d807200ec25980090082218402c803d096600242548049062e015c028804e8093019c0328825102601244214059909e08ba028c649028e0ea402888111caa2072028c06700ca03245c58051106a1e8c3868b5880af13a43ec404f80ce01944178817113a01263ce8b58808300e401d84af09660024033806510b220644188025009100f62598009095e019c032803d10b22064012804110620126062804910e603fc7d48866808312cc00484af0446015a01ec4b30012218425484b3001200f411184af0082015c4084041895212cc004803d044612bc0328069004a0324024823100821e8c3a79065009e015e18c818709d600cc023c04700a7051c49f404f905603fc414404181922e2c25984a90c9201446848040808f01a4117829907c1010645c88bd106622742f1855a807b00f438387490df2010406584750c4a116414e8025103501067118daf10b500f6033806516b205240638e22807701044744039807600e401e818300ce011c02780531032129440d845d09ee29943d9877b09061e0c46e4053809e3f6c0a3806b00ce014c7aa8b931182129445b40538c92019c03580650f661ed43dc877b0e521c343b480750f161e0c46e805700b2014c252883110e6222c1fc889b0876102202cc45d09ee120a02bc06b096212ac43988ab01fe01b44334053915621d40428832809f051c033806b00d22b8c4718b8b0f6a0dec39c804f1c46031c413805310ae1f1c1ba8b0510c6217c2e28b5711b9014e035806711c60df47fb885510be12ac029885b00da214a027c06b00ce2b8c3dc87690f6a1ca43d986f917161924032904d01961e2c40a881107f2205c57a8822808f1924032885d103a009402388b9094a12ac456888f028e0324024887901fe21ac0278125113e28dc41a404f80d6019402c4049987a1e2a023c81d004a21740338069008e22b4258888f009221e43c588cb0ec61d943b381a90e921ca439c870b056e01d406188350632013c6ef8a2b11922c14462404f89de01ac032889f0876101c0a3837b0fce18f423f404990ba20740128047115a1a0c07f886b05de20d40a387e6808f37ec70187a310f21d3c07f906510d500ee01c88d31186011c45d845d00ce01ac0c184c91a9e1ee43b4878b00760f52023c1e9094a011c6a7403b91aa03fc0c1886d1a9e00ec45d84a5008f006440f80c9171500ee03385011852207a01cc03b0092207c02480390306192402780470ab61a9441d404f861a051c78f8d9d09c63f6c02786a5116d013e033806501962d6438386f908f2342402784ab1035013e0478816809300e40c180ff0c92019c03280250092051c78f855b09c6013c02b84ab00c205d406381430e0e1d2437c8c3708ea189414e885506fa215a030c06b00ca209c416882f0192016621d837d08f240fc203405780ae20ec41388331bfe20a202bc06700ca05d406381430e0e1be4684885b024a21a2027c06700ca353c4368fa9106d012601c8183061a01240278018809300e40c180ff061a1924024804f828e3672024c06510b2219c0a381250ab620c201cc183109a0ab442686490072051c2ad8d4f00ce01943c587670e162d64351883a807300e40248d4f11aa006443687210f16129419687631176207c3aa80251b1900e64268039009e3f6c021806700d601a43c588cb0ec61d940d487490e521ce415b8b090186015c61a8b05115222dc51588da80af1a0445884a50099013e03580691a9e2354467878b1afa30d201cc66b0086019c03480491a9e006446584e10072083c42340498d5e2132023c183028d010635188ec807b1a94476403b91da1a944694039835a072c466402580720b5c5e7802500720b5c0248d4f09520b6c2da85b1037e010401d8a7f14f629d425783c914e500ee023803905ae012401285b1025a00e416b80491a9e013c01e830d095e010433180250b6a06fc254852b007629b454f8aa904fe1cda01dc0410a56009401c82d70092)) (q (ReplayFast.packedGroup 6 0x34766818b0072026472d4039876e406c6ad403583060034247402b80c200360068005005500be000803e801b003407f8043006a00bc1668bd100e201945bc89d118be15ec656402f801a129401a802f1c1a162407f804304320b3401c850d008a012c03b80408097013c0c180c500ce025c6528ca30e961ccc16840458a1a010c0a780419c3a017a01cc06712ad00d60c18d4f005f060c0278569001a010c07f84af096601c4166802f0306037c254802d1aae0132017c1831c4625641d389470af623ca016c0c5019226e2015ccbd001a1a8c028400d80ca00340028cbc801b060c0328ab100ca00342548c7f00ca256c015806520e22cba015c065001a12bc62f400d801a01c40c1802b094a19a40338d4f13962cac00c895704f6009406b8381005d00ae016802b009d00be0e58ca2805b31f43578c7e80571a940c18d4f13962cac4ab827b004a1444074874503a61d440b8807d1b1a0f541918134801b12c425984ab001a014c027802d0d4a00ac4ab400d83060032016c6a518f900ae3528056804f1ac44ad40238d4a32a2006c4b31a9d0016350804e800300d4002864b0c9a003470b802300e200041dc8e071c25000601180951bfa001432586490002387a011c3d3000900060f985b71b6e07b42b28001031e024469c400d813a001604a800500e20034053400792f6032463c4005814a001c05983b700460034325864d07760efc0028de11bb20e6c4df85cd02ee0fec6988db11bca094c30985d0800b0eec0028393015219342e640058046093c1dd83b7001a025432586490c9a07ec2db80051b7a0da44df8177107e01044a88d2d1b9637146b48d4b085e05b417d40058aca093c1dd83b70c92193470a871d1fe23fec35c86c7200e00142b884b9008238dc2468d79085e00e471940058c9619341cd83fb0e3e1934327864b04aa0e6c346868b137e0fb4002849502023492011c035012a37f2006c0070166009c04a80a5001a192c32482010b6e0edc0158f57006a37f46db8deb00b6008c0228e208057192c32485b7076e02540218dfd1b6e00ac0168223044a37ac7b181d91a8900b64d886cf0d7a02546fe802d0d5a09ba015c64b0c9216dc0218db7012a37f41db802b008600b604a86191bf900ae4d886d10df61b3c35e802f0c961924327883919c206b4629826f011a362a013c0a5001a001c04a802b008637f40f380431c3e02141c981950c2e012c111864f0c96192401381a90c5a1a2c18e802d0baa084c101823d172a34e41948595098d012e324864b19c21a34326868b0c9e30e411f8e1308521efa016c6490bfe0c44710402b832a079c006809503c100360528577000e0034111804b005a391401585831c9d00ae32782530c2609a403f873d1b921b2c1c9805d004a387a006c1db009600b4003868d0c961a3c324864d0d16193c03c85770b0639147278253085e184c03f8dc9072630e411f83871c3e00ac71a8d47085204740998c5308060034009805480ff184c129864b0c9a016c1db83bb1c6a0e6c4df83fb0ba2351a02dc02f0c92193c309883904a6192c629805b035a1b4467086fb0d56112203cc04b005a001c32586490c9e346c68a857303ce34746868d030c2604cc00984c4809700b404a85771c1100b604a802d006a37f2016c007005a183430b85831c9100b601682530aca0294003804b076e02ac2c18e20805b1594052800700960edc05581db03ba193c04a85890c96080403f87770e321cf4368826900b6131c111802d00f101fe1db85650b3e168403f82d9025606140478abc8157192c324864f004a04cc02e8013020e1b3a025c64b0c9a01c405583bf1c621eb42c1839b137e012c72483fb1a82370412985d0810b18b4345800f03c60072003c3cd010a02f400380950402399c0fb40bd817a0254381833e817b19243268cfa810b0f34324864d097a149404a868f06be0212020c6490c9a125425c4007806a001c709804b0c9619341e287ac800f192c324864d0c9e031c00380bd0081001e68680071c3e0ef41e68070800f001c063864b0c9219340f38001079e16dc25c85651c4218c4240848d092a386c1e08d73086a075c19f8e0e818f025434782ea817b0b8c0ef83811afe01c2020c64b0c92193432782e303be0e0c4834007812a192c324804103fe160c0ca8d2b0086387c1e680068083192c32483cf008102ce01a8e1681570ef41dc8d14815300d470940a5806a3432047cda30d1a1a3c3458d0d011e042c59c80b2806b193c012864b0c9200d464a408f811e35ca04ac2770109023e68681051b4502163248d4480ff166c09584a700e101f632e832d1f6101c603885ed0f06307408989330bda01f416685ed0952054420c84af0306044c351808e80fb060c37080850bda01f403f84f3022614844994085829617b408981bf0d4624cc544840b095e0b4c20c80c917f101f6038807d11b22e8203ec07d022602142f086c080fb00240898473022617b43c1855f00fa044c48080950296044c0df827b0f6e13d204ac07d037e044c2f68783010a17740e58afd0cd217fc7c48094810b01f408985ed0f0616e404285891f1206fc2ff85f70cd21c5404ac15100fa106407e873e811f2fe462c8714810b044c35181bf0b7201f42f68009010a052c5448b030a5a09ec6c48a150bce2fc43578c0d0952) (ReplayFast.packedGroup 6 0x26f44e3827d006200b44704023805a1caa010c1830002353a00fc175022900763c1800680371a8c4c440178182301a009c0070f0612c405b83b280233c0c22a400381920124001400584e208440d98004800f37bc0008d44800b0c5c3e940018022001c13b8183004a00040c4830f09e60d84186832311263f4c0028341039a006c1038280802312a4259815c80030004007c18303620cc2000c4af0186003c25784a109ce2adc0c38319012205546328000801f001c00780c5095e06aa007c1830f9d002e1dd8070801311040384001800211ea003c001192900160c880019a860014000800703b20022003c8f700010016136800103060014250804d0d120c3a002c001001212b40008009000a128c0004005869a13b40008009001e018c33d88010e8e03e40d4818300790006002801f0001001613686a1000a00740038553069a19d43548d4503b2002c5a987850352186a002c00711a200042a9834d0cea17743548d450022008c0ec80cb09be2d4c4538004802319d43548d4502ce2792003c6a9000e002c0d48553069a1e145a98f090e9e201c01d8001172e294c003800b038e06a446885530cfe17740dc83db1a86059c4f280cb034200140088037189a02040868700800f154c1a6806d10021d1c3548b97000e0ada000c0010fb9003e33a853d0003004c015801700a2150c00780dd058a00840158017001e03742778051063e01b440087c9000200a401586ef04da1ebc013400f835200bc028802b017206a4014802b05b2003c03688010f92153c1bf8071095a0b64007806d10021f242a586230e8e060c05a402f83060074162806d10021f243a3804a80430104010402b858a234403688010f92003c00b80510cea350c0148539035203742eb8dee80531adc00bc6751a8a005c3418032802f013c271868100a2179c01f8017005200d43548c96802f00a402784e30d02154c14b82c500da20043f087c9001e01442f3852d1bae363c1bd81a9037a1ab400b8317064200e2014c04f09c600bc0388553058a01b440087e1064e1d1c3e487ff001e014432b88a300561a84014852d1bae363c1bd81a9037a26ac5a78ccd138100a6350802b006a154c162806d10021d843a380510d5227840148b8e80571a84027805100a6138c34085e704461ab435583d5002e00ac5074053858a01b44008327005e01c44518657009e138c34085530e8e1f243ff800f00a2179c13e82b70186014c2968dd70daa0dec22b8f0b002e0c5c45f4053858a154c007844f009e138c01a80510bce1a043568017062e24ba027c0350aa60b1403688010f621d843a387ff055e0fec028800500a600a402a804f08ba14b429786a10d5a278408d8fa5165a081426484ff02de095c19a83e520ea1db202ac553058a01b4400874700a61d84028802900aa02dc35489c70aa60b1403688010e8e0adc06280b70d52255202ac2c500da20043a3855300a60adc3b0805100520c9c0178071000a37c404180c50d42254a029c6a10d522e5a01ac6751a8a19fc019c051005609b2017c051005e154c162806d10021d843a380290d421ab401a803300822d72017c553058a01b4400874700a209b402982b70d521a840178b9680a701bc2a982970a5101467e68d43019a003c021806d10020ae42a9401383061aa4009404f8cae087a025c2b5012501160e489d48083010404c84f2808309c418c89308057179c274802a807f160400b403980722ed2014c2f7056e06a401440398d462eda000c001122500de00083a8806b00041f3403380023af2015c0011f05008e0008de2802f000434b40158002191a008c0010a6a26bc043894105fa065c2378adc801319d46f784e70012060c250809e8013002401185dd002a002c0c1801700660c64008855920160e2c2778c85019e00d481e81290055004600080150012008c01981670bba14d433f84ef0016060c33a849908be0354067801111fe124c0cc829500f6090c62382f8806719d434c800900660e2c25083ac806700240058465001212840118499126e19d400581a9134a060c6c080c30b4e026c28440178002008c27780168047060c4d2800b003a06a433a86a10d52224c3c2861b16a5005600580090cea178c1ca80150d421aa441080231a8633cc51987e71fa62e5c10382b107c1008e2f1867f00461f9c34c4023806e1284008c2150765002e6a18009004626940c18319002213c42f189d70cea1a8435488931bde20840a281b51ece18bc3c28b970c7e079433d800b1001008e44c8008801b138c002400980d2350a002cab900ce3eac0b2800d000a0c640c38023007213ac25480fd095e002401980ac804700143c18023009e1a8c6594023809e001455c82cd01fe060c021800d0d4632b45588b79007e175c011403f807201c451881ad011100e6027800509661a945d64035862613bc5408127036d00ae29a85dd1ab202ea002c0051271009e2568070801b00ac0068027125100b61c08070805700b4038802b0966003471c402d801a00b451d86ad001a34da016c02b095200b401c84af007e05cc4dc803520e2266c166821913a227341e489ce807f00ac254802d007212bc01a8183004a003445f907100922bb43ea8e0d059a08642c48bc1009e2eec1688bbc8073003402c8bae805b00d401584af005a060c06f84a9004a))) (q (q (ReplayFast.packedGroup 4 0x5ac830858900060074010802d08f21e7c3918dd71c5a003448c890312e609ec2798271000a0ce404c81a9058d003600981830362002c0b584790f461d3c006870d0042000c01280750a2203ac75f811713f22b940398b4a801b002c0008003036200840c18963004a0112005c6a3000e0024000801320c216c40d8818301ea002c01181528017000400e86af1995002600980011be5000e0038bd101fe004402180130362060c06f800f1dce005400480030d4a2e5a001c007030606c407f801301be2f440088043001e3b9c00a8009000212d424082cd004e355c706858900420adc3a686c50eb6000c0058ee508f2390c1cd8029144600343ec400b8012004c016800b003e253a001c0090042004c635896701d605d40058002802b001c02181b100260b345e880ff0002008400c8c0707aa03ac0168152801f004c007401181420004008834101460d82008c00708aa00440578413081a105c0d880430cd6383404e808b0fb2028c01585a30aa2069c17c8015043a006c05f812e805706c400981231da204bc10b802a803706c40c18013005615642a8804700d6251400d402b8362060c00981231da2396465b8945008e006a008c0070f06028c6838d75093a004200dc01b130d00a6010801302b6253a013c0070042060c00989a913b2) (ReplayFast.packedGroup 2 0x140188003000206c40108013001600644a78c5516320bbc4de400b80160004488400b80060004343800700160014009802100620004058891c8017001c0d88183000a009401080c90062000c4d08bdf138d001600081b10016005c0038001002641842d88153002600046f980070306004c0d880010016)) (q (ReplayFast.packedGroup 1 0x162598006800712a40034001800e00840048001019200142da81b10306004c06f80251dd2000c00e86090c0a3baa000c003000241043578003800e) (ReplayFast.packedGroup 0 0x40038003000a0eca003c007000600144b44001800221fa003c4af000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28763 : (runProg 6 (evenMask 217) (s28763,get4 s28763 0) p28763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h64 h72 h76 h79 h84 h92 h99 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s28763 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5231,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1931,Z5680,Z1931,Z1931⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6500,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z298 u69 69),Z4455,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1254 57),(R Z5351 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,Z5794,Z2189,Z2189⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6895,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z548,(R Z4780 u76 76),Z548,Z548⟩,⟨Z1485,Z5452,Z1485,Z1485⟩,⟨Z2413,Z5972,Z2413,Z2413⟩,⟨Z3446,(R Z7256 u92 92),Z3446,Z3446⟩⟩,⟨⟨(R Z783 u8 8),Z4927,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1726,(R Z5571 u127 127),Z1726,Z1726⟩,⟨Z2657,Z6232,Z2657,Z2657⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4027 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5270,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1972,(R Z5704 u127 127),Z1972,Z1972⟩,⟨(R u57 Z2945 57),(R Z6566 u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),Z4527,(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5380,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2269 108),(R Z5816 u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6976,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z621,(R (R Z4823 u76 76) u120 120),Z621,Z621⟩,⟨Z1547,Z5475,Z1547,Z1547⟩,⟨(R u108 Z2493 108),Z6030,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3503,Z7510,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z853 65),(R Z4963 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,(R Z5597 u127 127),Z1762,Z1762⟩,⟨(R Z2691 u20 20),Z6308,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4215,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1123,(R Z5300 u120 120),Z1123,Z1123⟩,⟨Z2047,Z5741,Z2047,Z2047⟩,⟨(R u121 Z2961 121),Z6672,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,(R Z4619 u127 127),Z436,Z436⟩,⟨Z1379,(R Z5405 u120 120),Z1379,Z1379⟩,⟨Z2310,(R Z5837 u127 127),Z2310,Z2310⟩,⟨Z3331,(R Z7043 u92 92),Z3331,Z3331⟩⟩,⟨⟨Z663,(R Z4852 u76 76),Z663,Z663⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5495,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u121 Z2551 121),Z6082,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,Z7641,Z3550,Z3550⟩⟩,⟨⟨(R u84 Z903 84),(R Z5020 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1839 u35 35) u44 44),(R Z5629 u120 120),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6382,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3756⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4303 u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1182,Z5321,Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z5766,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3032 57),(R Z6754 u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4709 u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1406,Z5424,Z1406,Z1406⟩,⟨(R u126 Z2380 126),(R Z5860 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,Z7122,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R Z4885 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1657 u92 92) u128 128),(R Z5529 u120 120),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨Z2611,Z6164,Z2611,Z2611⟩,Z3591⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5053 u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1888,Z5648,Z1888,Z1888⟩,⟨(R u126 Z2807 126),Z6442,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1038,Z5239,Z1038,Z1038⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5686 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u64 Z2883 64),Z6526,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4471,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1271 121),(R Z5362 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2216 108),(R Z5801 u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3199 126),Z6900,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z554,(R Z4793 u76 76),Z554,Z554⟩,⟨Z1496,Z5459,Z1496,Z1496⟩,⟨Z2428,Z5984,Z2428,Z2428⟩,⟨Z3455,Z7308,Z3455,Z3455⟩⟩,⟨⟨(R u72 Z804 72),(R Z4936 u127 127),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨Z1744,Z5577,Z1744,Z1744⟩,⟨Z2666,Z6248,Z2666,Z2666⟩,Z3677⟩⟩,⟨⟨⟨Z35,Z4063,Z35,Z35⟩,⟨Z1082,(R Z5284 u127 127),Z1082,Z1082⟩,⟨Z1976,Z5710,Z1976,Z1976⟩,⟨(R u121 Z2949 121),Z6584,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4551 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1337 u92 92),(R Z5387 u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 Z2274 108),(R Z5820 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6986,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z632,(R Z4830 u76 76),Z632,Z632⟩,⟨Z1557,(R Z5480 u127 127),Z1557,Z1557⟩,⟨Z2507,Z6040,Z2507,Z2507⟩,⟨Z3519,Z7533,Z3519,Z3519⟩⟩,⟨⟨Z864,(R Z4976 u120 120),Z864,Z864⟩,⟨(R u99 Z1799 99),(R Z5614 u120 120),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2700,Z6328,Z2700,Z2700⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4239,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1127,(R Z5306 u127 127),Z1127,Z1127⟩,⟨(R Z2055 u8 8),Z5748,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6686,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z456,Z4635,Z456,Z456⟩,⟨(R Z1388 u92 92),(R Z5409 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5844 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3352,Z7060,Z3352,Z3352⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4861 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u64 Z1613 64),(R Z5500 u120 120),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6100,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3566,(R Z7696 u92 92),Z3566,Z3566⟩⟩,⟨⟨Z910,(R Z5028 u127 127),Z910,Z910⟩,⟨(R u99 Z1847 99),Z5634,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2755,Z6394,Z2755,Z2755⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4335,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1205 u8 8) u20 20),Z5332,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R u121 Z2123 121),(R Z5773 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),(R Z6808 u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z503,(R Z4723 u120 120),Z503,Z503⟩,⟨(R Z1415 u20 20),Z5432,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u126 Z2388 126),(R Z5865 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,(R Z7135 u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4892 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5537,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2634 u35 35),Z6178,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3596⟩,⟨⟨(R u84 Z1002 84),Z5198,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1897,(R Z5652 u127 127),Z1897,Z1897⟩,⟨(R Z2821 u120 120),Z6452,(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3975 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1056,Z5248,Z1056,Z1056⟩,⟨Z1960,(R Z5695 u120 120),Z1960,Z1960⟩,⟨(R u64 Z2887 64),(R Z6536 u92 92),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),Z4487,(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨(R u121 Z1279 121),Z5367,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2222 108),(R Z5808 u120 120),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3207 126),Z6926,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z563,(R Z4801 u76 76),Z563,Z563⟩,⟨(R u126 Z1535 126),Z5465,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z5996,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3471,Z7337,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z817 1),Z4950,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,Z5582,Z1753,Z1753⟩,⟨Z2671,Z6272,Z2671,Z2671⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5289 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5725,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z6610,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4575,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,(R Z5394 u120 120),Z1346,Z1346⟩,⟨(R u108 Z2282 108),Z5828,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6999 u92 92),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4835 u76 76) u120 120),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1576,Z5486,Z1576,Z1576⟩,⟨(R u57 Z2518 57),Z6050,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,(R Z7588 u92 92),Z3530,Z3530⟩⟩,⟨⟨(R Z885 u20 20),(R Z4990 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5618,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u84 Z2707 84),Z6350,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4251 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5310 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u72 Z2071 72),Z5753,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3018,Z6712,Z3018,Z3018⟩⟩,⟨⟨Z476,(R Z4663 u120 120),Z476,Z476⟩,⟨(R Z1392 u92 92),Z5413,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2334,(R Z5850 u120 120),Z2334,Z2334⟩,⟨Z3359,Z7084,Z3359,Z3359⟩⟩,⟨⟨Z683,(R Z4866 u76 76),Z683,Z683⟩,⟨Z1623,(R Z5506 u120 120),Z1623,Z1623⟩,⟨Z2589,Z6126,Z2589,Z2589⟩,⟨Z3572,Z7834,Z3572,Z3572⟩⟩,⟨⟨(R Z940 u20 20),(R Z5033 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u99 Z1852 99) 108),Z5639,(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨Z2764,Z6408,Z2764,Z2764⟩,Z3783⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4377,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1219 84),Z5341,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2131,(R Z5782 u127 127),Z2131,Z2131⟩,⟨(R u121 Z3060 121),Z6886,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z518,(R Z4736 u76 76),Z518,Z518⟩,⟨Z1461,Z5437,Z1461,Z1461⟩,⟨(R u126 Z2394 126),(R Z5869 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,Z7151,Z3425,Z3425⟩⟩,⟨⟨Z758,(R (R Z4897 u76 76) u127 127),Z758,Z758⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5548 u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u99 Z2645 99),Z6192,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3610⟩,⟨⟨(R u84 Z1009 84),Z5209,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5662 u127 127),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2830,Z6464,Z2830,Z2830⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4011 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1071 u87 87),Z5264,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z1966,(R Z5699 u120 120),Z1966,Z1966⟩,⟨(R u64 Z2898 64),(R Z6552 u92 92),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),Z4507,(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨Z1302,Z5373,Z1302,Z1302⟩,⟨(R u99 Z2232 99),Z5812,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u64 Z3219 64),Z6953,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z606,(R (R Z4810 u76 76) u120 120),Z606,Z606⟩,⟨(R u126 Z1542 126),(R Z5470 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2463,Z6020,Z2463,Z2463⟩,⟨Z3488,(R Z7491 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z845 65),Z4956,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R Z5586 u127 127),Z1758,Z1758⟩,⟨Z2678,Z6292,Z2678,Z2678⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4111 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1106,Z5294,Z1106,Z1106⟩,⟨Z2038,(R Z5735 u120 120),Z2038,Z2038⟩,⟨(R u121 Z2957 121),Z6628,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4591,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5400 u120 120),Z1358,Z1358⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5833,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3320,Z7024,Z3320,Z3320⟩⟩,⟨⟨Z652,(R Z4845 u76 76),Z652,Z652⟩,⟨(R (R Z1600 u79 79) u87 87),Z5490,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u121 Z2542 121),(R Z6062 u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,(R Z7594 u92 92),Z3545,Z3545⟩⟩,⟨⟨Z897,Z5013,Z897,Z897⟩,⟨Z1830,Z5625,Z1830,Z1830⟩,⟨Z2719,(R Z6364 u92 92),Z2719,Z2719⟩,Z3741⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4275,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u7 Z1145 7),Z5317,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z5760 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z6733,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z486,Z4687,Z486,Z486⟩,⟨Z1398,(R Z5417 u127 127),Z1398,Z1398⟩,⟨Z2345,Z5855,Z2345,Z2345⟩,⟨Z3376,Z7107,Z3376,Z3376⟩⟩,⟨⟨Z703,(R Z4877 u76 76),Z703,Z703⟩,⟨Z1640,Z5517,Z1640,Z1640⟩,⟨Z2602,Z6136,Z2602,Z2602⟩,Z3583⟩,⟨⟨(R u84 Z945 84),(R Z5044 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1864 108),Z5643,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2770,Z6418,Z2770,Z2770⟩,Z3795⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4391,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1235,Z5345,Z1235,Z1235⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5787 u120 120) u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u64 Z3089 64),Z6890,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z4749 u76 76),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5442 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z5956,Z2404,Z2404⟩,⟨Z3437,Z7199,Z3437,Z3437⟩⟩,⟨⟨Z777,(R (R Z4901 u76 76) u120 120),Z777,Z777⟩,⟨(R u65 Z1704 65),(R Z5563 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2651 99),Z6202,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3656⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R Z5219 u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5671 u127 127),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2848,Z6488,Z2848,Z2848⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R Z5232 u120 120),Z1023,Z1023⟩,⟨Z1937,Z5683,Z1937,Z1937⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),Z6512,(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4459 u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1265 121),Z5355,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5795 u127 127),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6896,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z549,(R (R Z4781 u76 76) u120 120),Z549,Z549⟩,⟨Z1487,(R Z5453 u127 127),Z1487,Z1487⟩,⟨Z2423,Z5974,Z2423,Z2423⟩,⟨Z3449,Z7280,Z3449,Z3449⟩⟩,⟨⟨(R u72 Z798 72),Z4931,(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1729,Z5573,Z1729,Z1729⟩,⟨(R u99 Z2658 99),Z6236,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4039 u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5274 u120 120),Z1076,Z1076⟩,⟨Z1973,(R Z5705 u120 120),Z1973,Z1973⟩,⟨(R u57 Z2946 57),(R Z6568 u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),Z4539,(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5381 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2270 108),Z5817,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6979,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z624,(R (R Z4825 u76 76) u127 127),Z624,Z624⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨Z2495,Z6032,Z2495,Z2495⟩,⟨Z3505,(R Z7512 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z854 65),(R Z4965 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5601,Z1763,Z1763⟩,⟨Z2694,(R Z6310 u92 92),Z2694,Z2694⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4219,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,(R Z5302 u127 127),Z1124,Z1124⟩,⟨(R Z2052 u8 8),(R Z5742 u127 127),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2962 121),Z6680,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,Z4623,Z440,Z440⟩,⟨Z1384,Z5406,Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5840 u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3333,Z7045,Z3333,Z3333⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4856 u76 76) u120 120),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1606,(R Z5496 u120 120),Z1606,Z1606⟩,⟨Z2560,Z6084,Z2560,Z2560⟩,⟨Z3551,(R Z7650 u92 92),Z3551,Z3551⟩⟩,⟨⟨(R u84 Z904 84),Z5021,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1844 u44 44),Z5630,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6384,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3757⟩⟩,⟨⟨⟨(R u84 (R u72 Z186 72) 84),(R Z4311 u127 127),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1184,Z5322,Z1184,Z1184⟩,⟨(R u121 Z2117 121),(R Z5767 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6758,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z491,(R Z4711 u120 120),Z491,Z491⟩,⟨Z1407,Z5427,Z1407,Z1407⟩,⟨(R u126 Z2382 126),(R (R Z5861 u120 120) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,Z7127,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4886 u76 76) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1658 u92 92) u128 128),Z5530,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨Z2612,Z6168,Z2612,Z2612⟩,Z3593⟩,⟨⟨(R u84 Z997 84),(R Z5054 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1893,(R Z5649 u127 127),Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z6444,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1044,Z5243,Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5690 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2884,Z6528,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z315 7),Z4475,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),Z5363,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u99 Z2217 99) 108),Z5802,(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨(R u126 Z3204 126),Z6920,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z557,(R (R Z4796 u76 76) u120 120),Z557,Z557⟩,⟨Z1498,(R Z5461 u120 120),Z1498,Z1498⟩,⟨(R (R Z2449 u79 79) u103 103),Z5988,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3456,(R Z7310 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4943,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1746,(R Z5578 u120 120),Z1746,Z1746⟩,⟨Z2667,Z6252,Z2667,Z2667⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4067,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,Z5285,Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R Z5714 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),Z6592,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4555,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1339,(R Z5389 u127 127),Z1339,Z1339⟩,⟨(R u108 Z2276 108),(R Z5822 u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6990,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z635,(R Z4832 u76 76),Z635,Z635⟩,⟨Z1560,Z5481,Z1560,Z1560⟩,⟨(R u57 Z2509 57),Z6044,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z7556,Z3521,Z3521⟩⟩,⟨⟨Z873,(R Z4978 u127 127),Z873,Z873⟩,⟨(R u99 Z1805 99),Z5615,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u84 Z2701 84),Z6332,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4243 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,(R Z5307 u120 120),Z1128,Z1128⟩,⟨(R Z2056 u8 8),(R Z5750 u120 120),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6688,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z459,(R Z4639 u120 120),Z459,Z459⟩,⟨(R Z1389 u92 92),Z5410,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2323,(R Z5846 u127 127),Z2323,Z2323⟩,⟨Z3353,Z7067,Z3353,Z3353⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4862 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1614,(R Z5503 u120 120),Z1614,Z1614⟩,⟨(R (R Z2582 u54 54) u58 58),Z6114,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3568,(R Z7742 u92 92),Z3568,Z3568⟩⟩,⟨⟨Z915,Z5029,Z915,Z915⟩,⟨(R u99 Z1848 99),(R Z5635 u120 120),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2757,Z6398,Z2757,Z2757⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4339,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1206 u8 8),Z5336,(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R u121 Z2125 121),(R Z5776 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),(R Z6846 u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,(R (R Z4727 u120 120) u127 127),Z514,Z514⟩,⟨(R Z1416 u20 20),Z5433,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u126 Z2390 126),(R Z5866 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,(R Z7136 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4893 u76 76) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R Z5539 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2640,Z6180,Z2640,Z2640⟩,Z3606⟩,⟨⟨(R u84 Z1003 84),Z5204,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1903,Z5656,Z1903,Z1903⟩,⟨Z2825,(R Z6454 u92 92),Z2825,Z2825⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3983 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1058,(R Z5255 u120 120),Z1058,Z1058⟩,⟨Z1961,Z5696,Z1961,Z1961⟩,⟨Z2888,(R Z6538 u92 92),Z2888,Z2888⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),Z4491,(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨(R u121 Z1280 121),(R Z5370 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u99 Z2223 99) 108),Z5809,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨(R u126 Z3208 126),(R Z6936 u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z569 u44 44),(R Z4805 u76 76),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R u126 Z1536 126),Z5466,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6008,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3472,(R Z7413 u92 92),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z823 1),(R Z4951 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,(R Z5583 u127 127),Z1754,Z1754⟩,⟨Z2672,Z6276,Z2672,Z2672⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4087,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5290,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5730,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),Z6618,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4579 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,Z5395,Z1347,Z1347⟩,⟨(R u108 Z2285 108),(R Z5829 u120 120),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7000 u92 92),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z4837 u76 76) u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1577,(R Z5487 u127 127),Z1577,Z1577⟩,⟨(R u121 Z2535 121),Z6052,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,(R Z7589 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u84 Z891 84),(R Z4999 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),Z5620,(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨(R u84 Z2708 84),Z6356,(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4255,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5311 u120 120) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u72 Z2074 72),Z5757,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u57 Z3019 57),Z6713,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z483,Z4667,Z483,Z483⟩,⟨Z1393,(R Z5414 u127 127),Z1393,Z1393⟩,⟨Z2336,(R (R Z5851 u120 120) u127 127),Z2336,Z2336⟩,⟨Z3372,(R Z7085 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z685,(R (R Z4867 u76 76) u127 127),Z685,Z685⟩,⟨(R u64 Z1626 64),(R (R Z5507 u120 120) u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2592,Z6128,Z2592,Z2592⟩,Z3574⟩,⟨⟨(R Z941 u20 20),(R Z5035 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z5640 u120 120),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2766,(R Z6410 u92 92),Z2766,Z2766⟩,Z3784⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4383,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u84 (R u72 Z1220 72) 84),Z5342,(R u84 (R u72 Z1220 72) 84),(R u84 (R u72 Z1220 72) 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5784,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R Z3069 u127 127),Z6887,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z519,(R Z4743 u76 76),Z519,Z519⟩,⟨(R (R Z1469 u30 30) u61 61),Z5438,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2396,(R (R Z5870 u120 120) u127 127),Z2396,Z2396⟩,⟨Z3427,Z7158,Z3427,Z3427⟩⟩,⟨⟨Z770,(R (R Z4898 u76 76) u120 120),Z770,Z770⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5550 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2646,(R Z6194 u92 92),Z2646,Z2646⟩,Z3611⟩,⟨⟨(R u84 Z1012 84),Z5215,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5665,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2836,Z6472,Z2836,Z2836⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4015 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5265 u120 120),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1968,Z5700,Z1968,Z1968⟩,⟨(R u57 Z2939 57),(R Z6558 u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),Z4515,(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5375,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u99 Z2233 99),(R Z5813 u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u64 Z3220 64),Z6957,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z609,(R (R Z4812 u76 76) u127 127),Z609,Z609⟩,⟨(R u126 Z1544 126),Z5471,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2485 108),Z6022,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3498,(R Z7502 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z847 65),Z4958,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,Z5587,Z1759,Z1759⟩,⟨Z2680,Z6296,Z2680,Z2680⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4119 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,(R Z5295 u120 120),Z1107,Z1107⟩,⟨Z2041,(R Z5737 u127 127),Z2041,Z2041⟩,⟨(R u121 Z2958 121),Z6656,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4595,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1363,(R Z5402 u127 127),Z1363,Z1363⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z5834 u127 127),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3322,Z7025,Z3322,Z3322⟩⟩,⟨⟨Z653,(R (R Z4846 u76 76) u120 120),Z653,Z653⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5491 u120 120),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 Z2544 121),(R Z6064 u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3546,(R Z7595 u92 92),Z3546,Z3546⟩⟩,⟨⟨Z899,Z5015,Z899,Z899⟩,⟨Z1831,Z5626,Z1831,Z1831⟩,⟨Z2735,Z6368,Z2735,Z2735⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4279,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u7 Z1146 7),Z5318,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5761,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),(R Z6738 u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4691 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1400,Z5418,Z1400,Z1400⟩,⟨Z2346,(R Z5856 u127 127),Z2346,Z2346⟩,⟨Z3378,Z7110,Z3378,Z3378⟩⟩,⟨⟨Z704,(R (R Z4880 u76 76) u120 120),Z704,Z704⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5518 u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2607,Z6148,Z2607,Z2607⟩,Z3585⟩,⟨⟨(R u84 Z947 84),(R Z5046 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1871,(R Z5644 u120 120),Z1871,Z1871⟩,⟨Z2771,Z6428,Z2771,Z2771⟩,Z3799⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4405,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u57 Z1239 57),Z5346,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2166 108),(R Z5788 u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6891 u92 92),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4750 u76 76) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1475,Z5446,Z1475,Z1475⟩,⟨Z2406,Z5960,Z2406,Z2406⟩,⟨Z3441,(R Z7217 u92 92),Z3441,Z3441⟩⟩,⟨⟨(R Z779 u8 8),(R (R (R Z4902 u76 76) u120 120) u127 127),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨Z2652,Z6212,Z2652,Z2652⟩,Z3658⟩,⟨⟨(R u84 Z1019 84),(R Z5221 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1924,Z5676,Z1924,Z1924⟩,⟨Z2850,Z6492,Z2850,Z2850⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,(R Z5234 u127 127),Z1025,Z1025⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5684 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),Z6516,(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4465 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1268 121),(R Z5360 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u44 44),Z5798,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3197 126),Z6898,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z551,(R (R Z4783 u76 76) u127 127),Z551,Z551⟩,⟨Z1490,Z5456,Z1490,Z1490⟩,⟨Z2425,Z5976,Z2425,Z2425⟩,⟨Z3451,(R Z7297 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u72 Z799 72),Z4933,(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1741,(R Z5574 u120 120),Z1741,Z1741⟩,⟨(R u99 Z2659 99),Z6240,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4055,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z5275,Z1077,Z1077⟩,⟨Z1974,(R (R Z5706 u120 120) u127 127),Z1974,Z1974⟩,⟨(R u57 Z2947 57),Z6572,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4543 u120 120),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1322,Z5382,Z1322,Z1322⟩,⟨(R u108 Z2271 108),Z5818,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6980,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z625,(R Z4826 u76 76),Z625,Z625⟩,⟨Z1554,(R Z5478 u120 120),Z1554,Z1554⟩,⟨(R u108 Z2498 108),Z6034,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3506,Z7516,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z856 65),Z4968,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,Z5606,Z1764,Z1764⟩,⟨Z2695,(R Z6312 u92 92),Z2695,Z2695⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4221,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1125,Z5303,Z1125,Z1125⟩,⟨(R Z2053 u8 8),(R Z5744 u120 120),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u121 Z2963 121),Z6682,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z452,Z4627,Z452,Z452⟩,⟨Z1385,(R Z5407 u127 127),Z1385,Z1385⟩,⟨(R (R Z2318 u46 46) u61 61),Z5841,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3337,Z7047,Z3337,Z3337⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4857 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1611,(R Z5498 u127 127),Z1611,Z1611⟩,⟨Z2563,Z6092,Z2563,Z2563⟩,⟨Z3563,(R Z7651 u92 92),Z3563,Z3563⟩⟩,⟨⟨(R u84 Z905 84),Z5022,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 Z1845 99),(R Z5631 u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2745 u61 61),Z6390,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4319,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1191,Z5323,Z1191,Z1191⟩,⟨(R u121 Z2119 121),Z5770,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),Z6761,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4715,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1410,(R Z5428 u120 120),Z1410,Z1410⟩,⟨(R u126 Z2384 126),(R Z5862 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,(R Z7129 u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4888 u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5531 u127 127),Z1659,Z1659⟩,⟨Z2613,Z6172,Z2613,Z2613⟩,Z3594⟩,⟨⟨(R u84 Z999 84),(R (R Z5055 u120 120) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1894,(R Z5650 u120 120),Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z6446,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1046,(R Z5244 u120 120),Z1046,Z1046⟩,⟨Z1951,(R Z5692 u127 127),Z1951,Z1951⟩,⟨Z2885,Z6532,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z316 7),Z4477,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),Z5364,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z5804 u120 120),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨(R u126 Z3205 126),(R Z6922 u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z558,(R Z4797 u76 76),Z558,Z558⟩,⟨(R u126 Z1530 126),Z5462,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5990 u92 92),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3458,Z7314,Z3458,Z3458⟩⟩,⟨⟨Z811,Z4946,Z811,Z811⟩,⟨Z1750,(R Z5580 u127 127),Z1750,Z1750⟩,⟨Z2668,(R Z6256 u92 92),Z2668,Z2668⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4075,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5287,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5715,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6596,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4559,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1340 u92 92),Z5390,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u108 Z2279 108),(R Z5825 u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6993 u92 92),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z644,(R Z4833 u76 76),Z644,Z644⟩,⟨Z1566,Z5483,Z1566,Z1566⟩,⟨(R u57 Z2512 57),Z6046,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,(R Z7568 u92 92),Z3522,Z3522⟩⟩,⟨⟨Z882,Z4982,Z882,Z882⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),(R Z5616 u127 127),(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨(R u84 Z2702 84),Z6340,(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3722⟩⟩,⟨⟨⟨Z87,Z4247,Z87,Z87⟩,⟨(R u7 Z1132 7),Z5308,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2067,(R (R Z5751 u120 120) u127 127),Z2067,Z2067⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6708,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z461,Z4651,Z461,Z461⟩,⟨(R Z1390 u92 92),(R Z5411 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2330,(R Z5847 u120 120),Z2330,Z2330⟩,⟨Z3355,(R Z7072 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z679,(R Z4864 u76 76),Z679,Z679⟩,⟨(R u64 Z1615 64),Z5504,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6120,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3569,(R Z7754 u92 92),Z3569,Z3569⟩⟩,⟨⟨Z917,Z5030,Z917,Z917⟩,⟨(R u108 (R u99 Z1849 99) 108),Z5636,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2758,Z6400,Z2758,Z2758⟩,Z3780⟩⟩,⟨⟨⟨Z247,Z4343,Z247,Z247⟩,⟨(R (R Z1207 u8 8) u20 20),(R Z5337 u120 120),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨(R u121 Z2126 121),(R Z5778 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),Z6884,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z515,(R Z4731 u127 127),Z515,Z515⟩,⟨(R Z1419 u20 20),Z5435,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u126 Z2391 126),(R (R Z5867 u120 120) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,Z7147,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4895 u76 76) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z5541 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2642 99),Z6184,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3608⟩,⟨⟨(R u84 Z1006 84),(R Z5205 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1905,(R Z5660 u120 120),Z1905,Z1905⟩,⟨Z2826,(R Z6456 u92 92),Z2826,Z2826⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3995 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1067,(R Z5257 u127 127),Z1067,Z1067⟩,⟨Z1962,(R Z5697 u127 127),Z1962,Z1962⟩,⟨(R u64 Z2896 64),(R Z6548 u92 92),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),Z4499,(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨Z1282,Z5371,Z1282,Z1282⟩,⟨(R u108 (R u99 Z2224 99) 108),(R Z5810 u127 127),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨(R u126 Z3209 126),Z6938,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z572 u44 44),(R Z4807 u76 76),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R u126 Z1539 126),Z5468,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2454,Z6010,Z2454,Z2454⟩,⟨Z3473,(R Z7434 u92 92),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z840 65),Z4953,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R Z5584 u120 120),Z1755,Z1755⟩,⟨Z2674,Z6284,Z2674,Z2674⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4091,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5291 u127 127),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R Z5731 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z6622,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4583,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,(R Z5396 u127 127),Z1349,Z1349⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z5831 u127 127),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3318,Z7003,Z3318,Z3318⟩⟩,⟨⟨(R Z650 u69 69),(R Z4838 u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1578,Z5488,Z1578,Z1578⟩,⟨(R u121 Z2538 121),Z6056,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3533,(R Z7591 u92 92),Z3533,Z3533⟩⟩,⟨⟨(R u84 Z892 84),(R Z5001 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),(R Z5622 u120 120),(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨(R u84 Z2712 84),Z6360,(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z3738⟩⟩,⟨⟨⟨Z141,Z4267,Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z5312 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5758 u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z3020 57),Z6725,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,(R Z4671 u127 127),Z484,Z484⟩,⟨Z1395,(R Z5415 u120 120),Z1395,Z1395⟩,⟨Z2342,(R Z5852 u127 127),Z2342,Z2342⟩,⟨Z3373,Z7087,Z3373,Z3373⟩⟩,⟨⟨Z701,(R (R Z4873 u76 76) u120 120),Z701,Z701⟩,⟨Z1634,(R Z5508 u127 127),Z1634,Z1634⟩,⟨Z2598,(R Z6130 u92 92),Z2598,Z2598⟩,Z3575⟩,⟨⟨(R Z942 u20 20),(R Z5039 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 Z1859 108),Z5641,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2767,(R Z6412 u92 92),Z2767,Z2767⟩,Z3786⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4387,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u72 Z1222 72),Z5343,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5785 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3071,Z6888,Z3071,Z3071⟩⟩,⟨⟨Z535,(R Z4745 u76 76),Z535,Z535⟩,⟨(R (R Z1470 u30 30) u61 61),Z5439,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,(R Z5871 u127 127),Z2401,Z2401⟩,⟨Z3428,(R Z7192 u92 92),Z3428,Z3428⟩⟩,⟨⟨Z771,(R Z4899 u76 76),Z771,Z771⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5559,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2647 99),(R Z6196 u92 92),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3613⟩,⟨⟨(R u84 Z1015 84),Z5217,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5669 u120 120),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2839,Z6476,Z2839,Z2839⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4019 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5266,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1969,(R Z5701 u127 127),Z1969,Z1969⟩,⟨(R u57 Z2940 57),(R Z6560 u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),Z4519,(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5376,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2234,(R Z5814 u120 120),Z2234,Z2234⟩,⟨(R u64 Z3221 64),(R Z6961 u92 92),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z615,(R Z4813 u76 76),Z615,Z615⟩,⟨(R u126 Z1545 126),(R Z5472 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 Z2487 108),Z6026,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3500,Z7506,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z849 65),Z4959,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,Z5590,Z1760,Z1760⟩,⟨Z2683,Z6300,Z2683,Z2683⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4207,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R Z5297 u127 127),Z1108,Z1108⟩,⟨Z2042,Z5738,Z2042,Z2042⟩,⟨(R u121 Z2959 121),Z6664,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4599,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1364,Z5403,Z1364,Z1364⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5835 u120 120),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3326,Z7026,Z3326,Z3326⟩⟩,⟨⟨Z654,(R Z4847 u76 76),Z654,Z654⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5493 u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u121 Z2547 121),Z6068,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,(R Z7596 u92 92),Z3547,Z3547⟩⟩,⟨⟨(R u84 Z901 84),(R Z5018 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,Z5627,Z1834,Z1834⟩,⟨(R (R Z2740 u54 54) u61 61),Z6370,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3753⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4283,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u7 Z1148 7),Z5319,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z5764,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3030 57),Z6740,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4699 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1401,Z5420,Z1401,Z1401⟩,⟨Z2347,(R Z5857 u120 120),Z2347,Z2347⟩,⟨Z3380,(R Z7118 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),(R Z4881 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1655 u92 92) u128 128),(R Z5520 u127 127),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨Z2608,Z6150,Z2608,Z2608⟩,Z3586⟩,⟨⟨(R u84 Z952 84),Z5049,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1876,(R Z5646 u127 127),Z1876,Z1876⟩,⟨(R u126 Z2803 126),Z6432,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3800⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4407,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u57 Z1242 57),Z5348,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2177 108),Z5789,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6892,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z4768 u76 76),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1481,Z5450,Z1481,Z1481⟩,⟨Z2407,Z5964,Z2407,Z2407⟩,⟨Z3443,(R Z7254 u92 92),Z3443,Z3443⟩⟩,⟨⟨(R Z780 u8 8),(R (R Z4903 u76 76) u127 127),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1723,(R Z5565 u127 127),Z1723,Z1723⟩,⟨(R u99 Z2655 99),Z6216,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3661⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z5222,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1925,(R Z5677 u120 120),Z1925,Z1925⟩,⟨Z2851,(R Z6494 u92 92),Z2851,Z2851⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,Z5235,Z1032,Z1032⟩,⟨(R Z1946 u46 46),Z5685,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6524,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4467 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1270 121),Z5361,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5799 u120 120),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R u126 Z3198 126),Z6899,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z552,(R Z4788 u76 76),Z552,Z552⟩,⟨Z1495,Z5457,Z1495,Z1495⟩,⟨Z2427,Z5980,Z2427,Z2427⟩,⟨Z3454,Z7299,Z3454,Z3454⟩⟩,⟨⟨Z800,(R Z4934 u120 120),Z800,Z800⟩,⟨Z1743,(R Z5576 u127 127),Z1743,Z1743⟩,⟨Z2661,Z6244,Z2661,Z2661⟩,Z3675⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4059,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1079,(R Z5276 u127 127),Z1079,Z1079⟩,⟨Z1975,(R Z5707 u127 127),Z1975,Z1975⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6580,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z387,Z4547,Z387,Z387⟩,⟨(R Z1336 u92 92),Z5384,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u108 Z2273 108),Z5819,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6982 u92 92),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z631,(R Z4827 u76 76),Z631,Z631⟩,⟨Z1556,Z5479,Z1556,Z1556⟩,⟨(R Z2504 u128 128),Z6036,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3517,Z7520,Z3517,Z3517⟩⟩,⟨⟨Z859,Z4971,Z859,Z859⟩,⟨(R u99 Z1794 99),(R Z5607 u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u84 Z2696 84),Z6316,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4227,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1126,(R Z5304 u120 120),Z1126,Z1126⟩,⟨(R Z2054 u8 8),Z5745,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u121 Z2964 121),Z6684,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z453,Z4633,Z453,Z453⟩,⟨Z1387,Z5408,Z1387,Z1387⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5842 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3351,(R Z7058 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4860 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1612,Z5499,Z1612,Z1612⟩,⟨Z2576,Z6094,Z2576,Z2576⟩,⟨Z3564,(R Z7695 u92 92),Z3564,Z3564⟩⟩,⟨⟨(R u84 Z906 84),(R Z5026 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z5632,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2749,Z6392,Z2749,Z2749⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4331,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5324 u120 120),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u121 Z2121 121),(R Z5771 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3046 121),(R Z6783 u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,(R Z4719 u127 127),Z493,Z493⟩,⟨Z1413,Z5431,Z1413,Z1413⟩,⟨(R u126 Z2386 126),Z5864,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,(R Z7132 u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4891 u76 76) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5534,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z6176,Z2620,Z2620⟩,Z3595⟩,⟨⟨(R u84 Z1000 84),(R Z5056 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1895,(R (R Z5651 u120 120) u127 127),Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z6448,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1049,(R Z5246 u127 127),Z1049,Z1049⟩,⟨Z1957,Z5693,Z1957,Z1957⟩,⟨(R u64 Z2886 64),(R Z6534 u92 92),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4483,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u121 Z1277 121),Z5366,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2221 108),(R Z5806 u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 Z3206 126),Z6924,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z560,(R (R Z4798 u76 76) u127 127),Z560,Z560⟩,⟨(R u126 Z1533 126),(R Z5463 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z5992 u92 92),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3469,(R Z7322 u92 92),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),(R Z4949 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,(R Z5581 u120 120),Z1752,Z1752⟩,⟨Z2669,Z6260,Z2669,Z2669⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4079,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5288,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5723,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6600,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4563,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z5393,Z1341,Z1341⟩,⟨(R u108 Z2280 108),(R Z5827 u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6995 u92 92),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4834 u76 76),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1574,(R Z5485 u120 120),Z1574,Z1574⟩,⟨(R u57 Z2515 57),Z6048,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3527,(R Z7578 u92 92),Z3527,Z3527⟩⟩,⟨⟨Z884,Z4983,Z884,Z884⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),Z5617,(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨Z2706,Z6348,Z2706,Z2706⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4249 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5309 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u72 Z2069 72),(R Z5752 u127 127),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6710,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z473,Z4659,Z473,Z473⟩,⟨(R Z1391 u92 92),(R Z5412 u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2332,(R Z5849 u127 127),Z2332,Z2332⟩,⟨Z3357,Z7074,Z3357,Z3357⟩⟩,⟨⟨Z680,(R (R Z4865 u76 76) u120 120),Z680,Z680⟩,⟨(R u64 Z1616 64),(R Z5505 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6124,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3570,(R Z7768 u92 92),Z3570,Z3570⟩⟩,⟨⟨(R Z938 u20 20),Z5031,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1850 99),(R Z5637 u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2761,Z6404,Z2761,Z2761⟩,Z3782⟩⟩,⟨⟨⟨Z267,(R Z4359 u120 120),Z267,Z267⟩,⟨(R (R Z1208 u8 8) u20 20),Z5340,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R u121 Z2128 121),(R Z5780 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z6885,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z517,(R Z4734 u76 76),Z517,Z517⟩,⟨Z1447,Z5436,Z1447,Z1447⟩,⟨(R u126 Z2393 126),(R Z5868 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,Z7149,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),(R Z4896 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5546,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2644,Z6188,Z2644,Z2644⟩,Z3609⟩,⟨⟨(R u84 Z1008 84),Z5208,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1914,Z5661,Z1914,Z1914⟩,⟨Z2827,Z6460,Z2827,Z2827⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4007 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5258,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1963,Z5698,Z1963,Z1963⟩,⟨Z2897,(R Z6550 u92 92),Z2897,Z2897⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R Z4503 u120 120),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨Z1288,(R Z5372 u127 127),Z1288,Z1288⟩,⟨(R u99 Z2226 99),(R Z5811 u120 120),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6949 u92 92),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z599,(R Z4809 u76 76),Z599,Z599⟩,⟨(R u126 Z1541 126),Z5469,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u64 Z2462 64),Z6012,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3475,(R Z7451 u92 92),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z843 65),Z4955,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,(R (R Z5585 u120 120) u127 127),Z1757,Z1757⟩,⟨Z2677,Z6288,Z2677,Z2677⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4095,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,Z5292,Z1105,Z1105⟩,⟨Z2030,Z5734,Z2030,Z2030⟩,⟨(R u121 Z2956 121),Z6626,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4587 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1351,Z5399,Z1351,Z1351⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5832 u120 120),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3319,Z7014,Z3319,Z3319⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4842 u76 76),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1580,Z5489,Z1580,Z1580⟩,⟨(R u121 Z2541 121),Z6060,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,(R Z7592 u92 92),Z3534,Z3534⟩⟩,⟨⟨(R u84 Z894 84),(R Z5009 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1818,(R Z5624 u127 127),Z1818,Z1818⟩,⟨(R Z2713 u120 120),(R Z6362 u92 92),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4271,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u7 Z1143 7),Z5315,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5759,Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z6731,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z485,(R Z4683 u120 120),Z485,Z485⟩,⟨Z1397,(R (R Z5416 u120 120) u127 127),Z1397,Z1397⟩,⟨Z2344,(R Z5854 u120 120),Z2344,Z2344⟩,⟨Z3375,(R Z7097 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z702,(R Z4876 u76 76),Z702,Z702⟩,⟨Z1635,Z5513,Z1635,Z1635⟩,⟨Z2599,(R Z6132 u92 92),Z2599,Z2599⟩,Z3581⟩,⟨⟨Z943,(R Z5041 u127 127),Z943,Z943⟩,⟨(R u108 Z1861 108),(R Z5642 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2769,Z6416,Z2769,Z2769⟩,Z3789⟩⟩,⟨⟨⟨(R Z271 u8 8),Z4389,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u84 (R u72 Z1225 72) 84),Z5344,(R u84 (R u72 Z1225 72) 84),(R u84 (R u72 Z1225 72) 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5786 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 Z3076 64),Z6889,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4748 u76 76) u120 120),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5440 u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2402,(R (R Z5872 u120 120) u127 127),Z2402,Z2402⟩,⟨Z3433,Z7196,Z3433,Z3433⟩⟩,⟨⟨Z774,(R (R Z4900 u76 76) u127 127),Z774,Z774⟩,⟨(R u65 Z1703 65),Z5562,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u99 Z2649 99),Z6200,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3620⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z5218,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1922 u69 69),Z5670,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2842,Z6484,Z2842,Z2842⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4023 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1074 u69 69),(R Z5267 u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1971,(R Z5702 u120 120),Z1971,Z1971⟩,⟨(R u57 Z2941 57),(R Z6562 u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),Z4523,(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨(R Z1312 u58 58),(R Z5379 u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u99 Z2235 99),(R (R Z5815 u120 120) u127 127),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3231,(R Z6972 u92 92),Z3231,Z3231⟩⟩,⟨⟨Z620,(R Z4822 u76 76),Z620,Z620⟩,⟨(R u126 Z1546 126),Z5474,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2489,Z6028,Z2489,Z2489⟩,⟨Z3501,Z7509,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z851 65),Z4960,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,(R Z5595 u120 120),Z1761,Z1761⟩,⟨(R Z2689 u20 20),Z6304,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4211,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1109,Z5299,Z1109,Z1109⟩,⟨Z2044,(R Z5740 u120 120),Z2044,Z2044⟩,⟨(R u121 Z2960 121),Z6668,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4611 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,Z5404,Z1378,Z1378⟩,⟨Z2295,(R (R Z5836 u120 120) u127 127),Z2295,Z2295⟩,⟨Z3328,Z7038,Z3328,Z3328⟩⟩,⟨⟨Z657,(R (R Z4848 u76 76) u127 127),Z657,Z657⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5494,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u121 Z2550 121),Z6080,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3548,(R Z7633 u92 92),Z3548,Z3548⟩⟩,⟨⟨(R u84 Z902 84),Z5019,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1837,Z5628,Z1837,Z1837⟩,⟨(R (R Z2741 u54 54) u61 61),Z6380,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3754⟩⟩,⟨⟨⟨(R u84 (R u72 Z179 72) 84),Z4291,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u7 Z1149 7),Z5320,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),(R Z5765 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3031 57),Z6749,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4707 u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1404,Z5423,Z1404,Z1404⟩,⟨(R u126 Z2377 126),(R Z5859 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z7120,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4882 u76 76) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1656 u128 128),Z5525,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2610,Z6162,Z2610,Z2610⟩,Z3589⟩,⟨⟨Z958,(R Z5051 u120 120),Z958,Z958⟩,⟨Z1879,(R Z5647 u120 120),Z1879,Z1879⟩,⟨(R u126 Z2806 126),Z6440,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3801⟩⟩,⟨⟨⟨Z293,(R Z4411 u120 120),Z293,Z293⟩,⟨(R u57 Z1248 57),(R Z5349 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,(R Z5793 u120 120),Z2187,Z2187⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6893,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z547,(R Z4774 u76 76),Z547,Z547⟩,⟨Z1484,(R Z5451 u120 120),Z1484,Z1484⟩,⟨Z2412,Z5968,Z2412,Z2412⟩,⟨Z3445,(R Z7255 u92 92),Z3445,Z3445⟩⟩,⟨⟨(R Z782 u8 8),Z4921,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1724,(R Z5569 u120 120),Z1724,Z1724⟩,⟨(R u99 Z2656 99),Z6224,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3663⟩,⟨⟨(R (R u84 Z1021 84) u92 92),Z5227,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1928,(R Z5679 u127 127),Z1928,Z1928⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),(R Z6496 u92 92),(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28763 ok28763)
