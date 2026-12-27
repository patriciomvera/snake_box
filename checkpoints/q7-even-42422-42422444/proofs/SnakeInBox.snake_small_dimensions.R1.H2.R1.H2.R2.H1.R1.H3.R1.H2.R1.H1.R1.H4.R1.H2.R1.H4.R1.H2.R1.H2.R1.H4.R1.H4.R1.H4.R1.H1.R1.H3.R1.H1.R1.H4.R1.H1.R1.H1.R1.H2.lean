import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s24917 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981884780365135883) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 119852807651368) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104516) (lf 9150566962934502342742) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3178761) (lf 738672809240461334) (lf 3178761) (lf 3178761))) (node (node (lf 352267) (lf 1117012562409111563) (lf 352267) (lf 352267)) (node (lf 103915460059277) (lf 918828887084367916) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777753) (lf 7969660047360073564168) (lf 1777753) (lf 1777753)) (node (lf 3506485) (lf 7453277329477995986980) (lf 3506485) (lf 3506485))) (node (node (lf 10403111059) (lf 116553870114840) (lf 10403111059) (lf 10403111059)) (node (lf 31339772813337) (lf 1117012562409111604) (lf 31339772813337) (lf 31339772813337)) (node (lf 13134550210374361710628) (lf 891787499318853640) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359091) (lf 909834883848290372) (lf 3359091) (lf 3359091))) (node (node (lf 8043618172539944263818) (lf 8412490002516081475612) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6778626117) (lf 963882476215304256) (lf 6778626117) (lf 6778626117)) (node (lf 16175161575) (lf 828739304229896204) (lf 16175161575) (lf 16175161575)) (lf 1035913685531148316))) (node (node (node (lf 1204363) (lf 116557292929088) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 117653516058664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 8855473108646722584676) (lf 6376005711) (lf 6376005711)) (node (lf 3195157) (lf 891795194960723990) (lf 3195157) (lf 3195157))) (node (node (lf 112711552835717) (lf 1117021359509012586) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 8412679162496524402732) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 7453178234893030866952) (lf 1794139) (lf 1794139)) (node (lf 3260743) (lf 6494019617145101828134) (lf 3260743) (lf 3260743))) (node (node (lf 85771907383428) (lf 112155286831128) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279021593) (lf 981884780365217846) (lf 66524279021593) (lf 66524279021593)) (node (lf 15504007367) (lf 6493920523659648335884) (lf 15504007367) (lf 15504007367)) (lf 3383707)) (node (node (lf 86322065875085) (lf 837755296893321244) (lf 86322065875085) (lf 86322065875085)) (node (lf 5839052867) (lf 1035945568885194816) (lf 5839052867) (lf 5839052867)) (node (lf 974947) (lf 7305604288900155785236) (lf 974947) (lf 974947)) (lf 125351036780555))) (node (node (node (lf 10000343173) (lf 131948912050187) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 1035945568885194792) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295916691) (lf 1103490770692259866) (lf 14295916691) (lf 14295916691)) (node (lf 3375389) (lf 7305703371390492999706) (lf 3375389) (lf 3375389))) (node (node (lf 1695889) (lf 1053928081825431576) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 1116992771199516724) (lf 3959857203) (lf 3959857203)) (node (lf 14832804045) (lf 7969732104954111623176) (lf 14832804045) (lf 14832804045)) (node (lf 3490133) (lf 91266445197350) (lf 3490133) (lf 3490133))) (node (node (lf 963870385950048390) (lf 1035944469373550616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550824107) (lf 9150566945342316298294) (lf 12550824107) (lf 12550824107)) (node (lf 7584161893) (lf 6272586616372495335436) (lf 7584161893) (lf 7584161893)) (lf 116557292929048)) (node (node (lf 1319071) (lf 9150503880653881835548) (lf 1319071) (lf 1319071)) (node (lf 5436399625) (lf 1080992560946430016) (lf 5436399625) (lf 5436399625)) (node (lf 2007253) (lf 738671709728833556) (lf 2007253) (lf 2007253)) (lf 1026915279751708683))) (node (node (node (lf 1237127) (lf 981901273039798283) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 954857684640104492) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406084) (lf 6051162634893771505672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3457321) (lf 7453376406470775062560) (lf 3457321) (lf 3457321))) (node (node (lf 5436088337) (lf 136347495235608) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 981896874993221684) (lf 1499191) (lf 1499191)) (node (lf 6778806339) (lf 6789194527430081380360) (lf 6778806339) (lf 6778806339)) (node (lf 3391845) (lf 909823888732012592) (lf 3391845) (lf 3391845))) (node (node (lf 84628054252200188107194376) (lf 1117019159478976536) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 5033746499) (lf 8855355991966666555450) (lf 5033746499) (lf 5033746499)) (node (lf 15906726091) (lf 6789140486433576091660) (lf 15906726091) (lf 15906726091)) (lf 136347495104523)) (node (node (lf 11476967587) (lf 8634112140179386712092) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 8855401042256591503444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007229) (lf 7453376399873705295892) (lf 2007229) (lf 2007229)) (lf 116557561364532)))) (node (node (node (node (lf 286731) (lf 102258876825611) (lf 286731) (lf 286731)) (node (lf 125355399856260) (lf 131948911951912) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 8855473100950141190230) (lf 112713566560397) (lf 112713566560397)) (node (lf 3293449) (lf 6494019608349008805910) (lf 3293449) (lf 3293449))) (node (node (lf 1400971) (lf 1053967664244621323) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 1026915279751872556) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120901719) (lf 6124994647185017716744) (lf 8120901719) (lf 8120901719)) (node (lf 3359035) (lf 828752496758816804) (lf 3359035) (lf 3359035))) (node (node (lf 14161240211) (lf 126450682724376) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 1080990361923141684) (lf 66524816023607) (lf 66524816023607)) (node (lf 125909316706469) (lf 909801898499457032) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506547) (lf 972886377069412422) (lf 3506547) (lf 3506547))) (node (node (lf 18143888236565) (lf 954848888547082268) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311491) (lf 1053954470104891456) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974479) (lf 891789699013197836) (lf 1974479) (lf 1974479)) (lf 1116978478823964700))) (node (node (node (lf 1597587) (lf 117653516058635) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 128649974513704) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 9150666049822886068324) (lf 13893198023) (lf 13893198023)) (node (lf 3227927) (lf 82470352060438) (lf 3227927) (lf 3227927))) (node (node (lf 7527046280383705464964) (lf 1117024658312331376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 8412697176895033917484) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410684874907) (lf 7305631303900850290696) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342667) (lf 792724800862027814) (lf 3342667) (lf 3342667))) (node (node (lf 954848892909928580) (lf 125351036977176) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513974) (lf 1080963973643763766) (lf 16644513974) (lf 16644513974)) (node (lf 127008761233574) (lf 7453151215494289850380) (lf 127008761233574) (lf 127008761233574)) (lf 85763786211339)) (node (node (lf 6936696433977169445004) (lf 9150422815860589019164) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023044291) (lf 1026940568519524416) (lf 127008023044291) (lf 127008023044291)) (node (lf 811059) (lf 6051252713483388846100) (lf 811059) (lf 811059)) (lf 128652189450280))) (node (node (node (lf 11074117765) (lf 136348770959424) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1035947767908483112) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 1103490772705525816) (lf 14698569923) (lf 14698569923)) (node (lf 3490077) (lf 828747000811290650) (lf 3490077) (lf 3490077))) (node (node (lf 1695879) (lf 3489988632) (lf 1695879) (lf 1695879)) (node (lf 12550856883) (lf 1080966172666970164) (lf 12550856883) (lf 12550856883)) (node (lf 12913148743045081579550) (lf 7231871349203642138632) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3359067) (lf 7453313361573549899818) (lf 3359067) (lf 3359067))) (node (node (lf 13745439023113) (lf 981902372551442456) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 9150666024534118629430) (lf 12685107373) (lf 12685107373)) (node (lf 7047258153) (lf 7453178237092054122508) (lf 7047258153) (lf 7047258153)) (lf 117657073008664)) (node (node (lf 1318945) (lf 8486457122796149047324) (lf 1318945) (lf 1318945)) (node (lf 7047094341) (lf 9150539935839179931724) (lf 7047094341) (lf 7047094341)) (node (lf 7986798679) (lf 7453250299084138692628) (lf 7986798679) (lf 7986798679)) (lf 1080958477629521964))) (node (node (node (lf 1677795333) (lf 1080980466318344203) (lf 1677795333) (lf 1677795333)) (node (lf 26941055082509) (lf 1053936877918650412) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 7305541231908302716936) (lf 1761367) (lf 1761367)) (node (lf 3309867) (lf 909815092638990368) (lf 3309867) (lf 3309867))) (node (node (lf 10805715081) (lf 918828887084204056) (lf 10805715081) (lf 10805715081)) (node (lf 12416639155) (lf 1026937269984591924) (lf 12416639155) (lf 12416639155)) (node (lf 15369789635) (lf 792708306576998408) (lf 15369789635) (lf 15369789635)) (node (lf 3539301) (lf 882806689014251576) (lf 3539301) (lf 3539301))) (node (node (lf 50031738707987) (lf 85765396955164) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 8855392020763685584954) (lf 14161584323) (lf 14161584323)) (node (lf 1062978719843958954) (lf 6494001588452941152268) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 774704900767711243)) (node (node (lf 12013854883) (lf 9150666010240467468316) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 8855419056655101018196) (lf 129207314784459) (lf 129207314784459)) (node (lf 134156258083004) (lf 909808493958610964) (lf 134156258083004) (lf 134156258083004)) (lf 126452897726516)))) (node (node (node (node (lf 1138821) (lf 1026922978950807610) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 1080963973643681832) (lf 56628540203047) (lf 56628540203047)) (node (lf 990904631520952460) (lf 8634103167064992415834) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260685) (lf 7305739397988488773654) (lf 3260685) (lf 3260685))) (node (node (lf 80999653353768227677749252) (lf 1117018061242564708) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 1116987273641459756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973385241) (lf 7305586267904576503816) (lf 5973385241) (lf 5973385241)) (node (lf 3506491) (lf 882795693897973796) (lf 3506491) (lf 3506491))) (node (node (lf 29139004497941) (lf 100059853537304) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 1117024657037197364) (lf 35737953542169) (lf 35737953542169)) (node (lf 1099004218327990436) (lf 972852293282758664) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408249) (lf 108858631241798) (lf 3408249) (lf 3408249))) (node (node (lf 10477894764999764770828) (lf 1053928081825628188) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 125907840311429) (lf 981901273039798336) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957100691662) (lf 5903633724897170210836) (lf 131957100691662) (lf 131957100691662)) (lf 9328558120))) (node (node (node (lf 872488965) (lf 125351036977163) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 1026932871938015272) (lf 31338833174537) (lf 31338833174537)) (node (lf 12396716465226540220432) (lf 1103483072902791176) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3408153) (lf 7231844337501482516506) (lf 3408153) (lf 3408153))) (node (node (lf 385041) (lf 837755296490422296) (lf 385041) (lf 385041)) (node (lf 91882494649641645491159056) (lf 9150566939844758159404) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 990912328639266970) (lf 6125057697579801018376) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3490125) (lf 828753596270444582) (lf 3490125) (lf 3490125))) (node (node (lf 47832447000599) (lf 136347495432216) (lf 47832447000599) (lf 47832447000599)) (node (lf 172627285393450) (lf 9150503894947532996662) (lf 172627285393450) (lf 172627285393450)) (node (lf 57731273498665) (lf 666609717644263436) (lf 57731273498665) (lf 57731273498665)) (lf 94560952975371)) (node (node (lf 8117414157133615890572) (lf 981870486714056732) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035945575865442438) (lf 1117012562409111616) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2007251) (lf 7231844334202947633172) (lf 2007251) (lf 2007251)) (lf 136347495235595))) (node (node (node (lf 13221798021) (lf 1026932874555457612) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498147) (lf 1035953265466703912) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531272257522516036) (lf 134703328395332) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244321) (lf 891797393983979546) (lf 3244321) (lf 3244321))) (node (node (lf 1140957193) (lf 112155286634520) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 117653516058676) (lf 12550824083) (lf 12550824083)) (node (lf 14832836769) (lf 747672311242735624) (lf 14832836769) (lf 14832836769)) (node (lf 3490139) (lf 7453313364872084783152) (lf 3490139) (lf 3490139))) (node (node (lf 31338296188951) (lf 1026940568519524376) (lf 31338296188951) (lf 31338296188951)) (node (lf 1532087) (lf 981886979388473402) (lf 1532087) (lf 1532087)) (node (lf 8121032745) (lf 6789122472035066576908) (lf 8121032745) (lf 8121032745)) (lf 125353654517784)) (node (node (lf 10625612834976674545680) (lf 8043744272225569259548) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 7047159889) (lf 8486529206778466173004) (lf 7047159889) (lf 7047159889)) (node (lf 8121032793) (lf 7231952420594004721684) (lf 8121032793) (lf 8121032793)) (lf 1116987273641295883))) (node (node (node (lf 79174032212100) (lf 1117009265149542484) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351106279510458380) (lf 7896026213243641315372) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311441748167) (lf 5682263782215928414216) (lf 119311441748167) (lf 119311441748167)) (node (lf 3506477) (lf 6789149506826970382372) (lf 3506477) (lf 3506477))) (node (node (lf 1204243) (lf 1035922479140667416) (lf 1204243) (lf 1204243)) (node (lf 12416639127) (lf 1117009263874179124) (lf 12416639127) (lf 12416639127)) (node (lf 15504007331) (lf 7969822176946659196936) (lf 15504007331) (lf 15504007331)) (node (lf 3359083) (lf 909828285167910968) (lf 3359083) (lf 3359083))) (node (node (lf 102814874558611) (lf 1035913683047612444) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 8855419042361449857082) (lf 15235342531) (lf 15235342531)) (node (lf 15906726061) (lf 7305676342096147333132) (lf 15906726061) (lf 15906726061)) (lf 837755296490422283)) (node (node (lf 8338730055520019054755) (lf 963864884028997672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478226456714) (lf 9150611997831264501844) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3162371) (lf 7305604289999667413014) (lf 3162371) (lf 3162371)) (lf 128649974415371)))) (node (node (node (node (lf 1138823) (lf 1116994970222805003) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1035930175722176552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097415308) (lf 9150621008329054142554) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3244303) (lf 7305793441184017317910) (lf 3244303) (lf 3244303))) (node (node (lf 95118293082253) (lf 1117019160754192486) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 8634031084182186917932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136903762043093) (lf 5903651732698609958920) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522881) (lf 909817291662245924) (lf 3522881) (lf 3522881))) (node (node (lf 83417800140907063963435012) (lf 963872580610506776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279119897) (lf 9150422830154240180278) (lf 66524279119897) (lf 66524279119897)) (node (lf 57731273252903) (lf 5903624713299868942348) (lf 57731273252903) (lf 57731273252903)) (lf 3539321)) (node (node (lf 1279039888305586188) (lf 7527091322972686172188) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1026932878448541828) (lf 1080980466318344256) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454063665) (lf 5903651739295679725588) (lf 62129454063665) (lf 62129454063665)) (lf 9328656424))) (node (node (node (lf 2483134469) (lf 128651921014848) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 1035944469373550632) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107619411) (lf 134699302060040) (lf 6107619411) (lf 6107619411)) (node (lf 3195163) (lf 6272631660065350516762) (lf 3195163) (lf 3195163))) (node (node (lf 81605370723245044590002182) (lf 963856087935844376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 131953275011216) (lf 9150638997438796218412) (lf 131953275011216) (lf 131953275011216)) (node (lf 14832853149) (lf 7231862342004387381256) (lf 14832853149) (lf 14832853149)) (node (lf 3375445) (lf 882796793409601574) (lf 3375445) (lf 3375445))) (node (node (lf 100615985488019) (lf 1117004865827602456) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107379) (lf 9150539923744552026166) (lf 12685107379) (lf 12685107379)) (node (lf 8121032807) (lf 6272568601973985820684) (lf 8121032807) (lf 8121032807)) (lf 4295163915)) (node (node (lf 2080595991) (lf 1080949679992602652) (lf 2080595991) (lf 2080595991)) (node (lf 7047012421) (lf 1117018059967332416) (lf 7047012421) (lf 7047012421)) (node (lf 1728691) (lf 7969714097152671875092) (lf 1728691) (lf 1728691)) (lf 94562295316491))) (node (node (node (lf 188423) (lf 1080976068271767563) (lf 188423) (lf 188423)) (node (lf 1053936882281627786) (lf 1117019159478976552) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311307530437) (lf 16442523728) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227943) (lf 7305658338692754096160) (lf 3227943) (lf 3227943))) (node (node (lf 2214731785) (lf 125351036780568) (lf 2214731785) (lf 2214731785)) (node (lf 1387139475112869908) (lf 128649974513716) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1769632) (lf 7305676339897124077576) (lf 1769632) (lf 1769632)) (node (lf 3318163) (lf 882802290967740464) (lf 3318163) (lf 3318163))) (node (node (lf 31337759285257) (lf 1080989262411497496) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953509409) (lf 1080966172667019322) (lf 35737953509409) (lf 35737953509409)) (node (lf 199018786078762) (lf 720652911562194956) (lf 199018786078762) (lf 199018786078762)) (lf 128652189450264)) (node (node (lf 1335331) (lf 8855419025868775440412) (lf 1335331) (lf 1335331)) (node (lf 12101532535097922191368) (lf 9150639015030982262860) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16712106168) (lf 7305793440084505690132) (lf 16712106168) (lf 16712106168)) (lf 4295393291))) (node (node (node (lf 9664798852) (lf 1117010364392734806) (lf 9664798852) (lf 9664798852)) (node (lf 97318390292621) (lf 7896044227642150830124) (lf 97318390292621) (lf 97318390292621)) (node (lf 118761685926086) (lf 7231790284410349322248) (lf 118761685926086) (lf 118761685926086)) (node (lf 3375413) (lf 6789167521225479897124) (lf 3375413) (lf 3375413))) (node (node (lf 10134659219) (lf 100059182432280) (lf 10134659219) (lf 10134659219)) (node (lf 828762948696850582) (lf 1053959967663112244) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 57731139264581) (lf 882780300735184904) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506539) (lf 101162049847352) (lf 3506539) (lf 3506539))) (node (node (lf 120409073901723) (lf 774704902110019612) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 9150620990736868098106) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 792710507210866700) (lf 15906676941) (lf 15906676941)) (lf 963856091493089308)) (node (node (lf 55528894308389) (lf 100059182432296) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921925) (lf 9150666041026793046100) (lf 44535388921925) (lf 44535388921925)) (node (lf 3318163) (lf 720658410730946582) (lf 3318163) (lf 3318163)) (lf 136348502523956))))) (node (node (node (node (node (lf 155653) (lf 1080963975187660854) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 125351036878888) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104460) (lf 8486529212276024311894) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3211529) (lf 6789149499130388987926) (lf 3211529) (lf 3211529))) (node (node (lf 614411) (lf 1117012563684425818) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 954857684640202796) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973401685) (lf 666607517949919240) (lf 5973401685) (lf 5973401685)) (node (lf 3522869) (lf 792723701350400036) (lf 3522869) (lf 3522869))) (node (node (lf 12013723795) (lf 117653515960344) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 1053967664244621364) (lf 66524279136309) (lf 66524279136309)) (node (lf 1603336999258325028) (lf 891787499989942280) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391859) (lf 107759119499332) (lf 3391859) (lf 3391859))) (node (node (lf 8043618171440365453450) (lf 8633850931400998748188) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6778691653) (lf 981896874993221696) (lf 6778691653) (lf 6778691653)) (node (lf 1974507) (lf 882782499758440460) (lf 1974507) (lf 1974507)) (lf 1080949679992307723))) (node (node (node (lf 1335435) (lf 116553870213131) (lf 1335435) (lf 1335435)) (node (lf 126456052375686) (lf 119852807749672) (lf 126456052375686) (lf 126456052375686)) (node (lf 5302214727) (lf 9150621013826612281444) (lf 5302214727) (lf 5302214727)) (node (lf 3227925) (lf 891795195900248086) (lf 3227925) (lf 3227925))) (node (node (lf 112711552966797) (lf 1117021358502264843) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 8486466138791496826924) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 693629115714191368) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408201) (lf 6789167522324991524902) (lf 3408201) (lf 3408201))) (node (node (lf 954848892909928580) (lf 116553870213144) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1515702) (lf 1026920777310011446) (lf 1515702) (lf 1515702)) (node (lf 15504007335) (lf 6789068428839538032652) (lf 15504007335) (lf 15504007335)) (lf 9059893259)) (node (node (lf 88521223348365) (lf 7822257242551085383708) (lf 88521223348365) (lf 88521223348365)) (node (lf 6912860231) (lf 1053959967663112256) (lf 6912860231) (lf 6912860231)) (node (lf 974931) (lf 7453178241490100633620) (lf 974931) (lf 974931)) (lf 125353654517800))) (node (node (node (lf 11074084997) (lf 131950724382784) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999369) (lf 1080981565829988392) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698602707) (lf 1103483074916057126) (lf 14698602707) (lf 14698602707)) (node (lf 3391773) (lf 792718203792261146) (lf 3391773) (lf 3391773))) (node (node (lf 1302667) (lf 1080949679992307736) (lf 1302667) (lf 1302667)) (node (lf 3557187619) (lf 102258876825652) (lf 3557187619) (lf 3557187619)) (node (lf 14832803997) (lf 738665112659066888) (lf 14832803997) (lf 14832803997)) (node (lf 3539285) (lf 6789194546121779052586) (lf 3539285) (lf 3539285))) (node (node (lf 963870386419851398) (lf 1053958868151468056) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12550824091) (lf 9150611981338590085174) (lf 12550824091) (lf 12550824091)) (node (lf 62129454227497) (lf 6789095450437302304780) (lf 62129454227497) (lf 62129454227497)) (lf 116553869885451)) (node (node (lf 10671579287) (lf 7896161312436369653788) (lf 10671579287) (lf 10671579287)) (node (lf 7047159879) (lf 1117021358502264896) (lf 7047159879) (lf 7047159879)) (node (lf 8121147495) (lf 6789149498030877360148) (lf 8121147495) (lf 8121147495)) (lf 1026915282369413164))) (node (node (node (lf 1368199) (lf 1035944471588290644) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 963864884029063212) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834406036) (lf 6124949611188743929864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3522857) (lf 891800692518862880) (lf 3522857) (lf 3522857))) (node (node (lf 9731940489) (lf 94561490010136) (lf 9731940489) (lf 9731940489)) (node (lf 11437512781245968695334) (lf 1053954470104891444) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 7181492323) (lf 7231916385199915925512) (lf 7181492323) (lf 7181492323)) (node (lf 3424613) (lf 7305793459875714990136) (lf 3424613) (lf 3424613))) (node (node (lf 1269787) (lf 1117021358502264856) (lf 1269787) (lf 1269787)) (node (lf 97322144410151951708749891) (lf 9150503897146556252218) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772442827) (lf 7305649320498383061004) (lf 15772442827) (lf 15772442827)) (lf 136348770959384)) (node (node (lf 12013838499) (lf 8855473069064303984668) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 9150548947436481200212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941725) (lf 891794095449096212) (lf 1941725) (lf 1941725)) (lf 119852807651339)))) (node (node (node (node (lf 286739) (lf 102263910039610) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 136347495333928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 9150621006130030886998) (lf 121509793800333) (lf 121509793800333)) (node (lf 3178765) (lf 7453250300183650320406) (lf 3178765) (lf 3178765))) (node (node (lf 1663115) (lf 1053967666459263076) (lf 1663115) (lf 1663115)) (node (lf 103915728511117) (lf 1035922479140831276) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973401625) (lf 6272568599774962565128) (lf 5973401625) (lf 5973401625)) (node (lf 3391803) (lf 828752498369429540) (lf 3391803) (lf 3391803))) (node (node (lf 7748434236364146507923) (lf 128649974415384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 1117019159478976564) (lf 66524279136297) (lf 66524279136297)) (node (lf 130307497435301) (lf 972852292208951304) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539315) (lf 108857960038470) (lf 3539315) (lf 3539315))) (node (node (lf 18143888236557) (lf 981870486713958428) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 1080976068271767616) (lf 125908377182403) (lf 125908377182403)) (node (lf 1925351) (lf 909804097522712588) (lf 1925351) (lf 1925351)) (lf 94560953106443))) (node (node (node (lf 1597603) (lf 117657073008704) (lf 1597603) (lf 1597603)) (node (lf 57727112241189) (lf 131948912050216) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695947) (lf 9150639029324633423974) (lf 1695947) (lf 1695947)) (node (lf 3277079) (lf 82470352175126) (lf 3277079) (lf 3277079))) (node (node (lf 7527046286980976582794) (lf 85764591550488) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446953) (lf 8486484153190006341676) (lf 62126769446953) (lf 62126769446953)) (node (lf 120960977617098) (lf 7453205256490795139080) (lf 120960977617098) (lf 120960977617098)) (node (lf 3375437) (lf 7231952430489609371686) (lf 3375437) (lf 3375437))) (node (node (lf 116558702747780) (lf 126450682822680) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644513974) (lf 1116992771199598646) (lf 16644513974) (lf 16644513974)) (node (lf 62129454243941) (lf 666609716033650700) (lf 62129454243941) (lf 62129454243941)) (lf 85771235328024)) (node (node (lf 8117288054694580748428) (lf 918820090991345692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 963883583311200390) (lf 1035947767908483136) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 679987) (lf 6125039689778361270292) (lf 679987) (lf 679987)) (lf 131948911853579))) (node (node (node (lf 13221601413) (lf 963882479503720524) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 1053962166686400552) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 134702523088952) (lf 14698569875) (lf 14698569875)) (node (lf 3522845) (lf 7305793443383040573466) (lf 3522845) (lf 3522845))) (node (node (lf 1695903) (lf 100059182333976) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 1116994970222805044) (lf 12282388643) (lf 12282388643)) (node (lf 1576312102422429726) (lf 7305658325498614562824) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3391835) (lf 828755796904312874) (lf 3391835) (lf 3391835))) (node (node (lf 31337759301653) (lf 1035945568885194776) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107357) (lf 918836583665762362) (lf 12685107357) (lf 12685107357)) (node (lf 8121098345) (lf 693631313797922828) (lf 8121098345) (lf 8121098345)) (lf 119855827861528)) (node (node (lf 35736342732825) (lf 8634031075386093895708) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436383241) (lf 8486466156383682871372) (lf 5436383241) (lf 5436383241)) (node (lf 7986798647) (lf 765693307493105684) (lf 7986798647) (lf 7986798647)) (lf 1080958476085461003))) (node (node (node (lf 2751668233) (lf 1080980468130512980) (lf 2751668233) (lf 2751668233)) (node (lf 11068262641749675245580) (lf 1080958476085526572) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232641372183) (lf 7453115184498247565320) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375405) (lf 87967910199328) (lf 3375405) (lf 3375405))) (node (node (lf 11879456905) (lf 954857684640038936) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 1035944469373550644) (lf 101717107957927) (lf 101717107957927)) (node (lf 15369789603) (lf 792708308187611144) (lf 15369789603) (lf 15369789603)) (node (lf 3408231) (lf 7453376419664914595896) (lf 3408231) (lf 3408231))) (node (node (lf 85231410240267290920763402) (lf 85766202261532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 9150539925943575281722) (lf 15235326147) (lf 15235326147)) (node (lf 16175177963) (lf 6789149493632830849036) (lf 16175177963) (lf 16175177963)) (lf 85765396856843)) (node (node (lf 15235080355) (lf 94561490010152) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 9150566961834990714964) (lf 129207314768067) (lf 129207314768067)) (node (lf 991345) (lf 909808495569223700) (lf 991345) (lf 991345)) (lf 126450682724363)))) (node (node (node (node (lf 1204357) (lf 1035930175722176523) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1116992771199516712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062962225558880396) (lf 8855464095949909688410) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3293453) (lf 7453313350578433622038) (lf 3293453) (lf 3293453))) (node (node (lf 81000833945388945089052676) (lf 1053968763756265483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 9150503889449974857772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426865689) (lf 7453160220494521352200) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522875) (lf 891802891542118436) (lf 3522875) (lf 3522875))) (node (node (lf 46731190542357) (lf 1116992771199516696) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023605) (lf 837769590544482358) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003074083391570215076) (lf 74773770780680) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3449251) (lf 111057654497354) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305635348) (lf 1080949679992504348) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377182341) (lf 1026937269984591936) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974385) (lf 6789077440436839301140) (lf 1974385) (lf 1974385)) (lf 102263909990440))) (node (node (node (lf 1409359877) (lf 125353654517824) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 1117004865827602472) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 1103489669972656136) (lf 1728595) (lf 1728595)) (node (lf 3490073) (lf 7305631313796454940698) (lf 3490073) (lf 3490073))) (node (node (lf 253963) (lf 85766202163224) (lf 253963) (lf 253963)) (node (lf 132503030833297) (lf 8486529189186280128556) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810651) (lf 6272631650169745866760) (lf 1810651) (lf 1810651)) (node (lf 3539277) (lf 7969822193439333613606) (lf 3539277) (lf 3539277))) (node (node (lf 84022336846697872777953286) (lf 954875276826345496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 172627285393434) (lf 8412670160794827784246) (lf 172627285393434) (lf 172627285393434)) (node (lf 66528037642343) (lf 5682272791614206427148) (lf 66528037642343) (lf 66528037642343)) (lf 9328558104)) (node (node (lf 2214846491) (lf 1026906483658850332) (lf 2214846491) (lf 2214846491)) (node (lf 8486466157489704943750) (lf 1035953265466703936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007219) (lf 7305631310497920057364) (lf 2007219) (lf 2007219)) (lf 136348770959400))) (node (node (node (lf 7231862348606289805445) (lf 1035940073541779532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167038635) (lf 1080989262411497512) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531272257522515988) (lf 134703328591940) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277089) (lf 7305649331493499338784) (lf 3277089) (lf 3277089))) (node (node (lf 2214731789) (lf 116553870016536) (lf 2214731789) (lf 2214731789)) (node (lf 837769598262853778) (lf 119852807749684) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1802456) (lf 747672311913824264) (lf 1802456) (lf 1802456)) (node (lf 3539291) (lf 828759095439196208) (lf 3539291) (lf 3539291))) (node (node (lf 31337759301641) (lf 1035947767908483096) (lf 31337759301641) (lf 31337759301641)) (node (lf 1532063) (lf 1026922976333267002) (lf 1532063) (lf 1532063)) (node (lf 108807751488355205487820840) (lf 7231844329804901122060) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 126452897726488)) (node (node (lf 10805829789) (lf 9150548916650155622428) (lf 10805829789) (lf 10805829789)) (node (lf 5973352457) (lf 9150611993433217990732) (lf 5973352457) (lf 5973352457)) (node (lf 8121032761) (lf 7453313349478921994260) (lf 8121032761) (lf 8121032761)) (lf 1116987274916986924))) (node (node (node (lf 79174032212100) (lf 1035945571099918422) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351104630041640972) (lf 8412535047308448284716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311441748119) (lf 5903624711100845686792) (lf 119311441748119) (lf 119311441748119)) (node (lf 3522861) (lf 7305658340891777351716) (lf 3522861) (lf 3522861))) (node (node (lf 1543675923) (lf 1053936877918584856) (lf 1543675923) (lf 1543675923)) (node (lf 12282388631) (lf 981902372551442484) (lf 12282388631) (lf 12282388631)) (node (lf 15772442787) (lf 828737105206640648) (lf 15772442787) (lf 15772442787)) (node (lf 3391851) (lf 7969903268128231079992) (lf 3391851) (lf 3391851))) (node (node (lf 120407060603027) (lf 1080949679992406044) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 9150566947541339553850) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 7453250294686092181516) (lf 16175177957) (lf 16175177957)) (lf 85766202163211)) (node (node (lf 1351717) (lf 981879282806915112) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 8855473099850629562452) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3187075) (lf 6789122477532624715798) (lf 3187075) (lf 3187075)) (lf 128652189450292)))) (node (node (node (node (lf 1204359) (lf 1116994971498381370) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 1053944574500093992) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 8855491117547673960538) (lf 1695823) (lf 1695823)) (node (lf 3260687) (lf 882787995705966614) (lf 3260687) (lf 3260687))) (node (node (lf 112710479126669) (lf 1080992562489983082) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 8855392013067104190508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711885015) (lf 6125012661583527231496) (lf 16711885015) (lf 16711885015)) (node (lf 3547567) (lf 972867685371740196) (lf 3547567) (lf 3547567))) (node (node (lf 83418980732527781374738436) (lf 1026922976333217816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953443865) (lf 918834384642506806) (lf 35737953443865) (lf 35737953443865)) (node (lf 13208400238713586335814) (lf 6051198665889813790732) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3187075)) (node (node (lf 88521223397525) (lf 7822239228152575868956) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026937276495052932) (lf 1117009263874179136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7583965233) (lf 6272586620770541846548) (lf 7583965233) (lf 7583965233)) (lf 112155286634507))) (node (node (node (lf 4630618117) (lf 128649974513675) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 1080980466318344232) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430150867) (lf 1103463281961631756) (lf 14430150867) (lf 14430150867)) (node (lf 3244315) (lf 7453223280784909303834) (lf 3244315) (lf 3244315))) (node (node (lf 1187979) (lf 981870486713761816) (lf 1187979) (lf 1187979)) (node (lf 16107577488) (lf 9150666019036560490540) (lf 16107577488) (lf 16107577488)) (node (lf 1810645) (lf 7305649318299359805448) (lf 1810645) (lf 1810645)) (node (lf 3391829) (lf 7453376409769309945894) (lf 3391829) (lf 3391829))) (node (node (lf 118209782145171) (lf 963886874261880856) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685107371) (lf 9150548930943806783542) (lf 12685107371) (lf 12685107371)) (node (lf 66527500754985) (lf 6493929530858903093260) (lf 66527500754985) (lf 66527500754985)) (lf 9328656408)) (node (node (lf 6375596059) (lf 1116978477548437532) (lf 6375596059) (lf 6375596059)) (node (lf 4765294601) (lf 1053968763756265536) (lf 4765294601) (lf 4765294601)) (node (lf 134155586912434) (lf 720657311219318804) (lf 134155586912434) (lf 134155586912434)) (lf 94567328645164))) (node (node (node (lf 319495) (lf 1117004865827602443) (lf 319495) (lf 319495)) (node (lf 1053944578930204810) (lf 1117021358502264872) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 119311307530389) (lf 5460866824533992112136) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260711) (lf 7453250305681208459296) (lf 3260711) (lf 3260711))) (node (node (lf 3288473609) (lf 126450682626072) (lf 3288473609) (lf 3288473609)) (node (lf 11363446580124630417428) (lf 131948912050228) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1859683) (lf 7453250292487068925960) (lf 1859683) (lf 1859683)) (node (lf 3342687) (lf 7453376415266868084784) (lf 3342687) (lf 3342687))) (node (node (lf 31338296188937) (lf 1117018059967332376) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362477601) (lf 1116994970222854202) (lf 4362477601) (lf 4362477601)) (node (lf 199018785882154) (lf 720652912501719052) (lf 199018785882154) (lf 199018785882154)) (lf 131950455947288)) (node (node (lf 2617548835) (lf 9150566931048665137180) (lf 2617548835) (lf 2617548835)) (node (lf 12101532535098593280008) (lf 9150666036628746534988) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 136905573990584) (lf 882786896194338836) (lf 136905573990584) (lf 136905573990584)) (lf 9328656436))) (node (node (node (lf 1138699) (lf 1117010363385823243) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 8412553061706957799468) (lf 103915460059301) (lf 103915460059301)) (node (lf 118761685926038) (lf 7305577260705321746440) (lf 118761685926038) (lf 118761685926038)) (node (lf 3391797) (lf 7453250307880231714852) (lf 3391797) (lf 3391797))) (node (node (lf 10403094675) (lf 102258474123288) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 1026940568519524404) (lf 1515577) (lf 1515577)) (node (lf 57731139018789) (lf 7453376393276635529224) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539307) (lf 7453376426261984362564) (lf 3539307) (lf 3539307))) (node (node (lf 120409073868947) (lf 7527046286976412385308) (lf 120409073868947) (lf 120409073868947)) (node (lf 5704818755) (lf 9150639005135377612858) (lf 5704818755) (lf 5704818755)) (node (lf 15906676909) (lf 7231952416195958210572) (lf 15906676909) (lf 15906676909)) (lf 981870486713761803)) (node (node (lf 55528894341157) (lf 102258474123304) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 8412697199984778100822) (lf 44535388921869) (lf 44535388921869)) (node (lf 3350935) (lf 6272631657866327261206) (lf 3350935) (lf 3350935)) (lf 136347495333899))))) (node (node (node (node (node (lf 286725) (lf 1116992772206690358) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 126450682724392) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495237412451287052) (lf 9150611998930776129622) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3227913) (lf 7305658333195195957270) (lf 3227913) (lf 3227913))) (node (node (lf 1155211) (lf 1035953265466703883) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 963864884029161516) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526426882133) (lf 666607518621007880) (lf 66526426882133) (lf 66526426882133)) (node (lf 3359031) (lf 7231952429390097743908) (lf 3359031) (lf 3359031))) (node (node (lf 14161207443) (lf 119852807651352) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 1117018059967332404) (lf 35737953558569) (lf 35737953558569)) (node (lf 1603338648727093284) (lf 909801896888844296) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424627) (lf 107759119614020) (lf 3424627) (lf 3424627))) (node (node (lf 8043618172539877081226) (lf 9150359765465805717532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 1026932871938015296) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175161551) (lf 7453376395475658784780) (lf 16175161551) (lf 16175161551)) (lf 1116978478555529244))) (node (node (node (lf 1597579) (lf 116557561364544) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 125351036977192) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 8855491123045232099428) (lf 6375989323) (lf 6375989323)) (node (lf 3162391) (lf 891795196571336726) (lf 3162391) (lf 3162391))) (node (node (lf 6346382602072256233604) (lf 1117021359777448042) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 8855401020266358947884) (lf 35737416605737) (lf 35737416605737)) (node (lf 1558297154224275530) (lf 6125039683181291503624) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457353) (lf 6789194543922755797030) (lf 3457353) (lf 3457353))) (node (node (lf 116558702747794) (lf 117653516058648) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644513974) (lf 1035927976698970166) (lf 16644513974) (lf 16644513974)) (node (lf 127008828350631) (lf 7231790286609372577804) (lf 127008828350631) (lf 127008828350631)) (lf 126452897726475)) (node (node (lf 103914654638221) (lf 8043618171436002656284) (lf 103914654638221) (lf 103914654638221)) (node (lf 6912925767) (lf 1080981565829988416) (lf 6912925767) (lf 6912925767)) (node (lf 974899) (lf 693635711844433940) (lf 974899) (lf 974899)) (lf 126450682626059))) (node (node (node (lf 13221568645) (lf 136348502523968) (lf 13221568645) (lf 13221568645)) (node (lf 89464347826477860678582308) (lf 1117010363385823272) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14430134467) (lf 1103483075587145776) (lf 14430134467) (lf 14430134467)) (node (lf 3440925) (lf 7453313352777456877594) (lf 3440925) (lf 3440925))) (node (node (lf 1695883) (lf 1116978477548142616) (lf 1695883) (lf 1695883)) (node (lf 3557187603) (lf 963872580610506804) (lf 3557187603) (lf 3557187603)) (node (lf 14832738461) (lf 6494001586253917896712) (lf 14832738461) (lf 14832738461)) (node (lf 3359063) (lf 7305703380186586021930) (lf 3359063) (lf 3359063))) (node (node (lf 7896026205551422750854) (lf 1080980466318344216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550758555) (lf 9150620988537844842550) (lf 12550758555) (lf 12550758555)) (node (lf 8121032805) (lf 7231817308207136849932) (lf 8121032805) (lf 8121032805)) (lf 116557561364504)) (node (node (lf 1302683) (lf 8043735265026314502172) (lf 1302683) (lf 1302683)) (node (lf 5973270537) (lf 1117024657037197376) (lf 5973270537) (lf 5973270537)) (node (lf 8121147479) (lf 747678908983590932) (lf 8121147479) (lf 8121147479)) (lf 1035922479140667403))) (node (node (node (lf 1630343) (lf 1035944469373550603) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 981879282806980652) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 6272523563778688778248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162411) (lf 891800693458386976) (lf 3162411) (lf 3162411))) (node (node (lf 10805715085) (lf 837764092583575576) (lf 10805715085) (lf 10805715085)) (node (lf 11437512781245968695318) (lf 1117004865827602484) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15504023779) (lf 7305703361494888349704) (lf 15504023779) (lf 15504023779)) (node (lf 3457381) (lf 7453367412465659838520) (lf 3457381) (lf 3457381))) (node (node (lf 32437673631771) (lf 1117024657037197336) (lf 32437673631771) (lf 32437673631771)) (node (lf 13356277955) (lf 8043735281518988918842) (lf 13356277955) (lf 13356277955)) (node (lf 15772442795) (lf 7453223273088327909388) (lf 15772442795) (lf 15772442795)) (lf 85764591550475)) (node (node (lf 15235063971) (lf 9150620974244193681436) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 8412697198885266473044) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941693) (lf 7969885233938512265236) (lf 1941693) (lf 1941693)) (lf 125351036878859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954865381221548043) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 100059853537320) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886822541) (lf 9150639020528540401750) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195149) (lf 7305703369191469744150) (lf 3195149) (lf 3195149))) (node (node (lf 1155085) (lf 1080989262411497483) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 1053936877918748716) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882073) (lf 6789077433839769534472) (lf 66526426882073) (lf 66526426882073)) (node (lf 3440955) (lf 7305793448880598712356) (lf 3440955) (lf 3440955))) (node (node (lf 1220629) (lf 131948911951896) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 1080992560946430004) (lf 66524279136281) (lf 66524279136281)) (node (lf 1099008066820260036) (lf 74773099577352) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3252619) (lf 108858631127110) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 1026906483658752028) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 1117004865827602496) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925327) (lf 76972793921548) (lf 1925327) (lf 1925327)) (lf 94567328481320))) (node (node (node (lf 7158066364012550996100) (lf 119852807749643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 136347495432232) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695943) (lf 9150666050922397696102) (lf 1695943) (lf 1695943)) (node (lf 3293463) (lf 6272613645666841002010) (lf 3293463) (lf 3293463))) (node (node (lf 7527046286980775231620) (lf 774704900767711256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91880723694654925561987088) (lf 8634058105779951190060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120960977617050) (lf 720650712538939400) (lf 120960977617050) (lf 120960977617050)) (node (lf 3440973) (lf 7305739406784581795878) (lf 3440973) (lf 3440973))) (node (node (lf 47830433718291) (lf 128649974513688) (lf 47830433718291) (lf 47830433718291)) (node (lf 2031801) (lf 8412634131997808754742) (lf 2031801) (lf 2031801)) (node (lf 66527500755045) (lf 7969660049559096819724) (lf 66527500755045) (lf 66527500755045)) (lf 2684551179)) (node (node (lf 8117414157133615939724) (lf 954848888547180572) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035941177349128326) (lf 1053962166686400576) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1666396739890462770) (lf 6272613642368306118676) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 131950724382760))) (node (node (node (lf 11074183301) (lf 1026932874287022156) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1080983764853276712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043744303020015894674) (lf 134702523285560) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3178785) (lf 882790196339834906) (lf 3178785) (lf 3178785))) (node (node (lf 927828394321723526) (lf 102258474024984) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12282388627) (lf 112155286831156) (lf 12282388627) (lf 12282388627)) (node (lf 1576312102153994270) (lf 7453232278088559411208) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3440987) (lf 891806190077001770) (lf 3440987) (lf 3440987))) (node (node (lf 48929945346069) (lf 1053959967663112216) (lf 48929945346069) (lf 48929945346069)) (node (lf 12684992669) (lf 954865381221597242) (lf 12684992669) (lf 12684992669)) (node (lf 66528037642281) (lf 693631314737446924) (lf 66528037642281) (lf 66528037642281)) (lf 119856096296984)) (node (node (lf 87045020344130017658339344) (lf 8855392004271011168284) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5973254153) (lf 9150548943038434689100) (lf 5973254153) (lf 5973254153)) (node (lf 7986667575) (lf 6789194534027151147028) (lf 7986667575) (lf 7986667575)) (lf 1080958477897957420))) (node (node (node (lf 79790579942186610048679940) (lf 1117009264881107028) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1351106279510458404) (lf 1116987273641361452) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 103367511432038939215151174) (lf 630578721601978376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3440941) (lf 87967910314016) (lf 3440941) (lf 3440941))) (node (node (lf 11879587985) (lf 963864884028997656) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 1053958868151468084) (lf 101717107957911) (lf 101717107957911)) (node (lf 15772475619) (lf 7305739390291907379208) (lf 15772475619) (lf 15772475619)) (node (lf 3457383) (lf 891813886658396216) (lf 3457383) (lf 3457383))) (node (node (lf 85232590831888008332066826) (lf 954848888546983964) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 8855401027962940342330) (lf 13624729795) (lf 13624729795)) (node (lf 15906726117) (lf 747674510937079820) (lf 15906726117) (lf 15906726117)) (lf 85771235524636)) (node (node (lf 12013887651) (lf 94562295316520) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 8634103163766457532500) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 991297) (lf 81370840432660) (lf 991297) (lf 991297)) (lf 126453166161972)))) (node (node (node (node (lf 1335429) (lf 1080966172666970123) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 102258876825640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097464460) (lf 9150612001129799385178) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3162383) (lf 7969822184643240591382) (lf 3162383) (lf 3162383))) (node (node (lf 81000834017446539126980612) (lf 1080990361923141643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 8043735273822407524396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8120901657) (lf 675614716265152520) (lf 8120901657) (lf 8120901657)) (node (lf 3350935) (lf 7969885242734605287460) (lf 3350935) (lf 3350935))) (node (node (lf 46732801155093) (lf 102258876825624) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638497305) (lf 8486340043499488362550) (lf 31339638497305) (lf 31339638497305)) (node (lf 1099008066820014244) (lf 5534689831825006821388) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3473785) (lf 118754235842640) (lf 3473785) (lf 3473785))) (node (node (lf 1279039888305635340) (lf 1116978477548339228) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1026937276964839618) (lf 1035944469373550656) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584161873) (lf 675621313334919188) (lf 7584161873) (lf 7584161873)) (lf 9060220968))) (node (node (node (lf 2483101701) (lf 126450682822667) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 981901273039798312) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839167571) (lf 1103490769484300296) (lf 5839167571) (lf 5839167571)) (node (lf 3522841) (lf 7453205266386399789082) (lf 3522841) (lf 3522841))) (node (node (lf 385055) (lf 918820090991050776) (lf 385055) (lf 385055)) (node (lf 11879678096) (lf 9150611975841031946284) (lf 11879678096) (lf 11879678096)) (node (lf 14832853205) (lf 6493992579054663139336) (lf 14832853205) (lf 14832853205)) (node (lf 3178833) (lf 828753597209968678) (lf 3178833) (lf 3178833))) (node (node (lf 84023517438318590189256710) (lf 963882476215304216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 172627285327898) (lf 8634031089679745056822) (lf 172627285327898) (lf 172627285327898)) (node (lf 7584161895) (lf 5903633720499123699724) (lf 7584161895) (lf 7584161895)) (lf 102258473893899)) (node (node (lf 2214846487) (lf 1035913683047809052) (lf 2214846487) (lf 2214846487)) (node (lf 5436399685) (lf 1053967664244621376) (lf 5436399685) (lf 5436399685)) (node (lf 1859795) (lf 7453205263087864905748) (lf 1859795) (lf 1859795)) (lf 94561490010123))) (node (node (node (lf 1105927) (lf 1035940071326973963) (lf 1105927) (lf 1105927)) (node (lf 129205167022243) (lf 1117018059967332392) (lf 129205167022243) (lf 129205167022243)) (node (lf 1531270608053633044) (lf 134703462613062) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178789) (lf 738678306798600224) (lf 3178789) (lf 3178789))) (node (node (lf 3288473613) (lf 117653515862040) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579237) (lf 125351036977204) (lf 31339638579237) (lf 31339638579237)) (node (lf 14765719712) (lf 6494019600652427411464) (lf 14765719712) (lf 14765719712)) (node (lf 3211615) (lf 7305793455477668479024) (lf 3211615) (lf 3211615))) (node (node (lf 18143619751945) (lf 1080983764853276696) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499295) (lf 1035930175722225722) (lf 1499295) (lf 1499295)) (node (lf 1925227) (lf 7305631306099873546252) (lf 1925227) (lf 1925227)) (lf 126453166161944)) (node (node (lf 10805813393) (lf 8412697168098940895260) (lf 10805813393) (lf 10805813393)) (node (lf 7047094281) (lf 8634112166567665778764) (lf 7047094281) (lf 7047094281)) (node (lf 13872496543862660726840) (lf 828743701605318676) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 100064618266676))) (node (node (node (lf 9195012228) (lf 1035945568885194763) (lf 9195012228) (lf 9195012228)) (node (lf 1351106279510409228) (lf 9150404810258172526636) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311441649815) (lf 6124985639985762959368) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178801) (lf 7453232293481722200100) (lf 3178801) (lf 3178801))) (node (node (lf 1812111379) (lf 1080958476085461016) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 1026938369496236084) (lf 100617327796375) (lf 100617327796375)) (node (lf 8634112179769926238370) (lf 7305793433487435923464) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3441003) (lf 909828286778523704) (lf 3441003) (lf 3441003))) (node (node (lf 120409073885339) (lf 1116978477548240924) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 9150611983537613340730) (lf 15235375299) (lf 15235375299)) (node (lf 16175177933) (lf 765688907835981836) (lf 16175177933) (lf 16175177933)) (lf 954848888546885643)) (node (node (lf 29140078370853) (lf 1080958476085461032) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478159274122) (lf 9150621005030519259220) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3195139) (lf 7305631311597431685142) (lf 3195139) (lf 3195139)) (lf 131950455947316)))) (node (node (node (node (lf 1335431) (lf 112155286831115) (lf 1335431) (lf 1335431)) (node (lf 100066766635142) (lf 1080966172666970152) (lf 100066766635142) (lf 100066766635142)) (node (lf 5436465227) (lf 9150639022727563657306) (lf 5436465227) (lf 5436465227)) (node (lf 3293455) (lf 882787997316579350) (lf 3293455) (lf 3293455))) (node (node (lf 112711552868493) (lf 1080992560946429963) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 9150539918246993887276) (lf 3288719403) (lf 3288719403)) (node (lf 16711885013) (lf 6272586614173472079880) (lf 16711885013) (lf 16711885013)) (node (lf 3359043) (lf 90166933454884) (lf 3359043) (lf 3359043))) (node (node (lf 117108525670547) (lf 1080966172666970136) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023593) (lf 954863182198341686) (lf 66524816023593) (lf 66524816023593)) (node (lf 13208400238713586335782) (lf 6124985642184786214924) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3219847)) (node (node (lf 88521223397517) (lf 8633895967397272535068) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276964839556) (lf 981902372551442496) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177905) (lf 6789095454835348815892) (lf 16175177905) (lf 16175177905)) (lf 112159514787880))) (node (node (node (lf 2483200005) (lf 128652189450304) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 1117009263874179112) (lf 57728185999397) (lf 57728185999397)) (node (lf 14698586323) (lf 1103475376589717516) (lf 14698586323) (lf 14698586323)) (node (lf 3277083) (lf 7305658335394219212826) (lf 3277083) (lf 3277083))) (node (node (lf 1187975) (lf 1026906483658555416) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 100059853537332) (lf 1466419) (lf 1466419)) (node (lf 1810637) (lf 7453223270889304653832) (lf 1810637) (lf 1810637)) (node (lf 3424597) (lf 891803991053746214) (lf 3424597) (lf 3424597))) (node (node (lf 819742003734659206) (lf 981901273039798296) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107355) (lf 8412697182392592056374) (lf 12685107355) (lf 12685107355)) (node (lf 7047274537) (lf 7305586270103599759372) (lf 7047274537) (lf 7047274537)) (lf 112159246352408)) (node (node (lf 6375596055) (lf 7822338307344378200092) (lf 6375596055) (lf 6375596055)) (node (lf 5973352519) (lf 1080990361923141696) (lf 5973352519) (lf 5973352519)) (node (lf 2040053) (lf 6272631656766815633428) (lf 2040053) (lf 2040053)) (lf 918828887084204043))) (node (node (node (lf 581639) (lf 1117004867103031372) (lf 581639) (lf 581639)) (node (lf 8633913990596238000266) (lf 1117024657037197352) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510599237829) (lf 5682227753418909384712) (lf 121510599237829) (lf 121510599237829)) (node (lf 3309863) (lf 828750299346173984) (lf 3309863) (lf 3309863))) (node (node (lf 5435957257) (lf 128649974317080) (lf 5435957257) (lf 5435957257)) (node (lf 1387137825643986964) (lf 136347495432244) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6913040483) (lf 765686709752250376) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 891809488611885104) (lf 3514795) (lf 3514795))) (node (node (lf 84628054252200188107210772) (lf 1053968763756265496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1441187618644951072) (lf 7822338323837052616762) (lf 1441187618644951072) (lf 1441187618644951072)) (node (lf 1630361895557480490) (lf 720652913172807692) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 131948911722507)) (node (node (lf 2886000675) (lf 8634103132980131954716) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8043744303011894837332) (lf 1663051) (lf 1663051)) (node (lf 2007277) (lf 7969876226739257507860) (lf 2007277) (lf 2007277)) (lf 112155286732811))) (node (node (node (lf 106507) (lf 1035947767908483083) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 8486340038001930223660) (lf 95119232770189) (lf 95119232770189)) (node (lf 118761685827734) (lf 7453151213295266594824) (lf 118761685827734) (lf 118761685827734)) (node (lf 3424565) (lf 765702103586127908) (lf 3424565) (lf 3424565))) (node (node (lf 12013707411) (lf 4295393304) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 1035947767908483124) (lf 35737953558581) (lf 35737953558581)) (node (lf 1603338648727339076) (lf 891787498379329544) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3285391) (lf 891820483728162884) (lf 3285391) (lf 3285391))) (node (node (lf 6862900449933387776138) (lf 7822194192156302082076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6778560579) (lf 9150666026733141884986) (lf 6778560579) (lf 6778560579)) (node (lf 15906480301) (lf 7453313345080875483148) (lf 15906480301) (lf 15906480301)) (lf 1026906486276390940)) (node (node (lf 55528894275589) (lf 4295393320) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336231399437) (lf 8486484176279750525014) (lf 42336231399437) (lf 42336231399437)) (node (lf 3514795) (lf 6493992586751244533782) (lf 3514795) (lf 3514795)) (lf 136348770959412))))) (node (node (node (node (node (lf 155659) (lf 1116992772475125814) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 128649974415400) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886871749) (lf 8634112172065223917654) (lf 130305886871749) (lf 130305886871749)) (node (lf 3260681) (lf 747680008495218710) (lf 3260681) (lf 3260681))) (node (node (lf 1269899) (lf 1035953267949748324) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 981879282807078956) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106603545) (lf 5903633718300100444168) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522871) (lf 7305739405685070168100) (lf 3522871) (lf 3522871))) (node (node (lf 12013756563) (lf 125351036878872) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 1053968763756265524) (lf 35737953558553) (lf 35737953558553)) (node (lf 130307497681093) (lf 909801897828368392) (lf 130307497681093) (lf 130307497681093)) (node (lf 3473779) (lf 909835983359918150) (lf 3473779) (lf 3473779))) (node (node (lf 1286173) (lf 85766202359836) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 1035940071326974016) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974503) (lf 891789697402585100) (lf 1974503) (lf 1974503)) (lf 1116978477548142603))) (node (node (node (lf 1335443) (lf 117656804573248) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 126450682822696) (lf 31338833174565) (lf 31338833174565)) (node (lf 6375989319) (lf 9150639028225121796196) (lf 6375989319) (lf 6375989319)) (node (lf 3211543) (lf 909809595080851478) (lf 3211543) (lf 3211543))) (node (node (lf 7526974222789667537028) (lf 1117024657037197323) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695672361) (lf 9150548925446248644652) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558295504352788506) (lf 6789122469836043321352) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195211) (lf 7305703377987562766374) (lf 3195211) (lf 3195211))) (node (node (lf 116558232961156) (lf 119852807749656) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513974) (lf 1053942375476887606) (lf 16644513974) (lf 16644513974)) (node (lf 15503777959) (lf 7305577262904345001996) (lf 15503777959) (lf 15503777959)) (lf 85770966892568)) (node (node (lf 121506840682637) (lf 8855274910680699322396) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 1117010363385823296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811091) (lf 7969687075554907602964) (lf 811091) (lf 811091)) (lf 126453166161960))) (node (node (node (lf 10000375941) (lf 136347495432203) (lf 10000375941) (lf 10000375941)) (node (lf 89464347826477860678565896) (lf 1026940568519524392) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14430134419) (lf 1103489673193881656) (lf 14430134419) (lf 14430134419)) (node (lf 3473693) (lf 828746999200677914) (lf 3473693) (lf 3473693))) (node (node (lf 1302663) (lf 94560953106456) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 1035930175722176564) (lf 3959873587) (lf 3959873587)) (node (lf 52232909938767) (lf 6789149491433807593480) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408215) (lf 792726999885283370) (lf 3408215) (lf 3408215))) (node (node (lf 18143619768341) (lf 1117009263874179096) (lf 18143619768341) (lf 18143619768341)) (node (lf 846779546229620890) (lf 9150639002936354357302) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66527500738601) (lf 7305604284502109274124) (lf 66527500738601) (lf 66527500738601)) (lf 117656804573208)) (node (node (lf 1302679) (lf 8412670146501176623132) (lf 1302679) (lf 1302679)) (node (lf 7047012361) (lf 8634031101774372962380) (lf 7047012361) (lf 7047012361)) (node (lf 8121147447) (lf 6494019607249497178132) (lf 8121147447) (lf 8121147447)) (lf 1053936877918584843))) (node (node (node (lf 1122313) (lf 1053958868151468043) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1026915279751774252) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834291348) (lf 6493884492663606050824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244331) (lf 891800694129475616) (lf 3244331) (lf 3244331))) (node (node (lf 11879456909) (lf 94562295316504) (lf 11879456909) (lf 11879456909)) (node (lf 93696104703966975552176150) (lf 981901273039798324) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15772459235) (lf 7453277314084833198088) (lf 15772459235) (lf 15772459235)) (node (lf 3506533) (lf 882806687403638840) (lf 3506533) (lf 3506533))) (node (node (lf 50031738724379) (lf 774704900767809564) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 8412670162993851039802) (lf 13624713411) (lf 13624713411)) (node (lf 15772246187) (lf 738667311682322444) (lf 15772246187) (lf 15772246187)) (lf 85771235426332)) (node (node (lf 11476983971) (lf 9150638988642703196188) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 8634058127770183745620) (lf 120410282221763) (lf 120410282221763)) (node (lf 1810621) (lf 891794097059708948) (lf 1810621) (lf 1810621)) (lf 125353654517812)))) (node (node (node (node (lf 1106053) (lf 981886979388424203) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 981884780365135912) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062970472097464516) (lf 9150666042126304673878) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 3244301) (lf 792716004769005590) (lf 3244301) (lf 3244301))) (node (node (lf 42334217805837) (lf 1117018059967332363) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 1080958476085624876) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120901717) (lf 7231799291609604079624) (lf 8120901717) (lf 8120901717)) (node (lf 3473723) (lf 882795692287361060) (lf 3473723) (lf 3473723))) (node (node (lf 29139004465171) (lf 136347495333912) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542185) (lf 1117021358502264884) (lf 35737953542185) (lf 35737953542185)) (node (lf 1099008066820260004) (lf 74773770665992) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375481) (lf 972886378143219782) (lf 3375481) (lf 3375481))) (node (node (lf 18143888187405) (lf 1035913683047710748) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 963886874261880896) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892559) (lf 76972794036236) (lf 1892559) (lf 1892559)) (lf 3489988619))) (node (node (node (lf 1089541) (lf 119856096297024) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 954875276826345512) (lf 57727649128487) (lf 57727649128487)) (node (lf 7583965261) (lf 9150666053121420951658) (lf 7583965261) (lf 7583965261)) (node (lf 3326231) (lf 6789122479731647971354) (lf 3326231) (lf 3326231))) (node (node (lf 139275) (lf 85765396856856) (lf 139275) (lf 139275)) (node (lf 91882494582086001678942224) (lf 8855419034664868462636) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120960977551514) (lf 720650714149552136) (lf 120960977551514) (lf 120960977551514)) (node (lf 3457357) (lf 7453313359374526644262) (lf 3457357) (lf 3457357))) (node (node (lf 47830836387863) (lf 131948912050200) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 8633995060882726027318) (lf 1531963) (lf 1531963)) (node (lf 7047274597) (lf 666609716973174796) (lf 7047274597) (lf 7047274597)) (lf 9328459800)) (node (node (lf 8117414155484147122316) (lf 963856087936139292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575395639430) (lf 1080983764853276736) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007267) (lf 6789122476433113088020) (lf 2007267) (lf 2007267)) (lf 136348502523944))) (node (node (node (lf 13221666949) (lf 1026932871938015243) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1117012562409111592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 1103490773510832196) (lf 1744981) (lf 1744981)) (node (lf 3211553) (lf 7453376403172240179226) (lf 3211553) (lf 3211553))) (node (node (lf 1187857) (lf 4295295000) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 116553870213172) (lf 12550824099) (lf 12550824099)) (node (lf 12913148743045081579550) (lf 747672310303211528) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3473755) (lf 909820590197129258) (lf 3473755) (lf 3473755))) (node (node (lf 18143619768329) (lf 1117010363385823256) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916332482716) (lf 963872580610555962) (lf 103916332482716) (lf 103916332482716)) (node (lf 7584161833) (lf 6272613637970259607564) (lf 7584161833) (lf 7584161833)) (lf 125351036649483)) (node (node (lf 10625473221738958618640) (lf 9150539909450900865052) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7046995977) (lf 9150566957436944203852) (lf 7046995977) (lf 7046995977)) (node (lf 2039929) (lf 792714905257377812) (lf 2039929) (lf 2039929)) (lf 1116987274648551468))) (node (node (node (lf 79174032212100) (lf 1117009263874179083) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068262641749675245580) (lf 819749694476828716) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 103367511405016791359471638) (lf 5534689829625983565832) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3457325) (lf 6494001601647080685604) (lf 3457325) (lf 3457325))) (node (node (lf 792721505079361672) (lf 1026915279751708696) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12416639143) (lf 1080980466318344244) (lf 12416639143) (lf 12416639143)) (node (lf 15504007363) (lf 828737103596027912) (lf 15504007363) (lf 15504007363)) (node (lf 3309929) (lf 891813888269008952) (lf 3309929) (lf 3309929))) (node (node (lf 85232590957989897410068490) (lf 981870486713860124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 8412697184591615311930) (lf 14161600707) (lf 14161600707)) (node (lf 15906726093) (lf 7231889365801174908940) (lf 15906726093) (lf 15906726093)) (lf 819740897712504843)) (node (node (lf 15235113123) (lf 954857684640038952) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 8855464092651374805076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 925761) (lf 81370840547348) (lf 925761) (lf 925761)) (lf 128651921014836)))) (node (node (node (node (lf 1597573) (lf 1080966174479351866) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 981886979388424232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854107422429315212) (lf 8634112174264247173210) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3211535) (lf 828744801788035094) (lf 3211535) (lf 3211535))) (node (node (lf 95117487743109) (lf 1117019159478976523) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488486540) (lf 8412670155297269645356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564384981) (lf 675614717875765256) (lf 14564384981) (lf 14564384981)) (node (lf 3408193) (lf 891802893152731172) (lf 3408193) (lf 3408193))) (node (node (lf 46732801187861) (lf 954865381221548056) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119913) (lf 8855274924974350483510) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455)) (lf 3506553)) (node (node (lf 1279038238836817932) (lf 819740898383806492) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 954875284410613892) (lf 1053958868151468096) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584161841) (lf 675621314945531924) (lf 7584161841) (lf 7584161841)) (lf 4295294987))) (node (node (node (lf 1409392645) (lf 126453166161984) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 1026937269984591912) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 134699301863432) (lf 6107603027) (lf 6107603027)) (node (lf 3162395) (lf 720660608143589402) (lf 3162395) (lf 3162395))) (node (node (lf 647215) (lf 954848888546885656) (lf 647215) (lf 647215)) (node (lf 16107577516) (lf 9150620983040286703660) (lf 16107577516) (lf 16107577516)) (node (lf 14832853197) (lf 6789140484234552836104) (lf 14832853197) (lf 14832853197)) (node (lf 3342673) (lf 828753597881057318) (lf 3342673) (lf 3342673))) (node (node (lf 84023517546408279781031942) (lf 1035940071326973976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 8855392018564662329398) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 62129454243881) (lf 6051207673089068548108) (lf 62129454243881) (lf 62129454243881)) (lf 9060220952)) (node (node (lf 6375612447) (lf 1053928081825726492) (lf 6375612447) (lf 6375612447)) (node (lf 5973270597) (lf 1080989262411497536) (lf 5973270597) (lf 5973270597)) (node (lf 1859763) (lf 720657309608706068) (lf 1859763) (lf 1859763)) (lf 94567060209708))) (node (node (node (lf 73735) (lf 1053954470104891403) (lf 73735) (lf 73735)) (node (lf 837764100167843978) (lf 1080990361923141672) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1531272257522401300) (lf 134703462809670) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162407) (lf 6789149504627947126816) (lf 3162407) (lf 3162407))) (node (node (lf 5435957261) (lf 119852807553048) (lf 5435957261) (lf 5435957261)) (node (lf 1387139475112869924) (lf 126450682822708) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1802400) (lf 6789167505832317108232) (lf 1802400) (lf 1802400)) (node (lf 3277151) (lf 882802289357127728) (lf 3277151) (lf 3277151))) (node (node (lf 31338296188949) (lf 1117012562409111576) (lf 31338296188949) (lf 31338296188949)) (node (lf 12483739806) (lf 1053944574500143162) (lf 12483739806) (lf 12483739806)) (node (lf 199018786078794) (lf 7453205258689818394636) (lf 199018786078794) (lf 199018786078794)) (lf 128649974185995)) (node (node (lf 88521290514576) (lf 8634058096983858167836) (lf 88521290514576) (lf 88521290514576)) (node (lf 7047159817) (lf 9150621000632472748108) (lf 7047159817) (lf 7047159817)) (node (lf 16712106200) (lf 828743702276407316) (lf 16712106200) (lf 16712106200)) (lf 9060220980))) (node (node (node (lf 9664798854) (lf 1080981567373705302) (lf 9664798854) (lf 9664798854)) (node (lf 97318390292645) (lf 837764092986343468) (lf 97318390292645) (lf 97318390292645)) (node (lf 118211661586583) (lf 6789068426640514777096) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244337) (lf 747687705076613156) (lf 3244337) (lf 3244337))) (node (node (lf 1812127763) (lf 1116987273641295896) (lf 1812127763) (lf 1812127763)) (node (lf 12282290327) (lf 1035945568885194804) (lf 12282290327) (lf 12282290327)) (node (lf 1876069) (lf 882780299124572168) (lf 1876069) (lf 1876069)) (node (lf 3457387) (lf 101162049732664) (lf 3457387) (lf 3457387))) (node (node (lf 120407194820755) (lf 774704901304713244) (lf 120407194820755) (lf 120407194820755)) (node (lf 8338874188302428700867) (lf 8855473085556978401338) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 765688909446594572) (lf 16175177901) (lf 16175177901)) (lf 954848892238331932)) (node (node (lf 55528357437477) (lf 1116987273641295912) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 9150639019429028773972) (lf 1679437) (lf 1679437)) (node (lf 3227907) (lf 720658409120333846) (lf 3227907) (lf 3227907)) (lf 131948911951883)))) (node (node (node (node (lf 1597575) (lf 112159514787904) (lf 1597575) (lf 1597575)) (node (lf 126455045701766) (lf 116553870213160) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465223) (lf 9150666044325327929434) (lf 5436465223) (lf 5436465223)) (node (lf 3326223) (lf 7453376400973216923670) (lf 3326223) (lf 3326223))) (node (node (lf 95118293049477) (lf 1080992562758418538) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 8043744281021662281772) (lf 3288719399) (lf 3288719399)) (node (lf 136354006221012) (lf 7305604282303086018568) (lf 136354006221012) (lf 136354006221012)) (node (lf 3211591) (lf 90166933569572) (lf 3211591) (lf 3211591))) (node (node (lf 117108525670533) (lf 1116994970222805016) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023577) (lf 963870381587300406) (lf 66524816023577) (lf 66524816023577)) (node (lf 108203214755541699262988326) (lf 6272559594774731063308) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3416479)) (node (node (lf 103914654638235) (lf 9150404801462079504412) (lf 103914654638235) (lf 103914654638235)) (node (lf 1630279) (lf 1026938369496236096) (lf 1630279) (lf 1630279)) (node (lf 16175169712) (lf 7231817312605183361044) (lf 16175169712) (lf 16175169712)) (lf 116553870016523))) (node (node (node (lf 9463472261) (lf 131950455947328) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 981902372551442472) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916739) (lf 1103483073708097556) (lf 14295916739) (lf 14295916739)) (node (lf 3326235) (lf 7453250302382673575962) (lf 3326235) (lf 3326235))) (node (node (lf 1302673) (lf 1035913683047514136) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 963870381587218484) (lf 3691421747) (lf 3691421747)) (node (lf 1810589) (lf 738665111048454152) (lf 1810589) (lf 1810589)) (node (lf 3473749) (lf 891803992664358950) (lf 3473749) (lf 3473749))) (node (node (lf 963857191810515078) (lf 1026937269984591896) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916399583387) (lf 8855419040162426601526) (lf 103916399583387) (lf 103916399583387)) (node (lf 66528037642341) (lf 675616916899020812) (lf 66528037642341) (lf 66528037642341)) (lf 112159514787864)) (node (node (lf 10805829787) (lf 8633995046589074866204) (lf 10805829787) (lf 10805829787)) (node (lf 7047094343) (lf 1117019159478976576) (lf 7047094343) (lf 7047094343)) (node (lf 2007269) (lf 6493992585651732906004) (lf 2007269) (lf 2007269)) (lf 954857684640038923))) (node (node (node (lf 1122439) (lf 963886874261880843) (lf 1122439) (lf 1122439)) (node (lf 1053944578863022218) (lf 94562295382060) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311307415701) (lf 5903588682303826657288) (lf 119311307415701) (lf 119311307415701)) (node (lf 3408169) (lf 882793494874718240) (lf 3408169) (lf 3408169))) (node (node (lf 3288604689) (lf 131948911853592) (lf 3288604689) (lf 3288604689)) (node (lf 1387139475112755220) (lf 954875276826345524) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 7181475939) (lf 765686710423339016) (lf 7181475939) (lf 7181475939)) (node (lf 3375461) (lf 891809490222497840) (lf 3375461) (lf 3375461))) (node (node (lf 84628054252200188107210760) (lf 1080990361923141656) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1597507) (lf 7896125300132025040954) (lf 1597507) (lf 1597507)) (node (lf 1630361895557480490) (lf 6272631652368769122316) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 136348502523928)) (node (node (lf 11208532131) (lf 9150611967044938924060) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 8486466160781729382484) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007261) (lf 882786897804951572) (lf 2007261) (lf 2007261)) (lf 116553870114827))) (node (node (node (lf 221195) (lf 1080983764853276683) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 9150422824656682041388) (lf 130303739125925) (lf 130303739125925)) (node (lf 118211594469526) (lf 666607517010395144) (lf 118211594469526) (lf 118211594469526)) (node (lf 3473717) (lf 6789194542823244169252) (lf 3473717) (lf 3473717))) (node (node (lf 14161191059) (lf 112155286732824) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 1080983764853276724) (lf 31339772813353) (lf 31339772813353)) (node (lf 1603338648727339044) (lf 7969885227341442498568) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3482023) (lf 891820485338775620) (lf 3482023) (lf 3482023))) (node (node (lf 8043492070650799079562) (lf 8043555121041219354652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5704884293) (lf 954875276826345536) (lf 5704884293) (lf 5704884293)) (node (lf 8855504637150434525356) (lf 828739302619283468) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1035913683047514123)) (node (node (lf 88255274378863047984037892) (lf 116553870114856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 8855419057754612645974) (lf 44535388872717) (lf 44535388872717)) (node (lf 3547567) (lf 7305649325995941199894) (lf 3547567) (lf 3547567)) (lf 100064618348598))))))
set_option maxRecDepth 524288 in
private def p24917 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93e0488613049d0ab615785ef0559069e0d281a70bd11c1e38385e886d70dac1b485ba8e0f0124147840d0151181614786048e0b1a1433c46ff808201c237ec43706fe114237bc07d1f11083602d820c842f016c10b43a7884a0e9a378c1b51f31197603e865c8dc70f4c7a2406d80ae01b204ac07d0129093e040824e82db01fc0b6416f80fe05ba048c07d0121086602d8218842b016c10a413780b204da09ac059026904ce02c813287c3020c1f0409380fa024a1f1c08307c51b7638987048d371c4c37146438e3e190a006c70d0019188e38686228c2b1c6c30a45f18e3617c234cc69b0d311a4e34d86928d071a6c34146738d3619ca331c69b0cc5192e34d864a8c6b1a6c31a46d18dba1b42360c6dd0d811ac636e86b08c931b7432446ef8dfe1bda376c6ff0dd91abe37f86ae8d4b1bfc35246e58dfe1b922fbc7210bed0d8e39083628db71c8437846958d2a1b6a36cc6d90ddd1b5e37e86d68ca71bf432945f58e3a17d22d6c70b0b591c0638485ac8d3b1c1c2d645f78e0216b21b1c69d06c500362fb800c8beb17d400645f18be200320d9c05b1ef103d60d980f49eaf02247ab4f4981123d221f6c08b07d902b604280ac81530214054450f8b7e143a10ec06304390fbe04583ee87e7022c1f9422180c6088210fc063043d088e031822284bf022412f42578112095a12cc08904b10976044825c88c7170423143ad80ca0eb209ec0610279050e0308142828b01840a2407780be01da053c085014d029604280a481570214055414180c2050209fc061027d14362df850c8a2b16fc28a45118b7e1442289c5bf0a25119e2e0846688c3170423044658b82119278ec0871e3905fe043817e82fb021c0be4183810e060a1d7c065075d0ec603283b0875701941d54f3f86da3cfa79bc0451e6d181614685e882d718143868651039d03d603f80f5031205aa7d5c56f0bd13e3633f866f8dfe19ba0d5c0db1f1906a60d585e703513ea67d4818b031234a27d4cd57031a36d21d9c06507651aa634a86a88c6f1c6c31b4f9981e6051c09940b9899602e47cc86d68c37186c05c406f807e017c0374073808601ca7c4cf89012901e602280788d3f18e434f4fa78a36084c3754fa58392135a10bc21701713de61508f788d4f1c743534f7f811203321f8c08b07e11c0e15980cc87eb022c1fa466781820aea30fc61f07e9197601880948c5b3e44333461f803e033230cc61f017107360a781cc8c2b185405c420d841a0852109c71f0e0616b2005c057045200d403640058dfa194c0e7400380ae000c36c865d0426002c0028f7e8007015c304862d0005085e30c82169f47078414b4fa19ede3e4a7c4cf8901713e7e0f082048c2f185c05c4f7183be3e02126c08104991a2e38f868a839b015c06c81b5039a04cc31486508cd30b047b846138cd21b643094f8b81ce0a1c15a46b7810a039c1438f8a8bf717ec35b4f9d9f3a242c576811313213e767ce8111022a272a7cec943022e23027cdc67f0cc31bfc3304f998dfa186a365c71f0d95187630e80b88d771c7c35d4f9785820b627cac2c106653e4e16082d69f0f038c7c34f7b80c2071c7bd4f8f85823e3a332c71b0cc9196638686589f231c343024f8d80b608b47c64f8380b202e47c181369f1f0b5c0f583328d131c843444f8d806601b2306c71d0c1919d633a82ae9efb16b47be86de9f17012405246198c3219627c2c05b1f093e2630a871b0c153e1e042803f014917ee05c85fb0c3d3e160ee8214874f0d8423583a6800701b400181328c531c343144f838c52186638686188c4b1c6c3124f7781723ddc3004f8180c60bbc10e463d8dfa18f232bc71b0cad17ce2f986248c731c7431c4181810e0602326c0bf056917ce2f9864d039d01be071806e8c5718ac37e865a9eff04cc03686250e361802310c71d0c413df6390870084b7022412d45f98bf21972379c71f0de53dee178813c841b197405c85f90c39081e103801504193de60ee82128ceb02e433a8f778e3618527bac06303be087203ac05f00e93dae03181df043d1a1e00b802b0409061604381848bff17fc34341eb9ed61a220f4c1e903d616ea7b9c16703253dc616c8f6f8e2219ee38f867a9edb3d0401646858e421a127b5c7210cf13da621b845285cb04c417247058e0a16b27b3c6450d7b1c4c35e45d98b7a1762319c68102c217f62fe86329ecb0e947b1c06b19d93d8635c86c98e421b227afc0ed0569175e2de85d68d8b1c843624f5d8c8a19f6389867c9eb7009c01484f49eb3131404d81d503593d5e0f782589eab13042bc838d081d3d4e2d7849d0bad3d462418f4f886a11427a6c01300520e5a7a5c3470112078412c4f4983c209ec12b4f2f86da3cba685c08b08520db41fa43c38786342c1df8cfe87873d1468783c319f93d1e1a483469e8b0f441de8d028d431a8437e862a9e870314064802c9e83078c0f285ba9e7f019421483aa9e7b2aec1a48b7c9e7712f420a4f398b6a11ea79bc0e900e3017c0384f35897a1062799ca9106922d6a798c57d0bd1176e2de85da80e7017c07580729e5f022c21483ec9e5b15f42d88f2b898a0d342f44f29898a17a2793c3df0ab53c9638886e18e3e1b82791c5b10afa3c8625e85e89e3f0f7c2534f1d821205fa78dc43f088200b278cc2c706613c5e10783050489) (q (ReplayFast.packedGroup 6 0x26340898ae897a3137c2718bd0a17b10ec2dd50bb808201d285cc38308ae1afc36186e50d06140c2d482daa16f0e0c85ac4df09f942ce2d185a520cd42c625f84d6a15f0e042a284fca15b07047bf4f499e92093a855c3e9082d42a6272850ca14f1ac43734ff58a1e14340288ff4a003137c8008556a14b137c851c6df21431b6c2ab509f89c6155a84ec34d0afa028c14b509b83ee0a9413a5099809602b284bc30b041e3ada84ac4df09fe35366a686e8a127043416d5091822641b2441c16720de220a847c2a10c294236011821ca11712742ed50898936176a83ec4bd20f9421e2da850ea10b0e14380c70121071b0422850818ae617a283fc4c5082936766d78d9d0316348a83ec5751b5941ee27f90798dca19fa83bc2bf02220b6283ac2bf05b1225e25d8497112d3ede05d8fb6a0e719ec7c947e78fce07d40fd87a28fcf1e440fb87e69b5b022c04284149a9f137c27f4d41811235046a7818b031a36b26a7cd41010a022468f81891a9d41c61ef8556a0c3150c27f44a587be129224cc4990bad1f860458087096a41823a2d0710fc21ccc08b87448fc3044c08887e0a0e31cac3b681150eed0b962e682e4a0df022c04384b3095d41b621a848708a541ae12583df1cf541a626f824b07be1572833c45320cb0b64831c6830d853f0604280210022021c7e081a8a0c310f4258505f8a861eca7dec0c31f793f7e7ef8298a0bb15dc14b4e2d8dde1a3a6cdc1f7203935060428089010e3504716818f1b35352e0c781891a95416e2f58816a0b317b4405505783ce087a82ac04b015128be51b8381145d07b60f681ef0b75414e2dd81ef068d17c602d81db0be141460e2834502f9413e076904d83820332825c4bd080e17a2824c42d0761411e0f08256a08b110c432504389be140a820c0510c4140fe7bf80cd010e0d1a426c37f0706213281ec3fb07f2349281dd031065540e62f78c2ea06f17bc60f5035976240ce2f58baea063126c2eb437186e214841d6424d84ca0932309c04d024d09360488613049940be0e083568c5b18b4126502d83ba0932815c051005940a627785baa04f027414b5025838604040a2501188524042811c1c5068a0d5a810c497072d407e26280a30361407626e84fea03712ec2f450198976118280bc443095904ae07d817c824b04ac0098124a02b3d9c0cb50138ad617a2808c36d075940162bd85e8a00313f434d86f49ff315cc2cf439d89d608042874395872a005c1ce4ff586ce0e5a6a6c68305ad34ce21e846486d316d4287850d00a20da41cb48978876118a44ac6db0cd5224e1c68512910b07ac7cb487d84a63d1a346c6bd0d1921d625c886582ea12b242ac4eb00591fae03f80831fe210dc36686bd08a51f1608f84648f4b13ac274802c8eff10f42554335866a1b3c37786af010601f441a88930fd6215420283790efe178c25d8865070a3ed4442477f866a1b3c377883511260cd4367877f112a1b4c349866f0f4a21d42b887c48fd71dfc44a83350da61a4c367866f097a15bc3d2c07d010221f42f487eb0f4a1f123f5c07f01020d243f5487d8b7a225a43ac3350d9e19bc03e80810f4b09c415387a4906b020c040855a8eff0cd436786ef1fe91c961a485e8866b01fc041833508661c94253887c8e4b20d419a858920021c9403d807f010601f404084490886112c1d988750efe135c0e08fef1a9a351c235813f1a651dfe225858909520714409817d068a135c7f78d72866b0cd43bf883520021c9403d88138b12403c26b4335a00220d426b81c910263fe419a4813906a01fc03e85bf110a160c0ca88930c8e1bbc7fd4335a002401443e84ad00fe01f404085e9032a0cf432088130d120cd2807c1d503a603327fcc07f00fa3fe437d864b1f4b3e940ca500d855209c2805cfef09ad402608b8196a00f19cc1394835912a17bc41a5005a00201fc0418ff1094e219421c88752007125c269500180fe020c25984bb10fa3fc44324fff8d5e1b3a3f5c8130fd63ff616083369ff7020c0408ff6912f17ac44b4ff5810602042c18ff49ff3020c04085730ad622144498ff789be15727fac55b11253fce21585909fe310dc2534fef810a03940664fed802608127f5c4b709613fa61b283aa9fcf012c0534fe587e20fd41b38f348d43016423583a70d4204da7f0c03700b2034c7f086f11fc718943054fe1831e02427efc5bf04113f7625f81b0823300f408c4d579fba32ac0688d569fbb03640698c6a9fb712cc25e817f0026029a7ecc03f014d3f5e22184aa9fab070c080817c9fa715f420b447388e612aa7e8c443096612aa127c56d049d3f3e0be8181021212aa7e6c5210b753f2e26185e89f930a2c2f44fc786e20dbc2dd4fc586d60e5a7e1c1a50bd13f0609384c3035904660fa81189f7f180421086149f7b008409e4fbb804e04827dcc56f0ad105ae0b5800a9f6f00440384fb589ce14327d9c34d0aee0a627d8c5750bd13ebe0b5806c9f5b04fc01483aa9f33073c049860d0c9d18861b5839a849f139c2b4411b8c42046a018c03101a2093a7c4c2c106613de617083569e8b03940eb472186ca0e5a38fc5bd0bd11c76216836507591c6e2de83268e2717dc33c470d85c20c8a308c31312190a5621680cc85230a542f28290800b024400286108bff17fc2d6470b86ca0e6a384c571052d) (ReplayFast.packedGroup 6 0x1c34378441d80ca0184712411b84f2056407a8123021a01840328e2101e6055406c8033017a007c00782b5203e3c341e790ef1dfa01b41cb8603089e046a13cc15901ea048c0aa872682b303d4091815501b2031c05e806500c6006c0078187031e06240ac8ebd1b0e3944052817d04c20cbc20e86b704f23a4c766800b03b60a84316441d8036031c0be832f00ca018c75e8edd083a06ac300866520a240b476641598246061c07a83cb07aa05640c780651b12053407a85f5017a003c05380a50afa031c00d817f096e01942048c4f0bd117d605e800f014e02942be80c7003605fc25b8f15081d1076032801b053e0a848288ec482b306240c3815501b2019405e806300c201540078c411a8e38f46f88e4b014e06d42058409081a393c7e48083083a39040d5829f1eed05362f384d681eb019402f812319da05640a68ca919fa017c0328061192206d40798147026a18a43288c35018e02f400780e1039e03d40c3818f031231a464f80a7014a3f6c79841a5831e069223ec08103ba17d20d2c0d301250536032805f029a33fc0308c911a0206f40d2414d80be01940308c91029a120423e874682b3017c0328cfd02b21b8c67f464f817a075a0acc05f00ca048c0308c9119da05640a3812f19520696196805f00ca33f4680842109a2018c6658c35018e02f402a801f001e007424e91211e120e5c2f483f703ae061c0d2834b069a31a412b807d006e035c0498cd9211e182a0acc05f00ca33f40318ccb00c2324406380bd00aa007c007801d0e46056468081bd08421cf424e8d0322421d04327839b07ee43840eb8753034a0d2c1a6853518d2095c06b8cd9054217ea39ec06500be0cb4676415980be019467e81231952038407a864f09761274091805f00ca32a467e80e101ea30d42f481590e7a10bc3ad910b220a33d41fc8cfa82b31d7c2ba81588c9f017c0328c350e8212f48908f090bd103d602f806500c232440da80c700aa445c0e786510c9e18a431c86f105c20d5c197833d01ea327a88bc06500be063c63480c7017a019402f801b001e061c0c4911701493e660c78f988e831d04032805f003e003c39e839706fe33d278cc5b508c9048e78c81232243019402f912119ea33f41e48d02a243017c8908cf719f144861dc83b52225447e1e48cfc99ef0efc67b511d829e3eba78cd11d079e0f2c78c80651e19447678c812300ca3c3e7878efca22315cc8544f19878e0f041dd81231e0537660a78e1c82b317ac3ad4123824605646ec8f1922220f1c6f6511180be31fa7e4c0bd1f920ad278ccdd900be0f041df8c848bf717ec2184dd980ca017c6ec8ddda222378a6ecc159024532061258f188c5f1b0c34182de899b18bc34a84cc879b1a4c2ea412389a6007c00d800f097a12fc25d8397079a048c64043cd8036003c091806500be377463d83cd1bb137761e283b718f13206032805f190237941dd8ddc9e2b44542f443c380ca017c78a83c2a23711ac43b854b10f1313e62a83cb189d44660ee820c9f0b41e42824f15878a0f1c1e08f149a230a847c243c387863444032805f07860ef46875117993e0d240be46f78aee17a204ac29f03b609a437b80950746183c32c8214a22b007c00785c10b7e0e6a889c05f1a1d3c3e1ea8efe9e13007c007839b0af20e5a0acc45f02b10f5e1eb83d307aa3c3a1ebcf0907ae3c32888cc7b07aa379a67bc3b919ed443e272850ea1f343e46694e338cf60b7a6a3cd471c6606346aa4d47831e06246a3510d88163f22885c01f001e15d42b98398a20b032400f9104993307e47c94c5f98e6316c0c58c7098bb317462f818d193131760c7818918b94426370910783f61412882c5750ad60fba881c06500be33b41df8cf2a2030194030805f192e0efc64850ff80ca017c65783bf195143f61ea8e669dc715cc2864df389ba13f26d7c3c107963b8a6c8c3c1077e344a108c00b0c02084430a4c8d8e260b5a315cd4d203905460a88c6e82b7051c64641598036003c093415382a6056c0a781551b25054e0ac8daf02a636420acc14902b237ca10cc2190c5604da87dcc95028e31fa87cc22519d5407e1a6901ea1ef19ec16c4d95829e05546ca50f5878e38a2879d0e1073543c628c8c74a1df019403183c7046a3af2876c22f196943ae25c85e8a1d304547cb86810d8241b2873d0631f2d43963a983a50e8d438e11682291cfd4386032806321bf13942944e8780ca017c67682291d0d3f7e2f08fdea1bb011403a4f439e860eb286dc42d075922be46288b3062622ba86cc40921af0d9c1f650d583d20872794c34b1e51434e251816e849b0a7412650d1837203dc09b50cf80b206f430e50cd86ea16ea865c31b0622282a864cbbd0b162f02863c42b0ac60dd41f750c5a01e42c2861c6ef0aad430637786ce907f1b6c33c46938b8617142e385a50b4217ac2f690c10df61a4c5d2883f175e2ca4259901706a2058c1998b58907f20fc5de88431652163c2c5835506a203345e08b5906620ccc125816302ce2a3c4dc834d013212fc80781aca1832e94860883f177a210c594858f0b160d541a880cd17822d642ab855907be0f741258b8b151e12f404e857d082943065de8baf0b163f445e090bf87ba155a27cc6790d0617dc38c84f90ba926364c690bf117a04544e350bf8222045c49f498d920e))) (q (ReplayFast.packedGroup 6 0x2047fe47078f4207ec3c546fb8df632f41168e808df708941148ce68dc701f4040866f04e607d43d5455b913a15dc3e344038b3609c4041807d0806156c2b685710d6619cc2f7807d01021ee430b88308ab7156c2f7883a8d6f067426b461783f609ca0a6c1750299156e04180810ab609c4041807d0df21ac4201c42f080509c613885730af221642f7881c84e3185c03e8081109e15f42ba856f0f82223444486b704e20a9c3d046b78106020433586db0ab5185e03e80810c2e1adc37185750ade22743e586f79ff607ec80386fa8dc71adc03e808110b21ef42b581fb10ae09cc44a8ffa8d6f15dc2be88588c2f185c35b85710afa215c7fd84df0dea1a6c31b879a8c2f020403e81fb04e619ac36d8ffb0bde185a35bc7bd0ade1f1c7fd84df0dea1a6c31b878a8d6b0454836463783f24182316c1f90f15185e41d856f1039166e31687f70c2e166c3ee857d0d69166e30b862d0fee166c3f2808300fa18dc20186ab0db63fec3f885710d6b1ed415487d88b3718b43fb8617010601f42b685790fe21f7441a86f90d62166c20146378c2e18b42cd87f68c5b15ac3f885730fca3fec37c86b1010601f42ba87dd080a15dc3da80810df619cc31684fb04e518b62bb87b50ae61f942b587f11ff61bd434d84df09fe07dc3c7461780fa020431687f70aee15ac2b987b50fe21f9430b8ffa8c5b1e3c31687f10ae215b42b786370f6a1f943ee866d03ee150c34d865387021412316c6530dea1a6c3c7862d0f6a15ec2be87e50fba137c2a18665870213f2329cffb0fca15ec31687b48c6f01f404085710ada1ed43f281f704dd18b603e8081106a185e37d867304e118562988d9a8c170fb412746078b6e14a22fac4e70ada143a2f8c44308f1131e026812888fb0e14821445d81da1362218c54107ad10761e082b884ef0d1c13b8f4a87af153c2a58a5487872fd41c28bd684f3038c7ec41598966053621e84ac826f13c40164123856a15dc15d411b81da075c15a82bb018f12fc1a686f6817b077c110409184a60a4a032c04b0149018603b80750182005c1d5400f831e0242001c06100be003c00191011929000e001800f00c20f0487a400f800601941dd83c1078e003c781409389821192032c00f224101560ce80a6807b10dc228400f807a05340018123021a024c02a81492226046c007806300be333c28c889710e611ac686400f8292046c24e9113021a017c007910b112e446c686400f803e003c03290e10731019603280630a5213b488a8149023611742f4845900be32b406480c7017a007c0eb8159033e3cec25683f48237007c007839b21c2018c02f911302361464667411b90c604543f44055829a015424e814d00aa000c00f800f0736438424d90e48127048c0a3814d0006007c00780930936127487990e48127048c0a380558ebe17b439b403d829a000c091801f001e01540a3803d0732408487090e4807b048c02a81470e4603840da8003077e0f04031805f07ee024c6368cd30812342409b8ceb023600f47c58cc2826f0a7c13c411b80060d8402f83c1077e018c6698123028e06d4070809318da1c8c20f80f319d63e2c39b8cc30be21ad42f78430812700dc7cc405580aa000c1df83c1222a053402f811b012631b420681588127053400183bf0782445402f801f001e0e6463680bd001e02a42bd815880ab000c09180f3021a00dc09b8093112e01541df83c100be34246c883fb08d6212a02ac0d7011a01f41df841f0782018c02f8055003a3cec2be856f04b2334c6848cdf1b220d84150847d037a185a08dc3c121fd024e09180030236053409b80d7006e01f41df841f0782445407980c900c6017c02a801f093a43fc6698d91037a11ac04983ed07de12842b384c919be1b5c150861a826f00dc1e1409387ee031c05e805f2096075c0c3819f01260c9c30782e10c52434409b81bd19450f0e88a83c1003e02341e1800f072e0fdc06b807d077e107c06380bd00c6017c02a801d21fe334c8258d91037a075c0c3834d0696024c12b860b211e337a1e1cf09003e003c79d839684f303840da841f00aa166c2fd41d1840a144a0d5c3bb1e0505b622685ba829b0f0c001411b80be046c8818cee8237000c1e383c11ded03d60de846b0269000e09180f50006046a048c269012104ce0de81328007053406380bd00ca018c02a81d1029203cc39181d7030e09e41ea90ef1d7a3b74785829f01b606ac0de86010006189431b861505c204d4263835702da1d2c0ba8e5084f30524032806300aa3afc7868edf1e220a7c06e81ab037a3efa0e8c06500c238841ea8e24829b09e40a681d084f3019413c82b99e1e0f2c1e78f0c84f302f400f800f22160ae42be857b0731074603283d709a2031c05e81d70bd20d347af4159818e02f40eb84d11f8505360329115189d046e07a811b00ca398c03290fc8237048c07a806500c6018406c815502b2046c0a681b51c0a38340d586070ca60d6c0e8414d81ea048c06c803300ca018c030814d1d7a388476e822d2239053607a812302aa0364032806307aa073c3288f91029a06ac75f414d80ca3b7a08dc159029a03d406c81230066019408680bd00c6018413c811b083a31247568e111b5e06d488e84bf1fba1c1c743441d823603d41ea81590246055406c8055083a06d40e786510c52) (q (ReplayFast.packedGroup 6 0x12cc1c2808f0d6520d62f68bb48be300fc356811706a236bc1ee883514d229c45818385170e19fc35f845708aa12042d584350be20b740fd8a849607137c58d8a81057e07ec5c282dc94e30d446d783dd16060e145c3867f0d7e115c22a84810b5610d42f882d905ba0bf40fd8a70970f137c8614b0389be0d441ee8b0303f62e1c2de842b07de0dcc1ba85bb0aae0af437a867d05b92e1e5988b2d857e0bf45c282d696070ce45494ab3867a12b2534c3dd0b0e0d4401f86ad022e20d45818ab3011e0ce408b8e4b18462d0c27185cb057e41d42598a6895672acc59684e317092c0e5e88b03170b430c33f4b2d94e6212c5444b03965a212c5c24835822e161c2f684b31606137c5c383850d66023c5458a6f0a5a20d483c90b4970f2e1c58d8a810a5a20d40fd907a9607045c5918a89170a2ecc15f85c7106a023c2718a698cf21a042fb86491c9d1ab62c383dd1e062b8c5348b03160e0e1404784dd080a1ab434d852f09f93c0e2c383dd1e063c2426f8f0b070a3c3c047840521421aaa787c33914d93c2e19c8ae49e132c1419cc5bd08560fbc259837306ea1c7c19c85ba9e0717b45668ad514be2b5c04783850a5a101485390b49dfb0bec2ec4ecf83f60afc766c3031a9a11f23a3c4b906961d1a762c4b30d653af621a84529d0f0dcc8664e5183e6443a359c117080a1ab435986bd0c961154727d0090866058c2564e4b96860bf45dc41d18056005c0e84e41895a16c42f44e3d8546167a0e8c37506ce07426b9c049014d00fe1a48d73007e0d4c71e4e398dce1ba434186c11c720b723e3c3130f8d38f604584b30b120fbc00f870320160a5a44ec89d136938e62d584549c230bfc516403f896638442d8803e9c2312cc3924e0d889605ec2564e0583f240726f8c3851e9d36be1b6842907dd35ce1a484b704f61d1c327c27b0c9e03241a483531ae5193e1a4827b01160f9425b874102f2193a6cdc1d709ad36462f687f89ae7022c2158d729b0f3d1c6bac1c502fd193e1a484d70c9e35ce3819027019907be0f7825e8f8b154429c8a50866f022c0168121066d0e3e260838f0f89025606a80949ae3201417e800284f709ec651834106a60d2406484bd08560fd481f8367013a10626b7cb0f1a1b17b456c4d098052005c0934d01802e082267fd06308a133f608682d899ef17b45e040c9803e03241fa4cdf8d821b9a651c42b1945333e1ba8cbd86ce14320f7c1ef03c2143a651c25f00560fd264ac1c3020205fa627c7110cf61aec16c85ab08a51fa62e587e89883310418782fd1421310651582ff1651227610782e6911300b4168887f888e16ea439c4371fe23d842284869888e04ec23f4865822e04544594859861e0c4c52d46cd8cfa1b3213dc08b07ca09ec42c90c5003a097a0f5cffd03d63e4a42cc4b702ea3cb4256484f959e17bc5774783874a146a13dc78304f50a0627185c90bed09ee1f384b7095a16c442785e904f62164140486387063d4242cc4b7210e12b2140c5e9050210641cd801504bd215e24f84d2909f12dc25685b10e49212e17e9074906b0c0c83a481d8722205610185128fe327a408b8bf88fd31b7437a478387ca022c1a2878b0f051f7656c85ef16191f1e1818b268f7b3d7416f47ab86060c6418b88ca8f3718bc22b478b817e097c013817c8f0741440e2801b01991d7e295862a81a7036488e400581a60012007c0df001d1d6e2ee8fde8ea703a403b424d81aa093239ec53b212d1a860de86a0812315c404847378462438a393c3c719ed1c1e0dd90d28de30c7c86546e3896e42aa35bc5c1217919762ba859e874f01741d3459b89721d6a0a6c4b50299069601b81a48ab714ac80e44038972411213fc0590de109c6068865c815715947ab4001800215ac201856d111a166c138807d010602042b887370f950006201859b00fe020c03e80810ab600040558d731a921adc13f87cb0dc61a3c3868345102909fe03e8081010635cc138857b04fe22346b28ffb0df21ac420284fb1b151ade00080ab00fa020c2bb85730b361adc1038d648d6f15cc2bb8706815700042cd840304e20fdc2f1807d01021c9c05587cb0dc6191c347870d102a1adc3c180b30e96342c1f98d7106ce35d41da8d6e8d6f01fc03e8fa4866f0d9c23240b3885602be1f883ef00560dcc432825c815702ac000807d0102166c20187270ae6081c3838d5e8157166c201872704e20fdc12c802b015310ac1f7403f868a12b2000c59b0806178c19b86b70ab61d4c13883f70bc601fc0419055015602a402380010f961b8c34786cf0e1a20543ad887f094e3fc4219846510d10006138857307ee02a40238049007e02ac0c380af000202cc03f808301021d7c71f8e7b19b637240ce873d1cb605547d7475f87ee02a400a82588eb705d4257475384e2178c2ee808300fa02042bd85770c0a0a0c4468e7b1ff61be4358840509f63b3a19bc59b0806178c19b86b781ca135a19bc27107ee01fc0408727015602a400a801700920fcc12c874b0d6e1f2c40a86e305821a3c19b474b8bca178c3a3c1750e8312b42dc83468d6f178c03f80810ae61c1c35b8e388e0f1c1c39ec1f903ea1f02393c55b04e2020c03e857b0aee22347fd87270df1156e138808300fa020444e855b0ae6222439bc1fb04e619c4393c6b10e470e04202470d80fe) (ReplayFast.packedGroup 6 0x7ec54385ef155d306e5d685ef183516b68a085ef17fe16b459f5141964216b45ce513d869612fc87f801d227a44fe2f78afea27b0074569513b972217bc5f44813897e204a6b8cd71108944e62958bd5219a0de41ee80b2a26f42c42c7900ea26b10dc21c8be2a1c30dac1ba80b2965f2cbc0594e0d833642c22f8c44d06d60dcc059c4bf08220674858401d86963ebc25f81751c1a0d4c2cd85f1003a02cc7ac90e1019943068608f1e871f0e3c232511da23a0b5a277c5bb026f13bc09b44fb8b8e13ea1c3c38708c944ce1a8832a85fb2ec417e8b40a2632ec41878a4e9fbf38447ef86f115b900fe2ba803ea25f2c443598b48a25b0e1423e8cdf007916862d084fe89f70afc18185f70e0213e438782d709f61752646c2bf06063232895c5cd0e0144a62ba8f28a24f10dc8335125a0c61152891c2bf06020ce2833c1150922419a890c6c10079447683c904293db07ec2d6c2bf09be10d42e685ad0d0627b288dccdf20853ffe7ff84008e272c6c5c08acd0b9a10e415f87132145445e30d86d70991278608a89e0a22b15041c1849117a905c61a5802702e1444e0fd82bf08721734389897aa21717dc36f8d4ea2131734882c2bf0e25187e045861ea207045416c474783f21d1a36ec2bf0b9a1b72812d0250282009c1688e0ca203131487f421389ba084a87fc5750e3d43f626f855884e707ec1398f8d05bd414e8298e0c8ce719cc37450f583ee23221c7c38f070e3f22879c383007933f667e8212a1df07ec84a50e581d206c2871c67b0c61147627185cb041e1472870c3e5095d434e2158e8707e943367f890c10aad432e015844ca187115466f90b4a17b14bc80e50ab87be1002851c92115022c6c18090a183f6260a538c3df070a00f443986bf02c61bbc5388346a12f38341a38027005611340f6508f99be1412843c2bf086e419a841c3230bb1420608a80a8a0db14340288204a0cb172421a8700a0c311142dd4b35857e07d459a4339822a0ce27a8c37f1ea141462218f30a08b1394288503f8ae6443a816c5730a2939462b98e50a04f10dc78f501f802a00ac1cb500b8b7e13942dd49f98a72402a4c4c9f9061226224fcc9f9063a2af2805c5511471401e1898317119d3fde18788e09fbf384447c88fd0612243a7eec313062e287a7d7c08700463832708c7ab1f5e384201fc03f081d3f6e2e385c5157d3f662a58551141105c60b88e0c9f930b3c168802c9f87021c04281ae9f7f171c2e28b1e9f5f0c4c17e8311122538467088b2a929b25341ef89348bb70c8c2ed4fa58b7e42027ccc38d06ce0fba7bbc2bd05ad33f621985ab19fa11927b0c5730e3d3d5e0fa82d69e97086c798c5291e5b10b41d54f258b7e15e47944f159e820812788c36707e530962a5854518493c3e8848710999f15dc392464f999e0fba00fc03f003e193c0644f0b95622ec43598b409e13138c6114f038052005c0904ecf89e216ea706c259068d1d1e0fd89f28c9f13042ba85c11e521c94260857509ae193c19bc0cb1d9d05e679285d4803f00fc0a6843d096a38342568179003e15d43a3401f9d9e0fbc015801f002e0cda767c0c11b353b1683d82de9c9f12042314e4b896a10f4720c051009a119271ec1f5146d2f462f68af0819316241f8403f807e2f442ba84bd0192135c215864e9a9b0e0c5ead0b721061b9a5e8c03f178f10ac1f849ed9dfa0b5a13dc1fb03f227b2064c575007e0324045827b06a616243814b85822a114a59ac2ff05ad193e064808b07ea3f9400b80e5218a029213dc64f04f64272597c42b07e92cb606082b49607023c0cc4ab38626289254cc4bd09a51d2e2f68a8317262e5458e81fb0a5a0afc181862a8167178c059874a807f00fc2f185dd0aea16241f790c706e612b41a185ba94e309247fb49e1892242e2054d06508ad00fe054803f13c129a60f983790f35278625b859f13bb3d7c26b49cb867a405a4dfc4810bad267615f87131095266e24084d29333138c15f85cb0bed1d1e26b874703ad262618688fc90ab1454287839110a9260e15f82d68e8f03b42cf46ad895216ea2f8c34b02ea390219cd0650d690746361863502c102be09886c30c6a0572054c03f07ba161c1a880af015217c40e8897d139627244cd89ad138e26240fd84e31659074601f80a90be20d440e8833915322f1c59a8bed172e07ec047897b0cfe19bc71e827486730d441ee833917262a0c58e81fb057e2e1c33f82d705fe287a19cc35107ba17b4356874703f62e1c33f897b06722ce24bdc2bf05fa0b5a3a3c33915391ace15f82fd03f60b5a356c33917e1074601f80a90be22b3c2f6833915e102a60e880a88be300fc05783510b0e17c435686b3137e260c4f0899d13ba26dc1c281fb09ba0afc17e8d4d0a051ace05783dd0d6626cc4bc89ab09be2662359c3dd06a202bc359897b09be1d1c5388115115a26660fd90a308f925ee057833913bd1d1e26f897b133207ec59646b38bda26cc4bc89ab1d9e265a356c0af130e17b419c8994815f12e43a38589015d17c62c3803f07ba1ab42f886b317122a345da8bbb070a07ec04784dd106b101485385028d670f743598117106a29a41c28ab3011e3b12559c339157129a61a88587165e2f545ec82bf1096172c26e84b30d0616b438f8433156520d619c8c268d6720d42f68b89151a)))) (q (q (ReplayFast.packedGroup 6 0x1acc34e801d0b8202cc894814d02e200ec2e784bf20060d4c1a881450f560c9c70a85ed0f8e007c18187011de51f1e593892d02622e8a380c4df07be1c4a0bcc54502f242ba359c01d092e1a742e080b3225200ec1a887ab0d6617b47df85d50e221b8433d90a30c3e2a341c0910686070c0c54346b38a8a00ea34ec0b300760d2c7d785ed0d39187e26f90ae81670b3c1a8803b0be200ec00e8497029a02cc2a285eb0bda1a4c5d28baf16522a3c21c880281670d4401d85cf1ade007405984bf0076151424b8fdb1312175438886e1216a0de4232843f0aba173c193834b1f5e42c489b81d5075e01dc77b841d19e517c62f58cf689f3092427c455d8faa000c18487d689f72b74378890e89f30f742ae437783f607e44fb403b80760b3e25f84d2807f0ddc7e4403b807e007424e84bf06a21fe41a5803b1f86204a01dc4f9059e00fc12c801d0b82127425f83511fbe0c9c3fc834b0bd20cbc08f845f0416061c2c38813044202143e987fd0b3a07ec01d44f986963ebc00e803f093a0d443fc8812849b0d941d7403b9ce239fc6b08e791d0a077401d824c88b7137c2ab41a3897e0e3c2dc887506960d4c1a18f59216212fc22d81a2871f16e41a58fc3071d068e22f81a30821116e215861e807f42c400e849d06a23f7c103832703aa01dc01f84f90bde20e2059c01d08b6170405944f984f62b72059c34b1c1a414a01fccb71d160f54744401d807e00742dc82c9016617b45cb887509f102ce00e82c90b660af42dc803f09be17c42f68701225202cc35987c7086e13ec5378b1b03f644b23e3ca8716422e0c0fd8ecc8e0317b42f58b2915b621d427d8437175d1ace5698abd159a10dc2e390848be300fc2f585ed104a1acc5cc401d8be200fc00e83510e021f3c2f684f995b22eb45468b2703f61f1c15f84370b8e0b5c34084f922411f3e2f68351003a1f3c52f8a8714de10dc27d47cf86a200741a58faf060610dc34e84fb0ffe204a27dc4df09f51a763eb881286072b4c590869d06060afc8774701807e0d2c7d785f10bda1ace41088128d3b151c51145f1803a00fc2f885ed0d262b6c5cc8baf17822a3c0fd843709be32341a88b288be317ac01f45ad8bda17ac54742fd8a8e28aa14ac437086a2e7209ec5eb0bda2e6201fc03f0d660a542d9912905920b4415e85b9069621d42f8870105fa16b41a990b103aa04f217ecab917b230745a38bc3070a0bf22d6c4df0b5a10dc3e78aa715261a7453a47cf886e137c0fd8805070a2cc45c6855b17991c065728b0f15822c041c284df086e1c042e58587161517c6436887110250a5601f86b30b6612fc1a5884d0be20b2416885b906960d4c1a18f59027b12fc27a813d08fe1fe414a45f185920af42dc88750be21f2661785ef178517c63fa87c909be16b489a8e110be20b5c16c81fb022a23da2f8ce110cf217dc85985f1022a24c22d6cc01086a16b23e4cbe3153a2fdc59c8b9b17d610e441346b38592420a34ec385225513d600881271f85100e08a90b885fb1acc831803c816716e443a403f86963ebc01f90310f921f3c059803f2062100c1a58faf06a20bf421b8a7109ea1a745ed484d8afe17a23e7c03f20621f3a059c0b3007d20e655d81fb1621201688d803c81670d2c7d78351107202cc3e4c8a11786204c81c40b386963ebc1a888390f92100c17e87f9102642c421b80b30d3a2aea3fccd710ff102ce26f884d02c60674866880507ba02cc01e86bf0dca410c0fd87f481670de4059484d86960d1c12490fd0dea1af487942fd95622c045a081fb05fa0afc1c1911c907340ec84448058aea007c79d480389be07ec15f910a8d3b0e0c2a08bd48ce71854339909a8be317bc401403f869600fc2f8869d226a201441c8351109a2ae45e18bd9168e0e1467f86b2909b137c5388b8d15262f342ad8b3090732f8c54e8bf71736137c2ad83511671201601f85f10d3a0d2c3e78ae514e235ba3e7c34b1f5e1f2643688130f911a7600e8c1d17d62ac46008bcf09be10d41c284510d7e1b9428181f7149d17c61a584bf0e3e15fc7d788131dfa000a27ac5871026214c4268be0807f0d2c7d784f50be244d434e803f0bde0d44401881311421f3c4028879104f137c2ad4803985e2aec607912f1692137c884455b8b9a4414359403f86963ebc2f891350d3a12fc5488b9b17862e9c0fd84df06a22cac2e682bf0ab61c045e28379007d156e422855a8d3b1fe456e85ef10262c422adc5cd057e1a7489b86e50ab62efa3facadd0bde2c423e4cb9b0f6f17bc5fc45f1803a30745f58c0109be10d458083510b5b2d048848f0a89eb00740b8834b097e16f487f8351212e17c42dd85ad109e1fd427a87b70bde1f2443b889b13da200a3dbc7b710721ffc4f6882689eb16f400e834b1f5e438489b84f5002a0e6c59747f5886e0d2c25f90ff166e17bc3fa8b0d069612fc87f8faf226e2c241c18be18a5e2f5259bc34b097e43fc3eb8adb15b210dc2de85bb09b60d2c0b18faf226e44e456b484f8b5a0d2c2de8351097e43fc4278b37153617bc5414b37869605c400e90970be216ec26d81fb183617bc59b911317c1306e1a58faf02e2007484b85f10b76136c5cc8821163a2e3c2e682bf087244dc34e8b950dca156a427c34b097e43fc42745ad869600741a884bf21fe44ec89e8c1b0b5a) (q (ReplayFast.packedGroup 6 0x43c16c5147870a42d262bcc3918ae3162898c3cf07aa0f1c628913118a945162f58adaa28717ac49751418bda23f262bc3c118ad44f62d482d6a2770cb46265139890244de2ef84d2a26b3df427e513180a244b2897c29f04291c2e022870aa25b16fc2e0870aa257243c0fd895aa253273c08a8994a24f17bc5dc493b8b7a258408a8b0a9173240c45c8117127509167cd8244a243026414d50f98b820d347e543c5997e0f1474950558af6143a766c4c1071a1182754cecd00590dce22183728f0714d43c1440d8b7e069c206857b20a908de11b90f9198508de11b822d04523a0a11bce77046e3aa288dc2c305b138be25984bf02fd36862f185e7052d21de26188769a87225c25d8497009e1182252c43909491ab63568346855b36846a1818d1c5d035613480d50cb219dc15650078af21452718c0fb01fe12b26d3c4c308c936860c78d429aa7172c107900688df16ac2374d459a8a06340c48d529a8b35140c78e309aa335446934d2d9a5a369c0c58db89b3f367c0c58db09aa336cc0c58da09a8735440c48d42a22714cc8898a5514ba14ac52c4a0b94aa282c0fd89f68a9b07d40fb8b048a67153488d8a530a66294288dc52d0a7e295a2a6c53b0a8e15346105113a22630a429b8c22a22714c42a18c2ca2171524614508da11a03326b6c22d1ad933a61ef8ce883d307a410f5109804a0e62882c0fd024143fe0e283451f9d43ce25d90f29edf12242e28551062e17547b78f56a1ef37b41e08de69b2f053c6cb4def9b2e37bc2358de6a1e7127426a4157811e23da0a8c1570392054c0a8815aa12f142484b50ef805600a4169836a88530d342b8882083cf079c10e41c38202070a1b6c42906da0eca870c5e50b3d3fae1f48feaa19b12cc25650af838e050a851c11720e9425e028820a8e0b1c144bd5089893a175a801c21b04092a4e54985ed150107460e8845690ef3c6c23047cf89be1b94377900309fd019e03387cf10ed42160df817c9fc707a4110427f81120214148878c834b06947f1827ea0db1aec351505383f21d7a821c57b215111b621a846ca07714b480e50258292051c65745f7858217da803c2c705c5400e87e81f304920a4a7fbc57b1fdb3c642894fdd87e215d47f240378a4e087a007c037001d04d60a381348fff028c3ff481d8afa2072651c5671945224e2bc889281230d2404846e38ade1b8a7edc4b3202d05ce25c8172873b15ec1ce44138976400a108c05b0421025602e809482d703640b544118826178c2084135836a04d27e9c4bb09ad3f0e25984d69f5f072c7854f858dc214127b9c1171f2d3d9e02783969e2f3dcc7ae8f969e1f16240664f0b886e044c2298f671ee52c9e2f68b269de7012c02781a8882f021404584168963021c04584b09daf40442074ecd8de221fa744c4e907161432597c24b1f1118e659785148c0718e43014e85886e1152740c58104bd06160df81849cf306c40d680fb0c2538560278126954f13ac646485384be0a6227dc4fb154e1fe44294e13861a233a708d1311601329e5698317144509b6125826c82b7054c653815b18ed20fe41f85589c1b0cb473f4d718d06358638c85d499ff0e3420c4cf7871610fc2324ced810e02241a34ce99aca3a041328e7a97c3022c5f04ce181760ad23fac3ef09d23fd20b9c1730fe932f622185ba8387070c09f489b89ce143c5f1889a991b15cc287425d83c209720f1c5b703c641b260ec1c50309306e0138fec97c701442864be186ce00b25eac3f309d20d9c2894b378582449a09ac0f302692cbe1cb84e90a1d0dce1b983ec961b0be4560c1c7027d00fe2dc85b7007d2a9e3fc88fd064227f253ac2a51e2d29c66748ed707763b7251ec34b0e251cde37885ba8abb157465b87371ce127b67ee8acf063a27fa122c1f5048926260fa8f92929f04142dd48a1877e0f54676489b89ce15a47cf850e8de30b2c44d455d8aba1bc244dc2cd005921e664b846b1a05157611b8225198d05360a6855c90ef3b4c1168eb690eb111c16685ba90e314e4513486d8a722812413c82717351bc6752873719c113ee27d886d0de23fda436ca2d062a24c2429c6f1063a2322427c84f060a0c1c470484f92260c6c509484d863e0c2418e88ca904f28f41878af0904312fc38f40fd81fa03fc2dd48038ae217a23e7c7cf1d4a08d467047ff898a3f4a3fcc319200d1fd622584ac8fab29741878bc48f9f08bc1208cc68f8f1acc7ef4741869a094c3e3817509721d023e3cf2509ce15c41298569085632f41f647ab8ae20d34389c4bf0bd11c0621c84a68d671eac4c4469d8d3a124424189248d3b2e3c24589228abb15745cd414d829a12140a68493124915fe22483ee829b2e3c2468922828b053424881448abb2e9c2438930871f123c24a893a8607008427a41a38bd617b45d28483173105e62418491120505c624082ce829b2f8c2458946828b120c4a740b3897e266c00e403b9f0a0b5a00ec4bf09a602cc16485b9007600742e0834b092e40940a2912910ea05343d585ed1f7e05c45468b890a8a0e0478785d482e317b47df84df060605e4389414d9312173c19385ed1ade2b4c55e88fd15a21c0400f81311c25051600e80b305920af401d85c1097e0d2c2f4857f028a1eac001838f029a1c4434985450ba9053608690f6828b0b242ae81a28167) (ReplayFast.packedGroup 6 0x1c409f882b02d2336c70581310399167600c85450d4113d60918019010a00840088087024e06a427a859d0efa151c3b345d18ea2160429687548b3b13d434b8123002200840938085010e06a43a28781004a41f41cc85d1207a16722e8c085010e36dc6d2818b1a5513d60918085010e0044010812703521d1434b80190b9e009427a85d10aa214e43bb8d2d093e41f481091110f4d17462e880188f03022c04280871f52368a3bbc7810eee4444534903e8d3f13041c684168247006409184228b3b006442885470f39048e8378019018602ec83e869f03ae1cbc3c6812306961e442f68833103e14b441b8581011602242f6882f10661eec405883d03f641aa27ac31306321cea091c0c30176075c25f802109ea048c2e0859d0e251e462f687da8f1b02140448fb28e5f004401182088247030c05d81d70d3e0044011872f04160d34091472f8d3e41f483780190bda160c397475b8bda207a397c089010a0a44045882f1066207c41e87bb0fb607ec67446a18bda20ca34fc573229a16fc83e906f0032173c06180bb011602240eb84bf147a17a41a685ed0ba620bc405881f107a1eec1ef824b065a3b2234bc019084717b42f5884285c70f541e78dda842f099c1328dbe803300640628025042e40c41d54217842e161c10642b98afa3caa10bc019004a004401180211e8505962cf85e309a5048e042808920b9035e1e382b88033035c00c90830176085c0b282b50bb2030c2de811b1f82004401081210246008c04480850532082417790df010e108c35042b5810a022434b829682cb059484180bb056a090c11f82410022008c10287fd05c5085e0b290830bb2085c1a680c30176075c34f806b0e551a7e0088021024202140438423878e1db21d3c1cb022236a210bc2ef05c50596841816506a21e4a0b2c5bd2106176417d82ef05d20e9c39787910f320b8406180bb0116021403d80210022021c197869f069a1d9c09081d7039604443b68d411b3234646da8dab0846059406885190542085a34fc5e70bca0bec05d808b010a004401182b50f1a081434f9089082a18e21d3c0c5017600440118ced0f260e9c2f181230d2e1e34102869f229a437c7d285908d3f1e443c982c10f461f9c16b86790d123e24213858b0b06455c3d34697810a004404480230af6082414843a78f220b043cc872f0186021404485e9074e0a646d081f30546046c16b8fc10cf61d9c34b81cb06b90e9e3cc80bb056a17bc2cf87ac85c702ec0088023056a0814033c235048208fc737401981860e9c1ab80d70f66090c1d3869f0032030c06280bb211a02240438f47064a181c033812305c51a7e00c80c3018a02ec84687b3056a0c9403343a78f52035c3d982350482090c34f88a501120d4440d87c3069a021400880230eb602ec1d381230e250e9e0428089052e15ec2bb83a68f8702ec04482b50fa6092c75082ef1d851ea606b87b3048608fc12082350176004401187c310361fb43d482b5040a39bc3fec2ef1cfd1fb606b87b3046a08fc12180c50186006405d80110046423419280671ce2048c15a820921be0b8a3e1c7890f66035c121823f0ffa3e4c33c868911063e52382c9891f1a09b234fd14d112214c42a188990b0222a206bc0d70e0a3fe434f80d7229a03142c847058d3e035c2df80c3017600840088fb7056a046c3e681210e0a1e043f688370eaa04443e14705802200840908023043e1c1435047cd869a3f023d4c089010e0b247a34705810a021c62e90f10ed91a7e34f80d709ca14a42c3820d05de176234fc0d70f521a7c3828ce08f87072c639470581ae15ec84182e3810a022440388990f661ff47ef88490b96083c1f082bf06920a6417181f30e091a7e7db869e8edb351c6a8469f81ae0f843b68085011215ec34f476d8022008c102876d21061f4a3d4c023043a437a3b6c08501121b5663286d518c2098c63346d584ca099c65a46a18ece14f43c0469f86920a5a1f0c0c306ad035e7db869f01ae1db435091550a32008c2ec821f05e20f8464446a7a1da32c234fc0d70eda1a7c28c86a1910e15243d3469f8046088434f8fbd19111a7e011822107c333440438c9b0372022c666836108460094008846b0946133c36a86a707c20ee41fb839919910e9e64f889081af035c2ec88910a921eca106c8490bde22a206bc0d70ed903de1d3869f0e0d035e04480d7041a021c64e83230a2e0b841788c8b01ee1a8466e420d8b1602ec00880230b0e0aec1918351041202140448291041a109c2a1888b0f86092c40844278f5209fc1258792841b1f3444f824b102d035e01180d71f0202240458cdb010e328428b80bb00f6333415081dd0b0e341c0dd8427041a08bc15d8ce681af022c0428c6b01ae341264fd05f115131966328cb304d233523b6c087193e02146348c35018602ec00880890046082465d91590522048c08d829919520d340c5876d0efa07e43b35159810a31a40448cd904ce33843c6823919c9455e29587aca2ab224429887b290ab15e442a42d3805600a416951538af214328a8c5770e3d1b7621c83df0dba1bd42ab4f1989820e3478c8892a29f112425542d187ca12aa0bdc02904a60b441278f47085605ec1f6514d8112022c12748158af60e4c40a409184a60d24048914b8532039c053514989d60804449410f858a))) (q (q (ReplayFast.packedGroup 6 0xabe2be82910536179c1a48ca30829099620c841506ce0fd2131c5c3042b17b45d541d98aee167a0ddc1bb022604544c941bb939a0444577414f820e27140888ae6820f044c08a898a816f02dc6bc8d6704c635da082c9e902222c42081c5bf2009018e1ef8fff0949006e031801a8203045c873845681ef15ec28940f182c63ff2070c57104a615a206fc3e91f71036e1a585c11f9502de05b8ec704ce3a0a05bc26904ca39f202fc5b30bd1006e0ef8780800f34c40038c5b07aa34aa003c0b7000e34c4695842d01b60eb2003cd310cb63484695801900be001c28b85271a3a0a7c117801b0cee196410a81d903b6346c021802d01b70d941e48d248037038468f865b1a4234c42938d1d045e0a7c28b8d2b0b32036c3a98d1900360abc68a826101e2037c68d40f180863e7a070c65b1a4234c42938d1d045e0a7c28b8d2b0b32036c68886590cee1d9c02d8d1a8037036c3a98d19000e0ac41ac801a81bb005c03a405b808601d200dcf7b1a45002e2738512800f02dc0058521085a001c17080290026006c010802701c230ec1ab88890755002e01490da800f10b46958d2f01ba00a41d685170756111c234805b1a2a002c0788c3b037a10847c1807f000e345c68e81070161016e1668021003603840a780cd019e03dc68e805b0202345c03f81050206002c0788029004e30ec2dd8d2f037609dc69484250946186c30e86190c7a1b5c2fc86a90e0e133c197846905ee097c68f8f7903650bde2aa84ed07c60ebc1b08d26859b00840a780f71a3a0b3469842778ac609da0a7c0f71a3a053c20d805b0202345c03f800b085634bc69481bb094602e2166c0e1045e08d4690879118b509de1fa83ef096e12b207bc2f701ed053e06e8d2a816314942dd400b8162162c0058027043d03de013821c816302c421680b79a56349c1e0877d18b502c60058021004e0384058825f1a3e0a74690879118b61e8c10f40b18042006c00580290026009c61d8fc90162087c05ac5230b7502c6014832f001603c401381050896042468a83f51a2e34a405885170a4e349c07b8d2e81630d44110400b816203c401480130036008401380e11a3a0a7c1508d211a3e34ac3ac904f0f22346462d82cd065e3f241a2833b1a2e02d412c82770e06346c2c88d2f016e04142258d1507ea053c694800b0c061c1a05bcc3b1f9a1e7205acd2f1a3a0a8468f85671a52155416683451a2e0cbc05b80b501e200a425187070c7e1aa434a83e309920d842348f2d1a4d0b3668e829f1a42038401087590f22316c69582a11a3e00a40138c3b04be15941ab82cd10fe162c1d7879c8eb334742158d291a5e0a8468f80b7016a03c4013858d04be0cbc1a28d1709461c1c31f86950995196e21680e10eb21e4206fc29f01be06d40ed82150cb617e436b8d2f0842433c3ad80831a3e34a42b38f3f1a1611a425084c88f4f3c3c15d40e181c21ea462d40e19a560f5469840dd81ba03843d347a9817e01da0f6c1ed04bd036e06f80db0f4f34643a98c5a843312ec23240099f8e0eb2003c007001208623d1cd2b0a4e1e761e08d268f33040c4a7479180be03ac066478186d640aa3bec3b521ba34923bbc1c102351d9e1318225055d1d6e04091188eb300646984755910a3e523a8c34d013206c234fc69f0ea20c641888b8c8ea32b3418f8ae4855b0ab46ce474d88e216ea3a2c74504ce098c69d47459a6e09946fe473f973626ec08b8adc8d4f0d3c2f446a18d421a9c4be811512ed1a9e088811314c11a8647588ad022e238a34fc93911fe0c4c4904037885a00dc293802b076504a6027812889eb17b45134243810a1cbc14c423d9192234c08b88aa84770acc11d869f047a31646288c55078e01e461b423d8d4208f434f823b0bbe16fc2f085c10aee30dc6289131072a13d414c824308291a8611d8c588d3f16f4196869f079e16f427d8c4c8d3f08f42de832d09f630c234bc5bd0ba30c943e38c4c847b0acc03b423b84760f241e58123187108ee11d806f047a13d462983d5186513d6025912c847b315c1df83d5186908ee2bb85df0b7e17842e082b3047a0e5411d84150532159c1b3839b002a007c12f42438ace0d9489690db002a007c740423d98a60f5403b8c328477177c2df85c1072a014420a8367073508ae1158e8b1d6e08a4679422b847608d41158cb6847739c411f8cc6847308e473b8243196108e611d823d19a508de45f89c9022a263a0e6c1cd046e319c1178c62846f08d41208d68839b35e46b68c6c82b706a41a74151820e05f2033c23702a2019c353415393fa09ec5124151846e08e411f822b1989052e0a9815b02a231cc0a58c8682d30f041da8cf8824703ac03b40c59fea0e52061c4e320e1021e21a848508a501c62bc869e804b10dc0898452803300943c88018804b1a5c09180190042004427a87e10186061c0908169004a07342ba869f0a8a1d42012c4f50022008406181870242048c06280bb010a00940438111112e0eac038876d078e317a2cec5ed0b0620f20e6c0190e9a1cfc1ef8759229a17420b4c08b010a021c7d487811c6a063c6a440c3824600640428087018606a42a88766818713d42ce86970ae61a7c8a687e10b82048c00c80c30176022c01080110112021c09087cd147a1d6c2f687bb0e7620bc405883d07be092c2098e5b1c7e) (ReplayFast.packedGroup 6 0x26ea19bc34d13760cdc3af47fd83f2150c01d4337869a26544dd8975061e18dc4e0834913520b041ae89d30bce214c4ed83370ffa0a142c189e707be0a0433c885113be0e2c81f83af13ca0e941968eea8ffb0d343fe834d0c6e27041ae83491352214c4ed85e7066e26544dd8975061e0de416089d307be0a0433c86ab10a20b5c20289df03e602341c5903f05220ebc4f29057074a3aec1128eda850310e42c3828113c9214e4ca88530d5219e2429c995137625d418782c113a6214416b89df03e60e2c81f83af13ca0e94462832d21ba3d8a19bc33721ad1fbe06080cb03ad199629784dd0cc91aa6344843d1f2a058c8664637869a26ec441834d0d5218dc4ef475f8bde27a231bc34d132a0d244d482c1137625d40fc88510cfe1b943f789e90ebe18dc42989e48fdf0d344ca897503f20d244d482c10fde1ff62c189e68fdf179c2f2911d06f21fbc2cf46a98bce17842f2838d0d52181420c46a9869a25d4443838d06ba274c2f385e50d52279476b88c5065a1ff47b24887869a26ec441c995061e25d243bcecd0b6a224a429c34d09be162c4f34851861e32620c1cad3130e059c56141098306060464a81090052032c427c3ad08fd09962f385e504c9210e2408115108521266b88f96902f0044884469993722b6c088892e8c4f40bc26a460d810a0a421b8c49512450d761ae848106e115667b98f5d0c55053e0a7893d022e241221dc43b20310dc62f384d286bb179c2698817092e126c1b883491092213c42881170bda0d744ab8559123d0d7608b85ed06e211a41a4831103960d74292cb731f2e1a042fe816100d6293a1aec1cb0622045c2f6834d069209844218f690d7e1b0c37786990c6a192c341835d02c2057431581990a4a212c2f782a321a202340f98b7d0c4e0a442c1860d04922dec793827090a321442f6894690a30c440e581110bda2dac78b8bea909f2f4442785ed1595213e2f68b011f5e243a424c81709360d3442485ed1329212624d834d1022205c24b8371069221242f689ce90932124426c5ed13b5212642485ed1351212642185ed1079210e8738f68902f125c24d8371069a0d241308817136220444d689a1130e2cdc4594817892e126c40b8ad3159e2b7456188fd086e17ac0b380251e162b6c35c81c90b061b2432d8d0d094e0f7c5664817892e210c40b8b9112462d3418c81110eab059c3aa48178bd6045c40b8b51124e098c5d783190b0e3e5c5d586830a72358240bc117092e3da435c86c30d821a243418717066624545ac83190b0e42cc2ea8539102d0cce16081670665210e24b849b17622e6c41e8f330ab33da40b3855886e30d341a48370907b20f4894811302222bc241ec947118a045c4874105820a259241bcdbb204a37e2158c2c10561205e5aa8b951ee626d2408c8af1022265418f8986902322bc18c83111375201e1c181008ffb179c2f287e780de437420c43718886179c2f090170fce12ac2158fd506e211fa3f9cb69134e045c56447ef851610623f6d0c709550b7683182dc8fcf110c80b85bb038a05423f0c4e70bca143c7fa8f488fbb16cc2dc81ec846314d41184169877e05a23edc3e7229d0c161828d528f6712cc26945af8b6a1eca059c4f70165007627b801c88c712ec23143598b5e0d621c3c4c1070d0b4625982d08b3b167421147d383ca425a3bfc4b50efd1f362b68fb48f8b10ec6a14095844a02523e1c57710a51ece2249050828b0e3c0a247ad909a213a3d4c5450f891e8e1b2836f08c91e7679f84148f2303947f3405581ca01523c0c04d1ed91df6026802d0242184c105838b10ed1d9e025836708120e623adc49d09a50d662db83588eb315dc87c4307860e1b5a3a2c21f1ed613ac2874707a1be3dd488746fd869a45420f8c21b03e11b5e16382e488c7127423146a989ca224a346c48f0df90f662be872483a31f740e88d0d0bae2c3a0e8c1d10d1a2bb20e8c90b0902161c58381d115c60dfc6868b0f09362be47a883a50d7e1a94503806b0a7a0f62346c49d1add07466b7865b03922a6424084bd0aea1fbc3f9849d12162bb42c481c1201e2b647f789910832281c089837900d60c6c0e846778b82406a32dc4bd09ad146e26e852f0a35196629e820f1d7d18f608b84568c57045c0c940d5844a035230ec29b05220d2412f438f89120e3a30dc4c108c1148e22f85228a4314843a28d388c33083c09882e68a3b14dc28e4127809e117c7a6812685f307a417c460387be43042ab45f98ade3ca2005c56d001515960fd86e10cf644f427f415f80b2015c0af422b840e08242bb8fa2834b370472a8d671c023a6474e83fb0349089e11582268ab31a347ca4527822204544d645259f260b7c0888115134500ee160803a899314b431544a5894a13245184523809e34241cd4521811a1d146fd82691c11133e7e383aa81a706d406944c986fe28ba252c383145d08de11b84a50226045c48444a5928204445754447822e1e6a208c419096e0fd4208441b84a605ec3a08d8687c71564716833086c30444180815d21c641d21accfc7075d0cee0fc85471d8908e62b4829908564362119c535067508ae115823304710cee2a08a50846314bc29e8a52844f08ac11c8231044e330a166c1f9059a0b7a17bc57104a60d2414c42cda0f21402158c1f92129098e13185870d25)) (q (ReplayFast.packedGroup 6 0x16fc00c83cf19a616241a8879b0ff20bcc094805110d104a63fc813b0f360064631861306a20f3c66985830252328418f82f10b1215cc28684e90f4a341402482030fea204c7e881090b3e3d7c2f682ad130d1fe63cd8351079e334c2c4801918c616fc3fc871d00a2213c434cce91f89213e2dc847e8ff316242b9850d0b6a13a4427479b879e334c6318129205a3234275821f0f360bc486e822710d91e6e64685b5205a1c7423f43cf8252161c7ec41298826339c669858906aa00640668c630ae6173c4fc83cf0e3a0d4440988691932167c86e8ce9025242640be874501da32843fc832d022a17b41568dc318ee08d44b543cf98c616fc6738cd30ae60d542c4902d1dc616dc2da81f313f2006406685cf08ba1fe41968ca31942337424081150f360f3c63b4d058b3e3e2c2084cd187163342676c38d22a533a62df85791e420d745e8834e99cf161c66ac5ed0aa2335266ec61301f2327a66dc4b3020533562a58a2a958316dc2da85bf05f203e45604cd38aa2152c29c8a5698db139400c904507260e2c7a58c6c99a313941c98c6c9993173c27d4cc58976032c6cd47819d1216fc00c850d0b6a1e0265ac2ed1f8931763b683c7077e317463f4cb3878e0efc63f48758b7e139c43a4cb188b216ea438cd73052d145600c85150a1e0e4c3d2431f863e0c844384ca380b6437428a4ca18aa214e446d4c9f865a0be264ecf5b01f901962ba90bf00c9326e25985e8993300645f04c6398c61ea2559c5ed1449280e5598a0299171d1c5004c878b8210f42dd4c6d8b822b6439b4c678b720bd423f45dd8bba167a631c58718c531962ba806487331f141cc445d88ba059221dc7c5092e0e661cc843a8f031e042324c638b9e0f5a17ec53f0bda0bf2630c5ed15b51846308892f06322b6a308c31f0c2126e62f689b898bf17ac2f68bb688a7163c06642dd886a045c16e845289df11142774c5b886e44947cb4c59892e10ea62bc34d014613140d64c55806a034a1b0c1cb06c1314e2bb867698a30afc26446378b0618da61dc67918731a141724c3782ce3c7a61aceef1dee0ed477443ff8fde16421fec3fd07f30ffc1fd83f91af50ffe77283ff1af90ff66bf8ef107fa3b9a0c2c185035d30ce2c68bd0984b0aec1484a31869a28c2169c2d3099d2f862bb88878e06167a001c003110d112e001844a8893000c22448838006220a3c0c0030f011df6001877c97a3000c8624137800604da277c00309dd1e9e00187a696c3000c826473780061cda3d2c0030f492cde0018f0e807f000c01f4b0f80062f82378c0030de12c1e0018fc890ab000c42a4af9800642b2577c0031efd2bb6001904e8e07000c3814aeb80063fba571c003201d033600180cc805b000c0164ad980063c6a375c6f30dd52b2e25f834b018e404c00e462f8d6a0c443174ac987b217e4059457fa19a15fc25748578966215a409c003102529d617890ae94d33f3c2574a61886e045416e8b8494a70094089901494a312f44cd4a318afa028c14c4a2f87be0e142eb8481007a2e1c35f4a0787be40024fbc3df070a40024e9c027219527361ca8f051e02128c726405f8692017a056c0ad2132012400549b5896e0fa406f90ff095d14ee29d8a748ac712cc2da8563095512d625a875a830b06140d849a38aea3cd20f3c2ef03cd1e663cc813e8f07138c3c1499389663e9213ac08f04e9264625a8d32931f21140eb497589420fb24a0c57b21f1000e4a08002929f0d341494845869a15ec41047af836e073a3cac1151095000e00187950bb236443ca85d9061e0c4c3d747d78976134a3cac003108a1f5c18b8794908b25042ec88448a57137429584fc92830bec001405f8ae2017c43e41ab835614f42a48c22835729542978a5882d305a468781ab1e1910762db85b921aa14a20b4c41d02d2340a043c113010d077e110818b89d6077c2874189831206340c58db68313001c0c48d58921730946138541185d230e7358d8d1fc237b2218c43107af15141eb855114a510c6218910b14b922fe0478006915f0e6c1cb8579221d227e03e80831a910836211820c91170a941558aba911317ac5db48879e361192441d0611d5121e62f58a2a90a710e45c848518bd62d82225c5bb0893112c224802c86130c2c1848a24902317b42f58b8a8fab1f54588478994ba27dc1548a2c85fb2edc17e8bc48f0b126c26944c7898e04a4289440b88163f9a3afc42b01c11aae43c8d1286870d24129870882a307141a181508d533e842ea4637803e1dfa301c1b7037a37e22c2c1bb1186045c4864217842e001a019c03301b20554036440181b203446aa43379f36091a032c4bd0b3e1054073841500ca103a140c43902ce180a07bc34d069226a44ca835d13a603dc4e789bb12ea0c3c87488c481ef0d344ca834913520b043c2878906ba274c2f385e50c6e270419b875f13d2161423284330b6a10f421f8811050216044f285c910a2277c07b881504023c6a140c9c113b6274c4f383f305020f7c36f86790d560b5c0f985890a260eac4ef8381216a10041df8efa8b0b0d343af89e9132a0d244d482c106ba274c08688111f2e19e42c289e705021aa44ed4585869a20443af89e91e0623141ae89d30b0a0eac42989e5074a25d419690bb1ec5214e1a6875f0b0227a2428c66509ba3df23afc34d0bde) (ReplayFast.packedGroup 6 0x7d416f89450d06161c38c8b250b861752163c025010e1acc2f68219058e16fc5068a6f157a07d44a285870ae62c9451e85c30d522c4a163c5ed141a2af41638b22804b17b404382190a4e2af44a28a0d06420b1c59185bf132e044429d8b1d2166175442487111626333c35d84b3004a2c8229dca0d06420b1c591857b0b7e265c08884bb0cee333c1ae8b131f7e2122293c5ed010e25140438a0d0642086429387ed1645149e5068abd058f07e46a786e90dca1a0c38a82d70b4a1752043c5eb0432021c16382e50b8e1754388867b0bda2c5a163c5ed058d13e61528aa4858f021c10c85c705ca1754388867b058e17ac5158a8f166a2b6a163c2c707c316fc1a6830b8af61c4a184c2a715090c16035842f07b50b9e2f69142858f17b404388890432021c2e382e50baa1c443708d4f10f207e48a2425d80ee01bc85d90e4810f097418482190bda021c2e382e50baa1c5c2fe87110d7619ec2e7832b060a0c2c4c388fd00d60b1c1738acf022600940b08ad303923f0a173c897092e42ec67842c78b8e175438a86ed0e2219ec44f858715ae138c27c408785ca17b42e385d50e1e1a1438a86ed0e221aec33d83e1130e23f41638087159e2b44012835d13262b4a163c8fd060a15cc2df85c7097619dc392835d1586227c163813105ce161c5ac43e1860a15cc293867707c239444c14527a0ea147e432852712450f86342835d113e0f8447d892b0b4e13e610783a50a3d0f8615f830102622272185cb3512f10c1646789fd060225aa172c5cf0f5a0c2a12ec3090ae616fc2e385cf0656086435985d50e221c54387867b0d1619843768685147a1fb417281f31836260c12e861309f2016c2c483e106ae2b8c0e3814a84bb07cc2df8573147a171c10c825d0aa2161c2098305190214ec563425d84ba1acc2e7832b13fa23f45618a5f0496016c0358cd685cb17b417285cf0612086419586b3207e171c2ea87110cf6314c1118ac4860b0c144788a7d060e2a8a182c4e3041e0c1428f83a514f10b9618485bf0ae628f43f6903f082617b4172455193d632044fd42e58432171c35985d50e1e1a14388868b0cf60b9436288fd1586154456b82c70c311b1615f8b35150a239c30c8a8a85cb171c2ea870f0d8a1a144678a2714420e94172411d823e04743d24c53943e233c4cc89fc976f0d342618fa496b3083c56b4ac5a05a437411346d7943e2e542c2820f1d5d0c2e1858e12861317b410c85c70d661754388867b0dc2173c1958309158a353c36b8b59024a2edc4c388fd159e044c6eb4b598432171c2ea87110dc219ec5ac835d18a52b1656289288daf08642e386b30baa1c4433d8309113e1aec3708d4f0dae021c5dbc1f920ea149c4674087930e23f40438ace8daf08642e386b30baa1c4437090b506f2137c33d8309113e2d6438786850b8212ec6678bb711fa1b5c5614bb78cf60afc67e430984321acc5db830917261acc2e385d50e221b8433d875916b12ede2e385d50e221b8433d8b59069a15dc37984df1a9e42d40f9837909c219dc25281f9216e2b3a5accb59144a2a2459a8ad496b3353c13dc27b02a607dc52f4b298bda2c8a4a2c5ed0bd62ca22c2cb7f07be2e420ddc5850376251258bcadb0d3241d2564cb4d04962a0a184c2190b8e0c242ea87110cf624a44cc8ad492f341d4473811112f12b1656a83011365266615f910291f724ac4cc88fc913f24945688301135d215683788a08f53131456441ab8f5206aa3fac49b0f6509de2da82768fb70e1c42a4301860241da25bc4b70fb50e1e27487f486eb01fc44f433b887e0e1a06ac29f01a9025618b833a807300e404a427786ea09da048c57101211036072840c913715b444d47838b921e0a3ffc5ed0bd62edc2b285ac89f3238c64088fa89c328c427c87fe86fb0df427084fc891f17ac6304371891e0dc2237c49508dd2afe2bc850e81433cfc207404f8142013c20c41518b7205448664a6387060e04499446f89122492172c13108de0b92429c853171d27e68178fc283630d2c0d848a18b1e2f42436c86d0b2121c615f8b16829b17b40a647ed8b7e031a3c0c5b50b6e071c08547278382135a2d9c01f095d10762d9841c8aa307445628a6319022afa22ec45d16c21362222c44508f1145625987ec89eb21c414942f1822e02a210ccce70aa214e427a41e389ca33b206bc0d70e4e447c67a415b914233bc1e38eec827316fc094c5791e4103e62f68a2a80370bc40948c630b7e173c00c8139003615ec1ce82031d12056c378802d15b216ec2848c9f01f2086200dc01b19a9056e27280191d121434798821b19a1006e09c8c630ae60bc409485cf1836078c00d835102b5006e2b985bf0032130c196878100362c320adcc6305e215cc1a7867682730bc40948c630b7e173c6368cd30ae6323428a85b50b6e16240ad8c9f027232620adc35118c60bc40948c6d19a632342b985b70b6a14542df85cf0032327c0e180f902722cdc33b859f0236039c0ad49b98b7e1424658486d8fde13623f6c5b50fd921a61a68102909f17142e185ed17411fe62f68b588feb0e248a9479b8bd626e22e9c24f079f16341f642f185e23f6409482f106a217ac2f685d3174a2d645cc90e9125d0c7e024804d03610bce27290df06ca3cc2178c01902520d542e78b37093e1172094c41318c6))))) (q (q (q (ReplayFast.packedGroup 6 0x25c0108489102500862fa80971116173c008841304320ab4388868b08262af40c185bf0ae628f425f886921ba0cb440980230042338410f8b0d0aba0af43c984270661004604b84bf0bea08642e78011061a215c0a28526861b1644269842b09023f5c2934011812e15cc0088812855b213c2ea414b829237d204bccc902960c3404b892e8297025c445821906a217ac2f686930ff22b6c34c8848812f222c04b84590ae60c342df85cf06aa0fbc80d818307260d44519834f065a43742c28089004202143c88121027e0ab40a5872a88b3222c04b85bf229a002c273839307161bc42dd84590fad0c36209809683070cb4186414d959a060c8138ad2812f332404b813d012e222c0a685ed06aa16244128510812f025c10c84c71116053404b845d090a17b4415858586aa1624288c7031ff1117604b821908ba17142ea87110d762b5c7a7445d8bda1172277c4390bed11765688b13135d025e10c80970bea161204bc14d06ba17d4553857b11160d541a8825f0f8624ac1498085012d041e22b803d020e053c45d4097812e1e9a0a6c2190a22053427784c6829b173c27d85110b9e053410c85f50a22222c2f685c707de175414a8711205a0de41a8845c8a2308642fa8511199216160c2848110d914462e784fb0ae617d42df851117aa2a9c44582190daa04942f6835104b221e428f8ac7172e16145648dc890f323f4567898714be2b34569818310f1144664d8fd1003e0d3a277c5eb0c21131e0d181858bd61e6c2f68b9916262b6a08ec5b5023a369a08fc4c30026047c0c240fd81fa131a23fc2c11edd07c616581f0875313bc01685b9075211fa186c51115820c32589c117158d2b5e1bc902c958f42cc62785d4867f15ec887429b822e449485142398692094c11c42558bce0a6a048c09100960bda085c255067e042c016488b8bea00923c4cfcd01ad1b2e445878884ff022400c808504fd149e1e687110d7617b42f585268023004431c445d8d761b2c228845d17222d344d68c37172d02ee04480850176309213fc0b700ce09fa506c5ad14192a364ab83df127111ee78e8c9508f5222e4458bc511162a32562cbd3182a0f7c6134abd897e3e92552c389200d2a3e2c680cc864315dc190451d87be1472546c2a7152129f62f580f88dd709241ee824e85cb10f428a82e48a3b427c375851c948b29146164a718b06317a163c5830ff1029616380a483bf15b40ef48638b063f722ffca5d0bde28b2183c5ff060d1e460eb80ed0f220a420b4ca7110c605a253ccb5b0bde2df2537c355019923c64788bda8ad3411c2b443678ba60d9c12743cf879e15a2529cd451b3e001a527cd9521f529162f78bbe946707140c04a0d957617bc54849fb828e323a4e4c5ed0a4d0dae10b8dbc82db0dac0b649c386aa2cda4dac35509663fcc53447f98bd61fe2497c5eb0bda24bc2468ba49333158c4da49978bda17ac49784931731264e5c98493125125e60e581928fdb43dc64246d58bda0dc2290c52102921b523a6c74d0fda32124acc0730b3d1a365fb868d16d524ae8a58292922324445f8837f07062f4a488c38107062f223d6c7ad0a9615144ac48fb88b63c242ab48f1870a2fe244fc291053615c40f6489d9c3a0ed47124399892e31641b2839891130e5406b43bb87763a4a43fce890bc633da43cc08f14a5219627490da906f39ac1e08e668e9b20dc0aa8d968a531d3429444ef90fe13bc016486387960f0476a439b80520e6a429ce5f1bb233e23f6d025192d1b1647086c514251e963d28cc68f5b25942a0895a8c37186c0388ad88f4b3ab41e08eb08f1b330474d83c11d291d267a78aa48e7732ec65f83b519711b5e8528d4e82d3338c1da8ce481af035c0b4415b82b633cc77b83c11ddd1b160988a448d4b28cc1ef8a4e8aff12cc2bf468d84962a72342c383211e218a32fc65f048d1986217806b06fe044c1ed906d08ad122624a84890e9118661c9811f1321029678c8071071a13042bc8cf7083201240019149014a03041fa8f548c272e04246892087df0d54259835114d210ac1f7857f005205f209bd029026e1cda2e3c5c30b8a2e822d2c4c10b820f622a8c5a708a914ee04480850531090e2bb80890485149e5cc8b8b0d1a2eba22ecb7f007a2e0a190c78d0e064484066430d8bce17947f6430593860e944e442e582a216ea14ac29510a50b1e1c68990804b009419082e4804b0c141638305004a124c18685ed16390c36012848d060a17b42098b1e860b17b4182802509021cec2f5892f0b121172182c5ed0a4e009424985cf061a12042f58b990b0e162411187b315320c12237c41308dd149e2f6841308de0092190c49500490c1619583f10dad021e2f58413174900960128b27004a021c172c5ed1259021e2f6808704320b942e385d50e2219ec01289b706020742043c5ed04320b942e385d50e2219ec0128a29010e2a3459a81d0810f0094514821905ca171c2ea87150d4a1c4433d83211782021c0e8899920ea260c5cb810d03e6130c7fb8f1906f20c145c44087945208642e385d50e2219ec0438bb48643009410c82e50b8e1754388867b06422ed45db81d113322e5a190c0251452086417285c70baa1c4433d808783a207e44c14025810e0094163c5ed122100962f68219010e00941638997141a0c845378abd0222) (q (ReplayFast.packedGroup 6 0x9a403e805d083e19d42178038877320dc1dc889d1c510ee61dc83bf1c3520de7128e2107923862290c577129d0dae2908007800e0daa2a6c0151f75103e207854d078e0efc656454d9cc60f546544377941620dc2a6837714d920de52a854d156908e6552809681bf0e343e640918af6139c3a08253001608e406f8090904f199c2c848118cf61aec4084825897e1e12122c537054e083c1228b3490230b642d58b848faf0a941e9478d8e2207cc8394705854e0f4a0f1c4e5070e078c8a983911e62400c45743d383ea1c121e2c78d077b0f141e983bd19751f1e24e85da8d67163c537441d84060804016413381e604ca207c837195d08be207841d1a0608bc665441d848208b475f440f9dbe339411a8ea683d33e3c48f40b583d202d4175841c81ab076c06a8225225d054e13d815315aa07d454443f9952e38f457443b1865a3a2a18ec6b305f909b6125826d112a43f20c0c87d0b6e0382053c34916320c943e380f706ba0d342f385e50fae3cfc1d8824d063a0ebc20780c101962d0400b8b310302059c05383f91c8d1f5e1ae8b3b168a0e94509853d064a1f1c77742d385a60eaa3eac9d31e811e8e3d188f4857702fc15d44f9a10a4332184c30913e228841548a42861313e41848ba48f87412406b439b80260e6a119c0bf06ad08c6119854f046215246104233846208cc52b47a38bde239a27cc2ab09f11e4e6db8cad029237da3c8c8cf0bde237a2fbc5f7075d0046008876d871a401a3afc13b10791d1e89588f686370c5c52a895b06362ee216ec8b5126a24cc16e88fe8de327b4413431386263842288c6110fa90626529876d076a062471b81891a963692010c6f1004200b2241c5b5102a2b621f1c2c107c50fa62418bf485ab0e941bc824d0aba0b5474a436f98be449a1b6c5bd05710c4e65383130a2105a61f4889a814302840b4431d86da0ebc1b784aa862f280c18e831715a91cf6888903f05e60144801472b887a17047258f148dbf1bc44dc438987120e4437846d5961e1052354cbbf06362582349ce390a0918be4f3811717ed186e77e84fa862b186c3178315061e249a317cad30636241230dc8d714460c4450041858c3606144fa461b83ee07ec504461399161d1c0fb8a64842f3dac5864007800e085c1348dc68c1b23441c288d28a4f149c46381f911c517de78187a28b43261408888f686773c0c19d43f39d0e0fca04dc56f1332026c1f48f3a8a370e0c28d45858bde30b22aec48320c9151e32e88888a370e942e48f4f0d7e1bb428d453f9d1a3a3c1e0873a8a4f07ec87a427b89ee09ea144c57d0512025220cc06f0831047e04f811e8a230c7450044b187060e045bf42d1897a12c416880cc89e32bac79d44898112183217ec0250b06173c19580bd09120bf462687a9205d122605e84c509ad0bf62e784f705f90d1e0158d00807f00fc1a340bd8d66009405e853f0a5a11542f68488817b13c428882bf08aa02f4012856f0aaa149c3cd85eb0bda12f42a385c10e4a16b40fd84c92191149e2888455017a149c3fc84bd0a8e021c22e82e68a8f17b42f58b9913362c4a293c4550f35144622a848e89e311544a244c783f61aa205ec5ed012a173c19285eb004a162c05e8455090b2514515873d177911562c1802486330b0443840958bda025404b8ad5090a115400d8319012e02545cf89b3125211741a88b52890b025c04a847f94e2009218cc5ed0826025c04a89b315aa086418c8455862e289218ccb93022e264c56342c786ba0d3a140c355151d02566648094829b0e1422a4095829a170404a847f003612ec2f6881113562b3420989210c262e0418c81110b8a2a044248ccf1695053604a847f003617b44d58b7f159a2c4c2498920812b02541a8847e812b17b4140814d058e11fc24284df003612ec2098095058242540fc896b070242d436f86e90dca1a0c38a8f97021a044426385c51249131e2fb85d50866393a04ac4df1342245408880951429121600d89b716ae104c4968ba308bb044424685c510910a062f6814d058e11fc00d82810582117484a81f912d6121485a86e90d063dcc50f4485870a287a22ecb97136e0fbc1c2811718b62eb2140cb5713422d3426f8385022e0b3450a414d8bda0b1c0e884df08fe261c561814d159e104c1728ad105022b4a0a6c1d10036451c36f86c907de0532163c5ed058d0b962e082e4858f11742f5848503f20b1c16084c90b0612262c58bbc88ff1acc2f6847f0a8e173c24481f9064a3a2a244c0250bd612162c18ada88ff17b4012845d8bd6160c515431983f60c64088856505be1c4433f85d50dca168222cc1150c5d109e1c6861a810f17b404341f189e207c213bc42b04ed0cc60608cc4829f061c0a7430d83f6314217cc0e10ebe0fb20c2c1f914d5060e0fc8c50827717ac0dd40978022139482a8011012e222c81f83510bd617b42d680870ff228ac23f8ada812f173c27d8011207e265c00884e5012e144c2f285e3207e08642c7818506062f4204bc379002240fc10c83cd0e221aec2c584e5111616fc04b83cd0e221aec2f589c9197a3f446d78c670c0d025e2f585ed027a3d3c5d2401199920042011c5bf0ada28f2010c13b05f1004604b81711116025c2fa8011097e21a41a88219079a1c4434585eb0be217b43fc85ad165e2b6a008c0110826) (ReplayFast.packedGroup 6 0xb8410882211cb1034620080d901a2356c2358d3481e71d3407f86ab1bde03cc06c80d11ab903ce0798e6d1b1e38ac74f818f036a05ac10f8ec081e7180c20a846b01e636247338e97031e073c62a80050ca2188c08c44159a7e37e4700818f02d6087c70341b3817240c42ec82271ea60f442df85b71f8a012c0178f4d09d23d9c27283590a1213ac2c18f11008a0f0c6ab8f7b082a37ac7898e691e0e362c3a68e270c0606ca20ac415088e10841e38e611bc2063c6c24447846a08fc10f8e7488430f1c73080d31c3d10566ab8cab1a0e31f467d8c6b192606dc0a381b388d606ca113c0b920624444824804501ad02e6022857301724444286886501ad02e62c183d101720f0c8588415073a135c25d84d90902186c0228379203e112c2108ae51792111c0f9903f043e089c352444b83a22fdc22381f3207e087c52d8227865a089a210c3df16022fac1788101057e2dcc1a88b40882b160c1e88421078642c405c84d7097620f40928045082910862b98bd51e22117a20acdeb1bd20f5463e439d93ce276c1ef89c083df2a344b140b9882a0e742df80450b06031c1e8861b078615cc2c38589043e193c10c8573004a0cb41a88cf31cba3be402c8ef5146607bc02b81b701b210940418e491d96128c15080b8882b161c1e880970c360114343832d21b6056a1fdc95709222faa1ebcbe30a1d01161e883c30ae62564287902d09d201147e9839687a3196c1e1cff90b7e1dda1c3c6871f3e182a0abc93902ae231214ec1670785070e293829c823b11cc0e1407199da0e34038811c86ef17bc47e4365879231e20d0d1011ec20e520bdc4bd0f09038627380e10402080c0bd83eb005903ee1b2890c808f011c07d81a102410d961b2865c86e74504487436586e623e42c389090c362324111820f00b20d9419443738aea1ccc1aa8589019a039c0768f3b1f86218a1b2c2e1210505e60bc851a86832cb43268aee81e313141a680a301e228c20edc37303b50b566208a08849b42a4887870700a21c8202fc4b900bd061612685eb03090a76477890703ea23620c2c24d18be0cb427d829d030a081c745429d87ae093615b86cb040e0ddc27d8e0c8493159c12d422989420fd20ffc34d100503d6079846b099a03d20edcf2f08f1062e3de819081ff25344a4405980b23ac203cc125024203fc23040599d6e01640c58eab00f20f54663418b80b20f2c03b8cc681c7128486b40599d62016475983d11d6d016675880c11886062c75b83d50792331c75580eb01c603a41b28fe91d4a35ac72b83ad08d211d42388eb50b3206dc701805903fe0a747518fcd0682076a0ffceb1084201f406785fb222e0fdc1fd84a11e5e3aba0edc29d1d46162c3ee41b3831e17cc09a418b9d621e9475683b521ba3aaa0bbc18b043903c60d7824901e1017e0ba805e828b272c1634107840e0adc74140358af216f485484e507220e242dd844b031616ba010c13900420fa43b68125200e0de482a85b50af6443c2fa8ca3073a16fc2f3835d0692093401a861b02b6161419685d70902041c10f8129904e019a083c2371f3a06ec05d89b5020e1afc37685ef0f06288205dc96d13fe0444469402187d21db409280210272179c01ad0550b6e401c2bd85f50b7e167c6d6910d0fb61054869842b0e0605dc3c0402180420d2409c40218b7e15ec82a910f200e0fa43b6812506f216d42fa8ca30b0a0b8430d80210bae120401a80bb025214f451d8a1d12e60404504412997e62ddc584810113c500d62bd910f0bea0e7427b8dc1190a04a46e08c85006a098410f8dc503b607fc32a86570366097c6e5412984521d146e240bb8a9e02ec0a281290a6a28e20a2c53512e104a608085ef13f902ee29a8a188043186c05d83e90eda0494803839120aa136c2da857b221e0e1c1ce85bf065a00846eb849f028a0b5409445859fc60c8c01282270bb217fa16ac35d06f2098410c819901ee14d479e8bf91622303c16a81008a4317bc60744ad8fe22c421f4c4c510d10f0e7b986790d921a247f886eb1ff90d6e21b81171339066629083c313ca2c2c2d88b0b156e12b45df8b0b156e0f0c4f286a905be19fc340866f0c9206645eb8a9909020fa20ccc08f04ea0d6c0cc43e98bfa2efc1e189e50d5225840e5816100d629621e1cb0b07d22de41a584bf177e17bc6168fa518460f0c55b81fb0d52081c0d583b087d30fa4290cbbf078616121f4cab716161aa45df8a4514b21f5c2c18c2a878720dc5fa85770d5222641e1834907d227942c1858906a20d4c5858c2b168a1c0c08b90a30cfe1a040b28c990d8212043e78f691846336c60c43e99132204a1e1c83716f20fa425f80c710d22c2c611823b17ea1aa449d8f970cf21a247c482490a4242740f983c30bc10fa641b8bf513ca2c2c1f48b78906f15dc35485c109761c945bc8b0b018e279441b86790b623e5a41bc6891f2a058c0b3815918310fa608b844f0d523dcc33c86810d121b047ca816302ce30647ed8c0b07d23af2354c6a914b119d628185518d8215422f0c67f0d021b9436085030b4e44e422845b182222582256c1f514b1117e21590c707da3b8c1a3441f933e045c59c42d18c360b7a14fc1170d25059626c91370eee0592134c9990afa12f42d885e1095a0714168809d0f163f0c076829680bb117c70a4039853e))) (q (q (ReplayFast.packedGroup 6 0xaa40fd826c80a7014c7e8803505ca00bc42b40538066163c2c5857f006a0fbc0e28357067a009481182e50a2a0544020802f0d5a186c41e871b187d01062598e3100661ecc02e803502a2048409280410b8210f43c4403590aa00ca017c0330b1e41bc25a8fc315c60494019858f0b1616f425a906f00da033404d8fc315d62b8c0a8908307de00d425b80530afa10443109041005d014e841803320de163c7e18ae30b160fbc01a84b300da0d445348151019a03a457585bd04b60d3c10381f120961e240298448816f02dc003898d0a8206ea062c5ef0a3d026e0768fc280db07047e140339f8641bc259803300da066c257842b15c501b603689f9006612cc71887b30fde049402e863705ca03642c8406d80660d541a8812b02b20492019c06d20de00cc571842b01f61ecc7e8849e806701b4019835106aa12cc0eb8a6901da039404d80c50b06159c2b087090bd216fc0c240c586a226d432e83ee81370d4425981510f66051487089b50ac6321c24f406d80660d441aa906f096612d43c2904900da158c2c68a8f01362b8c0748a690ac2031406b406da0de12cc019835106aa04744da859103aa10ac257819f033a1e9c259871f06aa1e141a889b502e604fc82484b50bb20bbc12e806d06da04e412d820700ce08c409980b70f221fb408a89ea80db4124444886904b6035c285806700da1e442f7836b13e904ce4f7836b11a50476837881313860fbc076865c806741bc2598033026e047425a85890f0a41245b08aed01d2151a08ec1c1026e160c012906f096616244098b3715da0d5c26980e90c360c9c31b801f0b66088c02c883d1fa204740994137806604dc25981410182075407480e50466051c25a8785209216444cc8888828f16441a18184828307048378b6108560d5c2cd81d6826f41bc3338aec806700142598033095e06fc1ab902302ea093c1ff41199f322642019c0050b7e41bc2158ae30b2205444cc84e707d6158465e83b3023203a401984b51fe900ce19380328267373463b8d93045a1b1208cd06f16c103fe2a5853912bd03ee215877e81eb224c04b40dd87ee025205cc0dd0172241a06ec00506ee243206cc6e3087a26440238fea817323f41b985ef121a02e4068c58303a102e62f7890d01f6161c47f8909070214bc05c8a07120902e63fa84b5120605e448040b5897a0f62036ca2b119e288450f89fd144e045429a83a51bcd018e06e80d6808b163c84485d9206216f4272804503c6018c82282f31e9a0bac0b6406398361a1c22683ab016a3cc2022c5d9206215ec85482ef05e500be00a861c800b001425983c309ad00662dc8441042d00161e185730172089c00283d701a243cc2b980b9000a089c1e8901f043e01b42df85831e220f5c0998063003240c4022802f01b20f1c641846b18dd03661e38c7d18ea146406c406d87a202e41138573000a0f5c80f80d1043e02e41138573000a0f5c022903107a2160c788811901a2018c00c83c700da03fc4a58519199901b605c82270ae600141eb83c3008a0f442df813301a2018c00c83c7203e03d428c806d028e329208cc019074a03d605c82270ae600141eb80d107a2407c6468237097e1bf4102406380320e7c2b9800507ae0f442c182271e220de405c90310c3601141e185bf01a200bc844811902661d3407a86ab074a0f044ae8953126e018c1ef846b1c4d04ce7a69031028232d42ec40f58e9a03fc4a58f131cd2389c1d181b701e904667a68f111bd6375c7e281330e9a0462099c2ed028104666f780fe81e708dc1d288b8803302e42eb83d10b06089c7888019017240c42b9800507ae011406890491e0e0f0c733802f1bce340c0aa80ff21120e5c30d8eef191a07cc1bc85bf09023f1415e82e921de28f411b8f9d05ba138c1ef855d1279034681883d10ae616fc2ec85d7093a0bcc7e282eb049900662b9800507ae02e41e88227206216fc00c80d10bb2175c24e82f306d209347a682eb026d034600285bf07a215cc05c9031209242241b480d10b760ba484180b881a30114019c61b02b500be11383d10786049c26a84bf09760492002c3d1044e02e47a985d91e9a3dec0d9822701723d4c1e885bf0b6e3f14025802f09d23d9c272903106b2142427580450786160c079800500660f1c6418c6f08d6036428c80d081b3301c5fe83df1795034610f8c74806731ec1ea8de2800b160c1e183d1008a02e481884eb09ca089c284835909d23d4c7b385bf0b6e3f14017804b036603cc7a685cf09ee001401980d11952034e0a38c9081a305540a540338b060f0c1e88045017240c427584e5044e14247a9835909d23d9c2df85b71f8a00bc02581b301e60f1c0d984f70b060f0c1e880450172173c81884eb09ca089c2848f5306b213a47b38f4d0b7e16dc7e2802f009603cc00280330a3201b40a3821f194901b610f8c88806702e41138f5307a216fc2db8fc51e9a13941e18573046e28f460e8ef2800b03fc0198005074a25744a983df126d00166348ca9192232ec0c781b5000a0984133825919b100ce2c980d100da0f1c01980d91ac6063c0698235043e39ca06cc23f18aa061c6ba8c5c806734f46ff818f047e00cc7c88e230ca21eba036c0d101b201b41e38df481b30f1c732406d8106109423581bd1ca608fc03686010c12189436c81330aa6) (ReplayFast.packedGroup 6 0x1fc0418001097e01ec33586c90d121b6c003824b110220647f8834b10de17040ba88a7000a404c4478ffb114505d600085ef108d01ee000807b0fa2211c03e8081201a229c002888f21361ec203dc007000201ec42d8251010601f4440824f0d9e1abc377817511461d04391888e82eb00040c380f71ff6223c051c5bf061501ee1288001030e03dc423807d0102028c1f4888f00f6220412786cf0dde3fec4518253187a031c2f788a680f7028c03d81751eb2315c1ba81d307ca0332128c0011032000412586910da2085c127c001049b01fc0418ff110de104c380887a84971c343fd424580fe020c7f886cd0f2908fe0738340845b0d4c5474001800208b211ac007178d00061a68000845b0b3c240849d00020d2c11a822d0fbd08d603f8083046a1f642f787f7000a1f941c18873000e1f8a11ac2350c3604543f581bd000e203a11ac07d01021ce439887350e1a1a3c3378617201a1d3c119c0050eb908b603f808110461d0c3df880d062207ac0fa879e844f1d5c108874e8003000441042218c360b6208fc07f00fa402408f4217800e2202108c07d01021bda0fbc07d010207dc7fd889504dd06f6442870c823f06f40cb402d800e20b2015c5b5088210f421f802b05f2047c016420f949e1e4a0c0c58d06a611ec0ed8180809f15f4027402b805615c4279820e811302241e741e58ae208240f2820f84a20f3a105c53f0e760f2c1dd404f8982013a0f8c57121f107a62df83890a12220a0f1c5a114d9075e25e85790fcd073e0fc838505b619fc34086e50ce906fe10782ff00b106f608980b8836f059c72241b5871e06ce25d899a833f3f7479d419d8bde249a0cdcf4f007a25220c7c59701f105e6033874d0255002621680088297293c1ea83c913f631e2052c1d10432353a03cc14b033a1fba026c38d014a21dc026807882d705e40cd891b0256152405c818f0c3607e448b816b0d0a209448c419b833617bc48a419b800a24720c7d08902f3247c2f6891480f301e4233417382e616f425e83d906da186c09585ef000e07e448a88b3124e059c7c741738f4605cc0bc856b11e6137c09585490a4e13fc37386c10aea23a481888ed1ea24224475417d89ee07e41038e9682f305cc30d85bd0bae422424088eb070604ac2938549217200ec3508a3d11c905ce30d90890b7a031c09584f702e60e5453181f90a92076409190311d220d1c79680d682e704ac2a485bd097a0f640fc816b058242540b98583128505ce0fc8383007505ae48b88b10706045c0fc82df059a1544340415983f23e120aac0bb022604544b44151931a0e041c18a63137a044456f412b82aa26fc3c8815502b20544468812b11b205ac46a858311ba4224469823d1be228bc35f88d70dca12e423e86fd038505ae818815482b3186c0a8812b11b2056430688d308ae1b0c34180b91f2e41d4466835111950566844815591c217b44674151919e05442f688e082a3233c0aa88ab06da05420aac00711ae12f42de861b017205541ec88cd023a1d6c4694155919e05460a8812b040e070c25e878511aa23642ba858711b641243f383bd0a360f1424e88d282a317bc07c412b800a1e4207cca2b025603e45088a0905aa0afc818832311be290c8458339147504ce2a781328137453404d414b837e2baa0a4c2ff0489051e18787d6828b164c1b7411f869a047a0a0c7f914f104ee0038c1c826f123c588410b960e042a099c4910cc104661a6832081f3001c07c8a3b2112046207cca0901f225cc526861b0266047608b875481f303e42ec811881f30c8c504811d14760bec07c8a5d11be209452190e902670d4450e412b8bda297208ed0890659046607c8a5c81f739fc0918cb681cb139c00b8393102a174c823800a81c3162464c40d983f6137c125883f1f25026e070809080db37b41e58dde80a7383c67581491b9d010615381f5066e3d5a01acfe902b500ce3b68096805f07e415285650cbd009e1df8db2800f41bc01985870b1e1ecc2c58481005e010401a815100a6001c2e0843d082605643bf8991190e04647e68ecf02c607141ee83790812101c82584db019a3f0c19e834f013603a41ab861d03e6009c3f6801b1216155c37a867d0d360b442818b04804f0d3c013801b0f5a03dc08281110a822c12013c34f0c36009c07b806d03a24004582406d822207a2013c3cd0bda1c4437084fd16a624a456a89b308ba2e7a003c0350066161c036813b005e1ecc2598007202e127a003c06d0066162c012801b0f6612042c3861b079a1c4433d86e1006a41bc0298fc306aa163c57586b301360d4425b84b314d2054402084a902fa3f543c5900b004e004c003857d04d20a5c14884110b763f340a281f306f2136c6f782df0a022bd2003c20b000e16b2036c053006a010401780330b16163c2c3906f01b243340b181c5019a026c7e181c915d6186c41e80e501f613e41a7825b004e004c09c820b00da001c53f8a6d0ab22a7207dc02f20de00cc2c78053219a07147e1861b019a03a425984ab006a05440208351067a0c9c61f904b0f11039601a802f00a620f430d8041096603941a883d9064e30fa072c0530966036425583e70066162c86681c50b1e3f0c575857d082200d40a884f904d2004c805862081b300bc3d98443093d01b64d489bb13d226544f389df130a)) (q (ReplayFast.packedGroup 6 0xf8a07ec947000e2fac5cd86f115e2273c41e81cb0bde3c5c5fc8b6b000a160c2c3835117e22fdc0cc8b390a5e06a2006c5bf01f90006000800c82c7338413f40f1870a07e430d81cf0b5216ac2818cdf0299011e3aa811100c9002627b804701e2081c2c3861300122924078800913e6288c0bd81ad09ba067480e8a0f0dd2186c3418f9306a2285a004c19501e205ec0d68009032e05f2004c19501e205ec0d682a3008e412438e80090bb20bec2c1832309323a44164838302c506b60ca82a315fa14bc80e86e90cc6280430d824700d602e20cac0f109ee06dc297819515a629941038613037a28020cac5d905f6175c24080470b0606dc29781ad01e2184c0ca86e90d063e4c0eb8b51003a0b7c4d88111124d075e07886130bb20bec0db852f035a011c2c181950dd21a0c27b82071d060b5c15e80091d2e0e948188a3f054a2a7a004c5bd001106de0d68afd036e03c427b8bab155607ec1038a49037b0a9474141b782f606b62c380468353137c0cec1fb20f625ea0cbce9d02460f0466141959a9e305c5568615149503c6023811f01e105ee2a4852f1491047e2c4865b0b0601f483e8b6081e340c402384f70b0e15dc824859f2112048c44440e983da274c12f40e18bde038206ac0d5008e047c07040d5a1060114070819d01c2035407080e901c24124841817b01e1062e0e589d082f701ac0708535062a0e94681875300de42ec02d90dd00ea048c0eb800b002a004c0bd835104be04ec14881890352275c4bf8705134905ee56982ab02f63b72070c0e1167e255457f85db093612745ff912317d103864aa8a4d15fe2ebc0708aaf03ea40c45ff845921122fa2070caff12aa011c6098a4d00d6186c070841317d2124408a80770c6205841f081cb13b103864aa804718262934035861b15fe2ffc24580e106a22dc2070c2c121d22fa44a089d90396044431982d8808f038457f861b21122fa44aa8491008e100a0c0c491210103862f780e082f710bc57041758c36100a070cbaf1446422456980e103f2249c30d89e082b301ac2a483db02b21a8a0b1ca35152a2f9c1e98b6482af17b45d441358bda2eba08fc5ef175103c62f78b9c81d317bc51140d58bde2eaa020c54f008102c61a5882080ef0454408400f81e201dc0748e5d01d63b4c060806f1b02313403a805b2176018400a80171d16375c23483ad001e145c30780d50c52016409a821d1c2e0bd423b80b081e3437461a40e18bde2e4204dc11500c90236227820d010600f435f86c30dde1a0c0468c2f0a22155c09b85a909c60b640cc88a109590236041803d0d7e1bbc10685ef15ba2f0c2ab80c30b52066445089bb0c360bc2041d037176102060028911069612fc0b8801d17e222445e98ac5182a00f443986bf02c61abc202808d035a07540e98b3680ff186c8294065926217bc4b285830bde2594032807f000e1d8c04084bd0cb61fbc03e87270199020600381ef01020cac03f88c512ae17bc4b2861b0b120fc40418353038a06dc0b540838bde259403285770ec6221a040c9630bde2594032800512b6001c4ab876306aa162406680e100fa24e41c08a0680fb15dc04e819e80cb01fc2f78965000a256c05c861b11ee1d1c041807d12c6019448983510101019626f89830cfe1bbc03240838bde25942c1807f02ae24e42f78965000a1d1c4ad800712c607bc26f83811069020606c816a80ff17bc4b28763102501f62f7858312c901ee2988e04803f04340784001800217b400f40798136106a023c1f901f100b609285c12209007e000801f0bd6210200fc5830fb20014418801f0ee601fc041883b04223fec3dc86f90eb21b444118ff10059007e03f80810fb2186c023801f0fb2001441881f90f2d011e0c38001017a0014418401f83d60d44404400180f6000400f90891045007e000817b00fe01f439c8113032e190432286bd00f6020c3648ff1105a42443fa88288003047c00087b50002047c3988001023e17bc3e580050f8205ec03f807d0396186c08881910c8a19f431682de800317bc000801f0fee07d407c401f800a000400f81fb03ea1e82000c0010fee000400f84f702e9007e3c7807d003e0cd433987e4803f16040e8878f0fca0a940fb40018c3605ec03f807d030206540008581044e072c088818a8003047c103808300fa02040008d5f1aca09242b3801e8003047c103817b000201fc04180811f0e06f471d8e7b008e01e482b83a71cea1cb411f86fa837b047c0008f870ece404410541958302186c0bd807d0102223413981110eb906060bd807f00fa02040c0826b0ce219240ca81cb04650606152800501f105ee08f800100fa02043b4817b0eea1dac30d81810eca07d4135866d0cfa0b7c08a8728830300043b9811f0ed20a943b2417b80f612742eb807a823f01ec844807b000e000403f80830102047c32286470c8219f437786c90d1206f47f884a70fbe169c21c870d10be203424d817b0302157c43341bd800e00043bd882d0fc621843868117101e212c1a88800823f001c000807f00fa06f408f877b0fc6402443041bd800201fc03e87730fb24024411411f800201fc03e81bd032a047c0e58742837b1dac3ba87290c36091408a876f037a0d443b841758fee00143f2407b842e211c000878700fe01f412686d30c9606540e587608003) (ReplayFast.packedGroup 6 0x173c13085710e82017c129858b062e026414c8f6b0a660c9434b83471d96360402c82a103ba00c467980430bf2079204cc085013208b207fc165023203fc0bd81710e22069c0c186bb1ed20b9c08a848e81ff059408c80ff027a12fc01281ff0b9e174209ec4bf004a162c4348532826b12fc18140ff8bd6046407f8007026903fe2f5819f0232059409e848f004a162c25f843701fe008c10640ff8b9e144424780250b16189c18c848103920f3483380fe83931c4403b82e6833f0d440cf41a7800e17ac08c8134833f04642478119033e069c0e3c17b0e2219ec30d809703e608fa0d3c119033e16fc0b28579084606865e890b10856069c83f419f82f61c4400d861b035204660b28007000a11540bd87150dde04642f6819f20fa0d442ce880b10661eec40f9069105d067e409816482330d542c48005097e0d3408c80c7048608ec57180cd063e026411541658466085c0b283550b1206562ba84bd000e160c26b8aeb033d059630d8165041e059404a81f302f61c440ca86e1091e160c2f6821c82cb05941a881a0834702f459441a1804a001c2c18997027a17ac2f689450f3607245d741658432068c11381650342163404a81f3000e08fc341871902f60f341ab8481038e189c0ed8f390bc615a20d0c02502f61c4409e879b03421fe20b2c58302ca00920d1c095044e001c0d18005040d068e0d1801b0b9e082c09e41a3848a1c440d183cc848b02540f9867b047f3e4c3fc42398b1e15f400386b3013a3f9479d4227844e08ce10b817b0e2219ec30d85cf027a123c3cd8f7306a20502113c005044e41f43978094844f085c2c4858306aa001c066807d02cb02540f9800502f61c4433d86e10036186c1a88165090217b40b3821d1f262c4c4d0421d814a2b5210bc0250b0602f462f80250b1600140ef85cf064a17ac2f68484842306fc5de420f817a17b4247800515a9083662f85eb0bda16b44a28611061a2ef2105c79b0bd617b40d18945022e14448438bae83ef17bc0b341ef89ba138c61341ed864a06fa0f5c0e5070d075e15a872f051214ea007c00f02b5034e069812a839f453436f41a18cf63dca08fca051f262862017c02f03ae300a017cba1034242245ef8af71482252c08a80f117962e840178007023e073a017c1d718062a8c57b8ba10c3629040f5802f00d6252a0f5c1d70a92300a0ebcba1000a073e2f78c088393045c84341a18bda06620c1c5ed02cf060c0b38b990bd62e6c1a880418082287a0c1c18321062e6a0c1c13d02cf287c0028b9302ce07e4567416782ce2e6c0c18b1d02f61c4437080051726161c81d8b948307059c5cd861b000a2e4c2c38b9503062b3a0b3d031143e00145c98acf03f22e3c49180051726161c5ca853102ce15dc824806b074a3a5c4ac8d0282cf186c0028b9315062b3c0fd81671736161c5ca8a1f040e1854374868313120b7c5a689230a3e01ac1a584bf2202068412e84b11971059e5c98587172a14b42e78a83159e1bc42b2874b02b31c440bd4041959e2d34160892300d6186c0b38825171e1a740ac8a8303ea262433c81cf163a01045cc80051726075c2a49095172a16045cb41598b7a2b3c1b680c7108a2dfc5cc8b93085e05620b3c00717222d34491806b0c362b3c4d681250a3e28cc78b8167039231c403790dd206201840c441d7943e14f45c98351159e07e430d8b4d0582414c84a8b990b062e5a0acc38102b1073e30d8c38837b0afc30d81b7987641d20d6c53d0331034e107874d081e0f541df80d318f506a63ff848e833b1a1c60d844c832f0d440da81ad0af213940ca861b02f61c4433d819d1f2607cc289837903520fa439e81970d7606dc2f58749153506de0fa8a7c833b06a40d683e9033906b60cb819502f61c4435d867b0c36025c0f98f93035a2d745af8f4f06f2025c0f98f93222221420d6c1950c3605ec388867b012e07cc16b81950c3605ec388867b012e07cc7c981970d760af40d685eb16d23d445b641ad89ca16fc2b9911107ae3f120d4c197032a05ec388867b0c3606b404b81f3035106b60cb81ad03e640fc0d18195032e06b40f9903f036e073c2f58a3b03ea2a6c003858f027206f435941cf8bd621aa0dbc57909ca06b40f9851307220de411c819502f61c4435d801b0c362c4c0db41bd813a162c13241b789ca16fc2288f4f08661de439b41ad832e065430d817b0e2219ec0d4cf9305be17ac00287f2832f065427280f5032e06a439e817b0e2219ec0f9861b05be3e4c2f589a7022205aa0d4c1950c3605ec388867b09ca03d40f98f9320b216fc10084831eee16ea0cbc4c303520d347d284e501ea08040ca861b02f61c4433d81f31f26416c24184e50b7e186c66881970b7506a60bd87110cf6065427280f50c3607cc7c9819d8e7a1fe20cbc5b9057a424c2324195800a123a0bec203103a025a0bdc17b0036186c0be81b50b0e0ab20bec17b000a17b400d861b0b0e160c20983710baa168c2e18bbb176635345ca417b86a205ec2f685eb0036186c1e68007091e12045d7892f08260b3c09e811d0f3505ee2f6801b0c3605ac0bd817d0baa0f342e1858716a905f60b585ed09262d3c2098b4c82f7171424685d481fb15e467f401d81fa2e6c1678481003a160c3db401d97362bc4130801d17e200143db401d97ee137c00e8b6b0d1a)))) (q (q (ReplayFast.packedGroup 6 0x49441e861b0656375206fc1830bd103760c1872481ab17b45ab4079859201e2065c00301fd02a602d8cf28007026c02d8081015200d4012856d09ce0f5c00140359e0621fa001c18301ba12ec04080250ada02a435380810136035401284e70ada037c2e7832b199203848a684e70ada12ec001889703c22b6401a8143021619da01ac0cb0069000e001899103c20f3a06fc1830152020401284e7220903762e7832b010200948a680a901361154664841319aa03740148f2d001d0376101841d024221fa06ac08101be0092054c0d501020094054809b01ba0e2c1c982050102026c2b684e703c2038600383ce81bb02043e6802481ab060c01284c303fd02a603880808137222c040c5ed01fe11fc2a2861b063a020423780d51f7e1754388867b01520e0430d8fbf0baa1c44370809a81ab125c1cc8445087502060c1847f010202f2054cb1b159a4284540409b84f61412040c7ab0049015e0c182b8804f1f341bc8027000a015c040861b0a9e2ddc58482c12106026c5f98005161206044af409b8ada139c1eb87cd0bea3a240e740818c361204013800500ae17d40f9856d09ce0f5c3e6811f0d021b040408e89039e420a040c183140a1f341bc856d147218f401e8971000212e443490eb02d21f8202bc5350a7a03e2013c18f000a334c0d680f8801315b40bb40018136015c000800917510006000802715f6001489f40278012015a000c0570012020400085ef004d0006054800100ae002404087c700ad000602b800901aa00045f28825022a06f45fd40a98152015a06ac05700122544054c00501c10206040809b800a026a040c0811552015c00084bf0dfa0382040c0570102038204dc05720620352040c583000a291c2c98c11028e0d440fb405780ae0204002815700ae037429c80a90002020407f87590c36026c5438ad3164215940ac40dd8102015c2c38214815302040cf8056813717b402b40838306130c1a690128103015c2f6903480af060c02b8001018e020a02bcb0101022dcc0978c15156207ec02b8bcf0702026c708803b0a5e01da04dc057179e04bc60a838116e62c0460f8541062600ea040cb01025e305455881fb00ae2f3c00080a917d60e140408c1f0a82026c349408183060d2c25f9013010102a60c18001025e30542098c0100ca122c565808280af015c5b980830306186c00082b915622c040028c1503f63e4c33f86e5217a01de2c3819880af060c00087a91e4a3052000c001124e015c4a88005038101a625e849d071a3b3443b8467088215343be40578002015c004806480af00042f68926804f2cf40028b3e8003060c30d802700d2015c25d8077022200045d881cb0152104c600848b0106333c29240a9804e00040548c1500d22ec40e580770222015c30d8ab103f60b7c33f86810dca192485e85ef0332307c06e833b18ca160419883f481bb2c0c5e740a9804e04bc000c0010bda2ea4002903280031254131806900ee044430d80bd0a8a05ec42487110e2e1b84321867b0aca38cc2fe810f223607cc0fe80dd012a00040e58b51016a2a1a000c15f02c20574054837d000102a6307863b04e206440dc816e80ef009c03b4057804e015c03bcad30bda2c0202bc0ff025a0de4034814f024a009c30d8bb107f62fac0e580a900ee040431e82bf058a18c4361815d0c9625e40dc816f0c7618a48688469093e36e43f78056825b009c07f812d182a04be0028082825b01a401380ff0c36053c1fd8beb024a0e0c4038dd122662dca034c027109a26c2013c0270bad015e24880770c6204440b0806902ba057c84890e9067204b409786c30586192c315816f0c7600041af83a107563792013c1e50c36120424d849d03b6009c02b818b0396059c14a8a23170a43a40ba86c316a22ea4341800505be2ebc0fa8133150e02d45c1418b893a126c24081e512de27140ba89d5000a035202bc18b1739009e0f2849d03b6126c240861b004e2f7403b863102c201ac51f4027893612740f28481004e015c035806903b6186c511896f039228d419786b5067201dc85984350d721b0c2d482c3058a18c4363864b02ba25e4097816f0c7618fc000869507420dec1b1846d084a132a013c1830c36126c24e812503ca076c24081610c6219ec16c82bd004e31cc3f784cf01f5009e3a980611b76009c6db41e593162b4c0e5903115e6175c24e8ae721221b0c31a81e50c362b9c0a7849102c102d60c180b483ef2dbc0028b7083cb01ac50041db822204544e241c9825628fc5008a3521d2285a0bac1f902e907062f7895483470d440d181a785c202f462f819f85c211520c7c5350a9606620c1c19f0c36060c2df85c1189631341e483bf188e1c2c6244183831e060c2ee418f833e186c6188c4d03063114120818e833f16f419641838306186c2de85bf086244ea0c1c23b0bbe27720bec007008905c6844816682cb07044c7413d86a2420a08cc17d0b7e03fc07a820115b23a2439b40fb8fda32cc6ee405f81fe2fc42de8a370c3607dc5f7805f018e2a5c1fc820702ce0a9449f806b01f603fc5f88a3703ee2fbc02f85bd018e059c54b8ae90646160c5f6814706a22d9a02fc16715d2271c0038be5146e186c02f8481127e263403581cb1e2e05845b386310cf60c041a88b3280bf03fc2eb8bf080870d2c0128555030e) (q (ReplayFast.packedGroup 6 0x1764174810102da06747a68abf073500a62eb849d0936009c00380d700521764174810100ea004c22640298bae126c03180279e5a1764174810e804323bc550805f14ce448c8748a7306a229ea00bc007038a38bc09d81b102fd00560aa823c8017175c005805b09360054824858f1fd2410c005849b002a41242c78347075500560058007093612740e0801709a2042c01485e506920d34142902f14661fbc09280d700421424002817d01f61d1400a85910376009c01780050376010405d82ab039a08bc721818d060900be092802f00a6055408981150556261a017c0c5017100a600b800b09a2042c003849b093a07040818028802f12740058017097e0d340858e78802f002c003849b093a070400b828f02160124146828704fa12f427a80c1041212740058007000a186c06b815b02660d9c7b886070b21005e0058007093612740e0801701ae00840229082802f002c003849b093a070400b802981ae00861ca8051073612f42be86d4802f1274092800b000e126c0e08261000a087c06b8509081e03ec0dd82370a6a00543a680d301e619647128fe11b11005624d90af06aa05a2005c261000e002c00a80bf01820acc07580ed01ce175c24d8017097a015c2be879d1e6a037c132858b00421274092849b04620e6c07d813f0e9a013200bc5d709361274005801501ce03b407582b3018202fc00b90491fd20eac7d6833f0052342401784bf0ea100be24e800702fe001c0008069037626340a8858b0a82214c529803a802f175c00580150936127407680eb056602fc06b8395203e3d3402e833f043e04fc06985f5025100562eb800b000e127424d8015097e005c2c48666802f178c2f3853b019a29bc1a981bd002e0a6407485830575005e037840b01ad00560b784d68017001c01b8291005e1e1400584d3093a00542c7858d01d2135c1578349068a1fbc0b281af072a1bfc3e14015806e00bc148800b15f2135a005c5d7001612740608037005e1e14148801503aa176409281e70646019c174812b02aa056407d4015801600dc077400b893a033c06080bf006e00bc3c2829104c2001c85d90dd00ea01843a98751002a004c00b813f02fe01ec1f6808701ba03a42c585830016087c118908307720b8446181a500720ed40a88de6807339340368eff1b063ae40dc82250071021e0038075002e00dc01787850026127422685e5027a062a03dc57d0fcd01b676c83bf1da900ee46088bd116e28bc45a40378bae00ec25d84bf097a178c01b849b04f2412406b804b0c720e5201bc03b0936134425f84bd04f2178c2f382930976001c2c7833f0b160e540748353006d01a603482e306ca31fa034c06d1909013605c849d131a05cc0dd403b8912175c01d87271e8a135a01bc0d71f5a035c09287c3067e00dc0338179094a04ac0aa814b1b6100ee037849d07c20db41ca878511421f0a017c5e304a900b630d801195a200445d2802d022d00460168b9f0a822b440088b810b2628840fc807b005e0c24083402f816a2d3c158858b17450046568802d173e10bc2a08381000e00040088ba3216a429c8554011973e0e042a08011150a07ec883803b0dd22d3c34190a106a22c7a008c011173e10a42b889af0122059c25d80dd169e1ff4510402d809a059c510802f17022b440088005174a00b45d18235000e024400089af07be21142a782b706123b82026d089002100be5688011005a288401789af0122059c260849d009900be2bc8ba3002200145d283e901622a143828b4e805b2b4401789af005a139c034881d0022023c24e9149084d01a6017802d002226bc415809100d2059a017c02d0ada047c5688b4f005a0fa454284e700220b040178f930d021b0400380010bae1f34676848106f2059c530819a805f07d4510402d805a26bc0088429005e004401685f5135e139c2b680070162070412b8687079d00be01685f5135e15b487c80db0ada139c2b4842b000e07aa016c5f5030e2b44273802f0402080c0168087011f02440b34087802220ac56c8462805f162c0c38b81150a02b4047802f000a2e9451082b7061214dc6bc4011974e0044492401f9f263e5c0f9801e802300440af8b9e8023032c0bd87110cf6069c30d819715a203fc261801103e63e4c5a7834b1f4a021a0afc5cf036a2b445d381a70c3605c45d28587018e057c01785c7150a2d3c29684c682e317ac5d341178b0e288403dcb9f03f2186c0178117174e132415f8b1f02f61c44370807a822f2e7c0b881f90c3627844924091822e113c07f8007174e000408e8b4f1442024416f86810d8226fc7b4409183e6001c00081f903ea2e7c5428005067e024405a8351174a00bc5d18b810a3a2c7a0f2c0070001069e07f861b135e079456881a70346044458f8b4f0cd205ea0f2c005010d060e0c18f1483c3060c29441a1830606820edc1830f5503a60c180e8839f060c64e41c9830607fa0e0c1830fa906f60c182d2835b060c1f9419f8306200a0c8c1830751063e0c18fb082db060c0b6418b8306227a0c0c1831f5505be0c1877682d3060c3cc416183063c820afc1831595031e0c180c682bb060c2fc41598306133a0abc1830c41053e0c18a3c8267060c7e2412f83061c4a096c183199d047e0c18f288237060c08d410f83063f1a085c1830c0904060c185ba81c3) (ReplayFast.packedGroup 6 0x2f32024c0031719011e0018bda808b000c4e04043800627a2020c003130900ee0018adc8073000c595403380062aea017c003152100ae0018b628053000c53f402780062c62012c0031035007e0018b488037000c4dd4019800629b2009c0031459004600180b31e4a0082007c0031786074442c801106a2000c0e88859001e279c5a3801317ee18bc85186810d82001c0008f691d0a120481c8003000a00841c28a9917b1004e00181d1168e21640088007082612ec0008c0d087217bc6178005025a008455c855b03de01da008c00303a22dec00789e7000e011c000400f801e12fc009801103a6135a009c4bf03aa135a008c003114a2cda007c7c90007000c00c85cf01fe00440078583030a15b427380f5003e1a1c7cf872b079d003e00880190b9e003c2c18184801f03fc00780030032007c30c80e48023000c07f81f10031003e0018019001e160c00883510085004600c80030696160c2e781850ada04ba001c0190026139c8a680110ae203fc08c8002802700640078a708023004424785830031004601282070c36003c00987110cf600444c0801b14f63e5c7c981110385006e1a880808023009410385cf003606ac008861b03ea0ec2012c01909ce009400280ff19da071c001402586a2004400c85eb0036173c19281df000a17b410889448037006c00c800f0b02317a00dc01909da15b40658197004e006c35b83690201006e06581970596009c04b801909da453401482c903e605ec388867b10ea006c008861b004a01ac05482ed032100a63e280fe804f00640658197097a15b48a684ed0bea1f341eb81e90712086c0f084d2804b186c0b58f9301710066007801901fe009c0148759004a05ec388867b0c360d442f68ad502a63e4c5a94029803200a2013c019001e009c62f4029801e317a013c019004a03fc0d184bb06aa16240138095040e1cbc5f040278b12001c0c7907d04ca0d3c04e8b368033001407f8019004e07cc24780250c3605ec388867b05be17b42f58698804f1db404a4019804a03fc01980ff0986173c209819707c20cb400c8e410305007e03880fe802300440028a7c80232acc007c61b001e009c017801b02f61c44370801100520252008c01f0b7203fc008800f087a00ac0d6802f0036000401385cf00720f7c1968ef48073007c07f8011007215dc007802b0be100e600890f901fd00ae21e843f0b6a00aa017c0ff003e10f421f85b5001e004401280bd005715c4044802a803f004400f83510072043401d802f02f61c4433d86e1004e010430f81d0808307e47cb85ed142900e601d802f01fe003c01c809502f61c44370801b1b4e0de485a81d103f217b4514403b81fe003c01c809509860724008403982f61c44370801b0052009a017c027003605ec38886e10ca500a60f98652804f17ac2f680ff001e00445668b8b0eb200a40138b4a8053004427b87590345009e00780bd012a1e340bd401f804a076c05e400f81fe00442d28007001e00a417e817b0e221a2c33d870f00220004017801f0072009c26f85ed066626da01cc0ff082617b4016402f807200bc00782fd002203fc2be84c1003605ec38886e1216a0de420b804f00ae13dc0908239039d00e601482fd02f61c44017810d1c6607e40078a1a805f0bf400d817b0e2200a400786e1007607e401c80ff01260044791802f0ff100ee17e801b02f61c4400786e11a9e035201cc379216a286a007c0110afa03fc26080dd0052003c17e817b0e2219ec3fc8f9303f229f2007c0ff0b9e0cb417e801b082600e419d800f0b020eba014c0290b06123a01cc083002100de2be81608053001c014402f93460a2c32e402980220bf400d817b0e221b840e890b506f202940f986f309be13840148355091e2cdc2c4807c805300442be84f703ae179c20b4011802213dc2e78184804f171427740118052204c83e802f0036186c01385ed00222a042b28acc805f13dc040402789ee1c440bd80808023009c37980ff000e104c2c3861b000200442e38439005e2b0c52f906901a100be013802f14ee2a2c1608212805f19ec2b281fb2142006c2968f93162900a601484bd004e0d3c05e817b0e22006c30d84f7031e06a2014c0bd02f61c4433d86e10036186c04a81f31a9e13fc2d482d703a213dc2c181a8804f009c1a585cf09ee04bc1a880250ad60612013c4f7034500860138065160a00844ef81111772072c18d800700023c5c1a88b74804f0194582802113be2ee40e5831b168600a46028131004e0d840d98bf080532c1401089df00ca2d0c18086810c9219fc37781111772072c0038145082600040c98c290b06161c07084a311f6309a013c1132122121c05740219122449c4098c28802f026417b401581fe2fe2009c17b0135002e84185d709361274240800b0c36009c01480ab002a035c03790bb0246016c03a87530026135c85880170312178c2cf8ca3016e0084456896712ee05d44be40158bb20bbc2eb80290b6e126c013835106aa127400587d321ba00bc29183950736055c07d84bd0276012c26b82771e76046c2f28067035e0052017c5d70bb24374177800b00521f4c0b1849b14ea02ac2db85b5004e1274002900b09ce141c09482b7005e04940d08126805f04ac07d80d3002a10341b589eb022a27ba014c5d70936127400580070052))) (q (q (ReplayFast.packedGroup 6 0xc2f7803b002e004a011c1d50ea1006e1f081e5000213ec02685ef014a006a00bc543011d00360048031001e0004015808d0045002630d858b009a003400b806900020b0403d81db03ca001c004811d004601fc001914d0502030404a81e500020cbc01a85f512ea3d22004c00105820c9400480238bde004a004c07b00fe000c00481bf00ed005e2b88007033e19dc037400d80020cbc02a856d09ce07942fa87cd0ad216340714001800200f402580390c36001c00b8033026e03e40fa800d008609d4336867d00ce0b7a006c1e5000e0adc00b80390c36003400783df005e163c04e8022805f0d4403d800701f204dc192801f044606fa00bc5ef007617bc01780170073001c03540178bde004c00b807b03ca186c00382b70b16003c05483df004744cc7684017829217bc1a880388003001c0228141001e000400b8351082601341a48007012200b40f28677087215ec00184df004617bc36e80388047007c02985cd1339005e00b8007004617bc0334023809a005c04d801a8003079400b800f000215ec001804b07be137c0038557012a1bd437c8437070a27dc35e86b1215605342ca807c8003005c1a8804d0692003c06f80490002008c34086f907be01342ab85a90441008e0268017000e0d441a480df0002003c0248095086e0f7c36080a91ed23a141bc83b70046001c854861b064a16442168eea8003001c03e80010101012600380470002013a022c0070ae200f40268349008a01bc06f40458ae2014201ec0070281008e0a68002803b008c0a780590ae60114011814f00b215cc00e8351003e17bc01c401d8826008c01e861b00ca007408a80488047001c1a88023009a104c038801f0a22104c00a804983ca421c248806480470d440268593082617bc04a80630072079400084d30c3612048434001897a0002010c0d9001d003601180588003013400082e1097e178c15f80610006016c010800f0092018c0b383df086e01cc03d84e50b1e003404e84fb064a374a039c4e30fd2427a030c0910002025421b84bf070a17bc0308063001e150486140218bde12fc0238043002a144409b807d00021d5421b814106a2007c14d837900420e1400140218bc6016c00790a900f6138c010406f80c2016c00184bf0bde0054037809280c3016c00184bf009212ec031816701e2004a02dc4bb00c2013403985e309ce12fc006801b00c6012402d8079015a22fc017407980f2162c0bb803900f607b40094073809a01842f18073028217bc03c858b003e05dc03d81ed01f101ce02685e309ce12fc25d800d015a17bc023804300e222fc0194061809a13ec00084bb097e018403985ef003501ce00084bb053a0252030c043053a005202cc01700ab001c0c2404b800e0242016c087005900fe00b856f002100f600b8007141900c62f7802e802f0d4402b80170826028c30d835300ca0cac0a18031007e00f4450403f800606ac70b8ee90702013c098804a807b021404583fd00c100c619584bf09ae3cdc40b88a10e3a056a00bc0a30c36053c0f284bf06a6000c00b8555000e0d2c09a84d3090202a419590b103aa2b8c229842d00f6024406186f50d361af401883790a5600f400a403186960ff404f8055050600fa00bc007014609840c3800f0b16005c1a882530132444c111861b06860ca402c8ecb1b020a840ee803100e633ca054c42b0139028e1a580a2814f0afc0db409d89420fc2000c4b30001023e30d82b0811b186c3824075898203f2028c3490ced01360038045826e00ae2f7803a8043172c1ad4007813a008400580050006160c007808d009a2a4c003802b0c360362003c0070002002c04680450826012c21c80211526013400280030b06003c26f80490ab60d440274045811a002c024800b000a000c046804d00422a4c0fd800b00a2013403680750095008606380070016008404680450d3e0134000808f005602963aa809b82220192010c0210cb5023600380010016001400185870b0601ec00783df08b61bd434d866481071734183407588b20192036c07500da104c04d8007012a003c046800107062014528809080db01d427b80070b06161c209809d0002003c03d806d0a5e281c36b8051009a201414f8481059e020a03ac0750b06026e27b8413000e162c04a800100f6444c1c18df30dce1b0401e8e8509020b3c3af4075801e026c2098007012a00041c18437011a0244032911500ea015c049408d882602541c180070002003c1ef89f7011a150424082cf0125026e00784f7000e161c209800100f614bc04d809d00da281c02681fb152502762c484bd0e4e065204dc58700f614bc0038001082613dc2bb835d018e023c0b08109019201b44e64097822a019204ac1670bde0052049c007000210dc09b851100fa010c62d829b02820d4400f4091808e17bc024408f83b200141a483530b12090c381402182de0762001c00300410076001801c811b000c04640898006078a043c0030a41019600180648107000c1ce40818006107a03ec003095901ee001819880ef000c0534075800620e2038c0030fe101be00188f080db000c488406b80061b2a034c00301ed019e001810480c7000c39f40618006217202fc003115101760018c0e80b7000c5ad405380062f12028c0031791013e0018b30809b000c572404b8006) (ReplayFast.packedGroup 4 0x1ec2e482c109ba079421c8fa6801b001c0068140801f004c007805500ae0002007c00d00ca186c2c5800f009a00040f2803700d204443aa80a7004a08e4013400f809a0d3c30d81e50022002400084c1000e003c0a040118c360064014804101121d52006c0110b16000400680090982001c209807b222617dc016861b0029004630d8001001a002426080070826004403d91130bee004c00ac3a522663bba009c009000e104c0164011800e00040088037030900461a98001001a17940008009067607942c7822909e2196c000400f8002037c0c08579001d003601f814e801301340048007001a0074016400d801a00240008007005a0b1c0368139000500360008057001a0794032861b000e050404a8843059d003e0108002801b0574008400988d2127c54c80018002001c0048047026e07940068413002a144404b8016801b0034003800900ba004c01981370002006c00780070012017c619401b80a6051c07c401786fe316a009c007001207940008137008e144400681db07c2003c00183df00263e5c5c3867e8027001c004800d03b6003c1f0800309be12fc02981e50872000409b82c1008e017c086802300ca020c00f86b300f6444c2e483812269003600480070a22079400081370086019c3aa4009801a0024000800f0036)) (q (ReplayFast.packedGroup 1 0xa003c0090826000c1c68579098201ac20c82b70141000e0048413000e003c03d8003074a00b2001c0070012104c016800d0006013400780072226) (ReplayFast.packedGroup 0 0xb0006002425d800500020e34803810b00e900160008007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24917 : (runProg 6 (evenMask 217) (s24917,get4 s24917 0) p24917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h36 h64 h76 h84 h90 h96 h104 h111 h112 h116 h123 h127
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u100 := (R u36 Z1818 36)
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
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s24917 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4339,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R (R Z5080 u84 84) u90 90),Z897,Z897⟩,⟨(R (R Z1945 u46 46) u54 54),Z5794,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3351,(R Z7213 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4643,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,(R Z5236 u96 96),Z1110,Z1110⟩,⟨Z2242,Z6744,Z2242,Z2242⟩,⟨Z3569,Z7516,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4789 u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1397,(R Z5395 u90 90),Z1397,Z1397⟩,⟨(R Z2584 u58 58),(R Z6866 u111 111),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3833,(R Z7806 u116 116),Z3833,Z3833⟩⟩,⟨⟨Z649,Z4931,Z649,Z649⟩,⟨(R u36 Z1724 36),(R Z5599 u96 96),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u119 Z2852 119),(R Z6999 u116 116),(R u119 Z2852 119),(R u119 Z2852 119)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4430 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R (R Z5118 u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1986 7),Z5854,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3413,(R Z7273 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z292,Z4714,Z292,Z292⟩,⟨(R u7 Z1141 7),Z5279,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,Z6773,Z2295,Z2295⟩,⟨Z3647,Z7567,Z3647,Z3647⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4827 u76 76) u96 96),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1414,(R Z5435 u96 96),Z1414,Z1414⟩,⟨(R u119 Z2651 119),Z6890,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3881⟩,⟨⟨Z683,(R Z4966 u96 96),Z683,Z683⟩,⟨(R u36 Z1767 36),(R Z5620 u96 96),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u57 Z2939 57),Z7061,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4459 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R Z5160 u84 84),Z989,Z989⟩,⟨(R u121 Z2119 121),Z6266,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3451,Z7346,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z322 71),(R Z4747 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R Z5325 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2391 126),Z6802,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3713,(R (R Z7630 u111 111) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R Z543 u76 76),(R Z4863 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u95 Z1484 95),Z5486,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u36 Z2678 36),Z6920,(R u36 Z2678 36),(R u36 Z2678 36)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5010,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u36 Z1825 36),(R Z5647 u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7093 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4559,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z5198 u90 90),Z1076,Z1076⟩,⟨Z2183,Z6717,Z2183,Z2183⟩,⟨Z3512,Z7468,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4766 u76 76) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R Z5365 u90 90),Z1341,Z1341⟩,⟨(R u57 Z2515 57),Z6829,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3776,(R Z7721 u116 116),Z3776,Z3776⟩⟩,⟨⟨Z572,(R Z4896 u76 76),Z572,Z572⟩,⟨(R u1 Z1672 1),Z5539,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u119 Z2748 119),Z6949,(R u119 Z2748 119),(R u119 Z2748 119)⟩,(R Z4043 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5047,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z5758,Z1893,Z1893⟩,⟨(R u126 Z3206 126),Z7152,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4371 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5085 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1957,Z5808,Z1957,Z1957⟩,⟨Z3357,Z7227,Z3357,Z3357⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4679,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R Z5241 u96 96),Z1115,Z1115⟩,⟨(R u36 Z2250 36),Z6751,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3589,(R Z7526 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4794 u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1401,(R Z5409 u90 90),Z1401,Z1401⟩,⟨Z2596,(R Z6872 u116 116),Z2596,Z2596⟩,⟨Z3840,(R Z7823 u104 104),Z3840,Z3840⟩⟩,⟨⟨Z653,(R Z4942 u90 90),Z653,Z653⟩,⟨Z1744,(R Z5604 u96 96),Z1744,Z1744⟩,⟨(R u127 (R u119 Z2859 119) 127),(R Z7020 u116 116),(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4435 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R (R Z5123 u84 84) u96 96),Z973,Z973⟩,⟨(R u71 Z2016 71),Z5860,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3425,(R (R Z7285 u104 104) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z296,Z4724,Z296,Z296⟩,⟨Z1197,Z5286,Z1197,Z1197⟩,⟨Z2339,Z6786,Z2339,Z2339⟩,⟨Z3670,(R Z7586 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4832 u76 76) u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5440 u96 96),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6895,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,(R Z3975 u76 76)⟩,⟨⟨Z699,Z4977,Z699,Z699⟩,⟨Z1805,(R Z5626 u96 96),Z1805,Z1805⟩,⟨(R u57 Z2946 57),Z7068,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4464 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5167 u84 84),Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z6542,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3456,(R Z7360 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1274 121),(R Z5337 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2423 u48 48),Z6810,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3733,Z7646,Z3733,Z3733⟩⟩,⟨⟨Z548,(R Z4868 u76 76),Z548,Z548⟩,⟨(R u126 Z1535 126),Z5506,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u36 Z2682 36),Z6926,(R u36 Z2682 36),(R u36 Z2682 36)⟩,(R Z4016 u76 76)⟩,⟨⟨Z758,Z5016,Z758,Z758⟩,⟨(R u36 Z1830 36),Z5715,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u57 Z3032 57),Z7112,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4242⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4579,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1088,(R Z5204 u90 90),Z1088,Z1088⟩,⟨Z2189,Z6724,Z2189,Z2189⟩,⟨Z3524,(R Z7477 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z365 71),(R Z4773 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u95 Z1368 95),(R Z5376 u90 90),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u121 Z2541 121),(R Z6834 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3783,(R Z7746 u116 116),Z3783,Z3783⟩⟩,⟨⟨Z618,(R (R Z4905 u84 84) u90 90),Z618,Z618⟩,⟨(R u65 Z1694 65),Z5548,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2770 u125 125),Z6960,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4055⟩,⟨⟨(R u65 Z851 65),Z5054,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z5765,Z1905,Z1905⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7158 u104 104),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4400,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5099 u84 84),Z935,Z935⟩,⟨(R Z1972 u104 104),Z5824,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3376,Z7250,Z3376,Z3376⟩⟩,⟨⟨Z268,Z4688,Z268,Z268⟩,⟨Z1123,(R Z5245 u96 96),Z1123,Z1123⟩,⟨(R u36 Z2257 36),Z6757,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3595,(R Z7544 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z452,(R (R Z4800 u76 76) u96 96),Z452,Z452⟩,⟨Z1406,(R Z5415 u90 90),Z1406,Z1406⟩,⟨(R Z2610 u116 116),(R Z6879 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3859,(R (R Z7830 u111 111) u116 116),Z3859,Z3859⟩⟩,⟨⟨(R Z673 u30 30),(R Z4948 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1757,(R Z5609 u96 96),Z1757,Z1757⟩,⟨(R u119 (R Z2874 u87 87) 119),Z7038,(R u119 (R Z2874 u87 87) 119),(R u119 (R Z2874 u87 87) 119)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4447 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z978,(R Z5142 u84 84),Z978,Z978⟩,⟨(R Z2054 u48 48),Z5990,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3433,Z7299,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z305 7),(R Z4737 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1207,Z5290,Z1207,Z1207⟩,⟨(R Z2346 u125 125),Z6793,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3677,(R Z7592 u104 104),Z3677,Z3677⟩⟩,⟨⟨Z503,(R (R Z4836 u76 76) u96 96),Z503,Z503⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5462,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2670,(R Z6899 u116 116),Z2670,Z2670⟩,(R Z3983 u76 76)⟩,⟨⟨Z704,(R Z4983 u96 96),Z704,Z704⟩,⟨(R Z1816 u100 100),(R Z5630 u96 96),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2952 121),Z7074,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4532,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1056,(R Z5178 u84 84),Z1056,Z1056⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6610 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3471,(R Z7378 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4757 u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R (R Z5343 u90 90) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2493 112),(R Z6815 u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3739,Z7691,Z3739,Z3739⟩⟩,⟨⟨Z552,(R Z4877 u76 76),Z552,Z552⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5513 u96 96),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u36 Z2686 36),Z6936,(R u36 Z2686 36),(R u36 Z2686 36)⟩,(R Z4028 u76 76)⟩,⟨⟨(R Z784 u48 48),Z5021,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R u36 Z1835 36),Z5738,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u64 Z3088 64),Z7129,(R u64 Z3088 64),(R u64 Z3088 64)⟩,Z4247⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4584,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5213,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2217,Z6732,Z2217,Z2217⟩,⟨Z3533,Z7491,Z3533,Z3533⟩⟩,⟨⟨Z387,(R Z4779 u76 76),Z387,Z387⟩,⟨(R u95 Z1373 95),(R Z5380 u90 90),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u121 Z2548 121),Z6844,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3801,(R Z7754 u104 104),Z3801,Z3801⟩⟩,⟨⟨Z631,(R Z4916 u84 84),Z631,Z631⟩,⟨(R u65 Z1701 65),Z5563,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2807 126),Z6975,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4067⟩,⟨⟨Z859,(R Z5064 u84 84),Z859,Z859⟩,⟨Z1921,Z5777,Z1921,Z1921⟩,⟨Z3317,Z7181,Z3317,Z3317⟩,(R Z4299 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4415,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z943,(R Z5110 u84 84),Z943,Z943⟩,⟨(R Z1976 u104 104),Z5830,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3385,Z7265,Z3385,Z3385⟩⟩,⟨⟨Z287,Z4704,Z287,Z287⟩,⟨Z1127,Z5273,Z1127,Z1127⟩,⟨Z2271,Z6764,Z2271,Z2271⟩,⟨Z3619,(R Z7555 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z461,(R Z4817 u76 76),Z461,Z461⟩,⟨Z1410,Z5429,Z1410,Z1410⟩,⟨Z2623,Z6886,Z2623,Z2623⟩,Z3864⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4955,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1761 u100 100),(R Z5614 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2897,Z7053,Z2897,Z2897⟩,(R (R Z4140 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4454 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R Z5152 u84 84),Z983,Z983⟩,⟨(R u57 Z2095 57),(R Z6022 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3443,Z7308,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z317 7),(R Z4742 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5308,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u126 Z2384 126),Z6798,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3707,(R Z7610 u116 116),Z3707,Z3707⟩⟩,⟨⟨Z531,(R Z4857 u76 76),Z531,Z531⟩,⟨(R u95 Z1474 95),Z5471,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R u36 Z2674 36),Z6905,(R u36 Z2674 36),(R u36 Z2674 36)⟩,(R (R Z3999 u76 76) u96 96)⟩,⟨⟨(R u7 Z716 7),(R Z4988 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1821 36),(R Z5641 u96 96),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u121 Z2963 121),Z7078,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4543,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u87 87),(R Z5185 u84 84),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2164,(R (R Z6682 u104 104) u116 116),Z2164,Z2164⟩,⟨Z3501,Z7416,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4762 u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5348 u90 90) u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),Z6822,(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,⟨Z3756,(R Z7710 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z560,(R Z4891 u76 76),Z560,Z560⟩,⟨Z1623,(R Z5518 u96 96),Z1623,Z1623⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6941 u104 104),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,(R Z4036 u76 76)⟩,⟨⟨Z811,Z5033,Z811,Z811⟩,⟨(R u36 Z1842 36),Z5748,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z7145,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩,(R (R Z4263 u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4614,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1105,Z5226,Z1105,Z1105⟩,⟨(R (R Z2236 u111 111) u123 123),Z6740,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3563,Z7502,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4784 u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1391 u123 123),(R Z5386 u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2563,(R Z6861 u116 116),Z2563,Z2563⟩,⟨Z3808,(R (R Z7766 u111 111) u116 116),Z3808,Z3808⟩⟩,⟨⟨Z641,(R Z4924 u96 96),Z641,Z641⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨(R u126 Z2815 126),(R Z6990 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4088⟩,⟨⟨Z879,(R (R Z5073 u84 84) u90 90),Z879,Z879⟩,⟨Z1925,Z5786,Z1925,Z1925⟩,⟨Z3326,(R Z7200 u116 116),Z3326,Z3326⟩,(R Z4306 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4358,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R (R Z5082 u84 84) u90 90),Z909,Z909⟩,⟨(R (R Z1948 u46 46) u54 54),Z5802,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3352,Z7217,Z3352,Z3352⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4644,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R Z5237 u96 96),Z1112,Z1112⟩,⟨(R u36 Z2244 36),(R Z6745 u111 111),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3570,(R Z7520 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4790 u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1398,(R Z5404 u90 90),Z1398,Z1398⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6867 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3835,(R (R Z7810 u104 104) u116 116),Z3835,Z3835⟩⟩,⟨⟨Z650,Z4933,Z650,Z650⟩,⟨(R u36 Z1726 36),(R Z5600 u96 96),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u127 (R u119 Z2853 119) 127),(R Z7014 u116 116),(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩,Z4111⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4431 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5119 u84 84) u96 96),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1990 7),Z5855,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3415,(R Z7275 u111 111),Z3415,Z3415⟩⟩,⟨⟨Z293,Z4715,Z293,Z293⟩,⟨Z1182,Z5280,Z1182,Z1182⟩,⟨Z2310,(R Z6776 u111 111),Z2310,Z2310⟩,⟨Z3653,Z7568,Z3653,Z3653⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4828 u76 76) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5437 u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u119 Z2652 119),Z6891,(R u119 Z2652 119),(R u119 Z2652 119)⟩,(R Z3895 u76 76)⟩,⟨⟨Z689,Z4969,Z689,Z689⟩,⟨(R u36 Z1771 36),(R Z5621 u96 96),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u57 Z2940 57),Z7062,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4460 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,(R Z5162 u84 84),Z990,Z990⟩,⟨(R u121 Z2121 121),Z6410,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3452,(R Z7351 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z324 71),(R Z4748 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1244 57),(R (R Z5327 u90 90) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2393 126),(R Z6804 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3715,Z7633,Z3715,Z3715⟩⟩,⟨⟨(R Z544 u76 76),(R Z4864 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u95 Z1485 95),Z5497,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2679,Z6922,Z2679,Z2679⟩,(R Z4011 u76 76)⟩,⟨⟨(R u71 Z742 71),Z5012,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1826 36),(R Z5648 u96 96),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u57 Z3020 57),Z7097,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4232⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5199 u90 90),Z1077,Z1077⟩,⟨Z2185,Z6718,Z2185,Z2185⟩,⟨Z3515,(R Z7469 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4768 u76 76) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u31 31),(R Z5369 u90 90),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u57 Z2518 57),Z6831,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3778,Z7741,Z3778,Z3778⟩⟩,⟨⟨Z599,(R Z4899 u76 76),Z599,Z599⟩,⟨Z1680,Z5540,Z1680,Z1680⟩,⟨(R u119 Z2757 119),Z6952,(R u119 Z2757 119),(R u119 Z2757 119)⟩,(R Z4044 u76 76)⟩,⟨⟨(R u65 Z845 65),Z5048,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z5759,Z1897,Z1897⟩,⟨(R u126 Z3207 126),(R Z7153 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4372 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z915 u90 90),(R (R Z5086 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1968,Z5809,Z1968,Z1968⟩,⟨Z3372,Z7232,Z3372,Z3372⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4680,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,(R Z5242 u96 96),Z1116,Z1116⟩,⟨(R u36 Z2251 36),Z6752,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3591,(R Z7529 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z436,(R (R Z4795 u76 76) u90 90),Z436,Z436⟩,⟨Z1403,(R Z5410 u90 90),Z1403,Z1403⟩,⟨Z2605,(R Z6874 u104 104),Z2605,Z2605⟩,⟨Z3841,(R (R Z7824 u104 104) u111 111),Z3841,Z3841⟩⟩,⟨⟨Z654,(R Z4944 u90 90),Z654,Z654⟩,⟨Z1746,(R Z5605 u96 96),Z1746,Z1746⟩,⟨(R u127 (R u119 Z2862 119) 127),(R Z7025 u116 116),(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4436 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z974,(R (R Z5124 u84 84) u96 96),Z974,Z974⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5864,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3427,(R (R Z7290 u111 111) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z297,(R (R Z4733 u76 76) u84 84),Z297,Z297⟩,⟨Z1200,Z5287,Z1200,Z1200⟩,⟨(R (R Z2342 u111 111) u125 125),Z6787,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3671,Z7589,Z3671,Z3671⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4833 u76 76) u96 96),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5441 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2667,(R Z6896 u104 104),Z2667,Z2667⟩,(R Z3976 u76 76)⟩,⟨⟨Z700,(R Z4980 u96 96),Z700,Z700⟩,⟨(R Z1813 u100 100),(R Z5627 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z2947 57),Z7069,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4179 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4518,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R Z5168 u84 84),Z1032,Z1032⟩,⟨(R u121 Z2128 121),(R Z6550 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3458,Z7370,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4753 u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z5338 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6811,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3735,(R Z7650 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z549,(R Z4871 u76 76),Z549,Z549⟩,⟨(R u126 Z1536 126),(R Z5510 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u36 Z2683 36),(R Z6927 u104 104),(R u36 Z2683 36),(R u36 Z2683 36)⟩,(R Z4018 u76 76)⟩,⟨⟨Z770,Z5017,Z770,Z770⟩,⟨(R u36 Z1831 36),Z5720,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u57 Z3033 57),(R Z7116 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4243⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4580,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1097 u30 30),(R Z5205 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2207,Z6725,Z2207,Z2207⟩,⟨Z3527,(R (R Z7481 u104 104) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z366 71),(R Z4774 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,(R Z5377 u90 90),Z1369,Z1369⟩,⟨(R u121 Z2542 121),(R Z6837 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3786,Z7748,Z3786,Z3786⟩⟩,⟨⟨Z620,(R (R Z4908 u84 84) u96 96),Z620,Z620⟩,⟨(R u65 Z1695 65),Z5549,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2800 126),Z6961,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5057 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,Z5766,Z1914,Z1914⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7161 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4403,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R Z5100 u84 84),Z938,Z938⟩,⟨(R Z1973 u104 104),Z5825,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3378,Z7251,Z3378,Z3378⟩⟩,⟨⟨Z269,Z4695,Z269,Z269⟩,⟨Z1124,Z5266,Z1124,Z1124⟩,⟨Z2258,Z6758,Z2258,Z2258⟩,⟨Z3596,(R Z7547 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z453,(R Z4811 u76 76),Z453,Z453⟩,⟨Z1407,(R Z5418 u96 96),Z1407,Z1407⟩,⟨Z2611,(R (R Z6881 u111 111) u116 116),Z2611,Z2611⟩,⟨Z3861,(R (R Z7840 u111 111) u116 116),Z3861,Z3861⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4949 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1758,(R Z5611 u96 96),Z1758,Z1758⟩,⟨Z2878,Z7043,Z2878,Z2878⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4448 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,(R Z5146 u84 84),Z979,Z979⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨Z3437,Z7300,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4738 u76 76) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1224,Z5298,Z1224,Z1224⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6794,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3679,Z7593,Z3679,Z3679⟩⟩,⟨⟨Z514,(R Z4849 u76 76),Z514,Z514⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5467,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2671,Z6901,Z2671,Z2671⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z4985 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1817,(R Z5638 u96 96),Z1817,Z1817⟩,⟨(R u121 Z2953 121),Z7075,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨Z87,Z4534,Z87,Z87⟩,⟨Z1058,(R Z5180 u84 84),Z1058,Z1058⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6622 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3472,Z7404,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4758 u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1282 u90 90),(R (R Z5344 u90 90) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R Z6816 u116 116),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,⟨Z3741,(R Z7695 u116 116),Z3741,Z3741⟩⟩,⟨⟨Z554,(R Z4878 u76 76),Z554,Z554⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5515 u96 96),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2688,Z6938,Z2688,Z2688⟩,(R Z4030 u76 76)⟩,⟨⟨(R u112 Z788 112),Z5027,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u36 Z1836 36),Z5741,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u64 Z3089 64),Z7131,(R u64 Z3089 64),(R u64 Z3089 64)⟩,Z4248⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4602,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5216,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2219,Z6733,Z2219,Z2219⟩,⟨Z3534,Z7494,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z389 1),(R Z4780 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1379 95),(R Z5382 u90 90),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u121 Z2551 121),(R Z6846 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3803,Z7755,Z3803,Z3803⟩⟩,⟨⟨Z632,(R Z4918 u84 84),Z632,Z632⟩,⟨(R u65 Z1703 65),Z5564,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),Z6976,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4071 u96 96)⟩,⟨⟨Z864,(R Z5065 u84 84),Z864,Z864⟩,⟨Z1922,Z5780,Z1922,Z1922⟩,⟨Z3318,Z7192,Z3318,Z3318⟩,(R Z4300 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4416,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R Z5111 u84 84),Z958,Z958⟩,⟨Z1977,Z5832,Z1977,Z1977⟩,⟨Z3386,(R Z7267 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z288,Z4710,Z288,Z288⟩,⟨Z1128,Z5274,Z1128,Z1128⟩,⟨(R u112 Z2274 112),Z6766,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3620,(R Z7557 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z462,(R Z4820 u76 76),Z462,Z462⟩,⟨Z1411,(R Z5432 u96 96),Z1411,Z1411⟩,⟨(R Z2634 u55 55),Z6887,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3866⟩,⟨⟨Z679,Z4956,Z679,Z679⟩,⟨(R Z1762 u100 100),(R Z5615 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u64 Z2898 64),Z7056,(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4455 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,(R Z5154 u84 84),Z984,Z984⟩,⟨(R u121 Z2112 121),Z6030,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3445,Z7314,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z318 71),(R Z4743 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z5310,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6799,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3708,Z7612,Z3708,Z3708⟩⟩,⟨⟨Z535,(R Z4859 u76 76),Z535,Z535⟩,⟨(R u95 Z1475 95),Z5479,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨Z2675,Z6906,Z2675,Z2675⟩,(R (R Z4000 u76 76) u96 96)⟩,⟨⟨(R u7 Z720 7),(R Z4989 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1822 36),(R Z5643 u96 96),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7080 u116 116),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,(R Z4204 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4547,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u87 87),(R Z5188 u84 84),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2166,Z6713,Z2166,Z2166⟩,⟨Z3503,Z7428,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4763 u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1312 u58 58),(R (R Z5349 u90 90) u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2507,Z6823,Z2507,Z2507⟩,⟨Z3757,Z7712,Z3757,Z3757⟩⟩,⟨⟨Z563,(R Z4892 u76 76),Z563,Z563⟩,⟨(R u64 Z1626 64),(R Z5519 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z6943 u111 111),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,(R Z4038 u76 76)⟩,⟨⟨(R u1 Z814 1),Z5034,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1844 36),Z5750,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R (R Z3120 u123 123) u128 128),(R Z7147 u104 104),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩,(R (R Z4264 u90 90) u96 96)⟩⟩,⟨⟨⟨Z194,Z4615,Z194,Z194⟩,⟨Z1107,Z5229,Z1107,Z1107⟩,⟨(R (R Z2238 u111 111) u123 123),Z6741,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3564,Z7506,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4785 u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,(R Z5391 u90 90),Z1394,Z1394⟩,⟨Z2576,Z6863,Z2576,Z2576⟩,⟨Z3809,Z7797,Z3809,Z3809⟩⟩,⟨⟨Z644,Z4926,Z644,Z644⟩,⟨(R u36 Z1714 36),Z5582,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u126 Z2816 126),Z6993,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4091⟩,⟨⟨Z882,(R (R Z5074 u84 84) u90 90),Z882,Z882⟩,⟨Z1928,Z5790,Z1928,Z1928⟩,⟨Z3328,Z7203,Z3328,Z3328⟩,(R Z4307 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4362,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5805,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3353,Z7220,Z3353,Z3353⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4675,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,(R Z5238 u96 96),Z1113,Z1113⟩,⟨Z2245,(R Z6746 u116 116),Z2245,Z2245⟩,⟨Z3572,Z7523,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4791 u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1399,(R Z5406 u90 90),Z1399,Z1399⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6869 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3837,(R (R Z7815 u111 111) u116 116),Z3837,Z3837⟩⟩,⟨⟨Z651,Z4935,Z651,Z651⟩,⟨Z1729,(R Z5602 u96 96),Z1729,Z1729⟩,⟨(R u119 Z2854 119),Z7016,(R u119 Z2854 119),(R u119 Z2854 119)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4432 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R (R Z5121 u84 84) u96 96),Z971,Z971⟩,⟨(R u7 Z1992 7),Z5857,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3422,(R Z7276 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z294,Z4716,Z294,Z294⟩,⟨Z1193,Z5282,Z1193,Z1193⟩,⟨(R (R Z2316 u46 46) u61 61),Z6780,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3656,Z7578,Z3656,Z3656⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4829 u76 76) u96 96),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5438 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2655,Z6893,Z2655,Z2655⟩,Z3955⟩,⟨⟨Z692,Z4971,Z692,Z692⟩,⟨(R u36 Z1773 36),(R Z5622 u96 96),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u57 Z2941 57),(R Z7063 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4462 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R Z5163 u84 84),Z992,Z992⟩,⟨(R u121 Z2123 121),Z6494,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3454,Z7356,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z326 71),(R Z4749 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1245 57),(R Z5331 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2394 126),Z6807,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3716,Z7636,Z3716,Z3716⟩⟩,⟨⟨Z545,(R Z4865 u76 76),Z545,Z545⟩,⟨(R u95 Z1487 95),Z5501,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u36 Z2680 36),Z6924,(R u36 Z2680 36),(R u36 Z2680 36)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5013,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u36 Z1827 36),(R Z5650 u96 96),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u57 Z3021 57),(R Z7105 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4235⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4571,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z5200 u90 90),Z1079,Z1079⟩,⟨Z2187,Z6719,Z2187,Z2187⟩,⟨Z3517,(R Z7471 u111 111),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z362 71),(R Z4770 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u31 31),(R Z5371 u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u121 Z2535 121),Z6832,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3780,Z7742,Z3780,Z3780⟩⟩,⟨⟨Z602,(R Z4901 u76 76),Z602,Z602⟩,⟨(R u65 Z1689 65),Z5543,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u119 Z2758 119),Z6953,(R u119 Z2758 119),(R u119 Z2758 119)⟩,(R Z4051 u84 84)⟩,⟨⟨(R u65 Z847 65),Z5049,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,Z5762,Z1899,Z1899⟩,⟨(R u126 Z3208 126),Z7154,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4383,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5089 u84 84) u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1969,Z5812,Z1969,Z1969⟩,⟨Z3373,Z7241,Z3373,Z3373⟩⟩,⟨⟨Z247,Z4683,Z247,Z247⟩,⟨Z1119,(R Z5243 u96 96),Z1119,Z1119⟩,⟨Z2252,Z6754,Z2252,Z2252⟩,⟨Z3593,Z7539,Z3593,Z3593⟩⟩,⟨⟨Z440,(R (R Z4796 u76 76) u90 90),Z440,Z440⟩,⟨Z1404,(R Z5412 u90 90),Z1404,Z1404⟩,⟨(R Z2607 u116 116),(R (R Z6875 u104 104) u111 111),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3854,(R (R Z7825 u104 104) u116 116),Z3854,Z3854⟩⟩,⟨⟨Z657,(R Z4946 u90 90),Z657,Z657⟩,⟨Z1755,(R Z5606 u96 96),Z1755,Z1755⟩,⟨(R u127 (R u119 Z2865 119) 127),(R (R Z7029 u104 104) u116 116),(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4439 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R (R Z5125 u84 84) u96 96),Z976,Z976⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5866,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z3428,Z7295,Z3428,Z3428⟩⟩,⟨⟨Z298,(R Z4734 u76 76),Z298,Z298⟩,⟨Z1203,Z5288,Z1203,Z1203⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6788 u104 104),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3674,Z7590,Z3674,Z3674⟩⟩,⟨⟨Z497,(R (R Z4834 u76 76) u96 96),Z497,Z497⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z5458,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2668,Z6897,Z2668,Z2668⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨Z702,(R Z4981 u96 96),Z702,Z702⟩,⟨(R Z1814 u100 100),(R Z5628 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7070,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4530,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R Z5169 u84 84),Z1044,Z1044⟩,⟨Z2131,(R Z6562 u116 116),Z2131,Z2131⟩,⟨Z3469,(R Z7375 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4754 u76 76) u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1277 121),(R (R Z5341 u90 90) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6812,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3737,(R Z7668 u104 104),Z3737,Z3737⟩⟩,⟨⟨Z550,(R Z4872 u76 76),Z550,Z550⟩,⟨(R u126 Z1546 126),(R Z5511 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2684,(R Z6929 u111 111),Z2684,Z2684⟩,(R Z4020 u76 76)⟩,⟨⟨Z779,Z5018,Z779,Z779⟩,⟨(R u36 Z1833 36),Z5723,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u57 Z3034 57),Z7118,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4244⟩⟩,⟨⟨⟨Z162,Z4582,Z162,Z162⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5206 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2210,(R Z6729 u116 116),Z2210,Z2210⟩,⟨Z3530,(R (R Z7486 u111 111) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z368 71),(R Z4775 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1370,(R Z5378 u90 90),Z1370,Z1370⟩,⟨(R u121 Z2544 121),Z6841,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3789,(R Z7749 u104 104),Z3789,Z3789⟩⟩,⟨⟨Z621,(R Z4911 u84 84),Z621,Z621⟩,⟨(R u65 Z1698 65),Z5556,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2803 126),(R Z6969 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R Z5060 u84 84) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z5775,Z1919,Z1919⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z7165 u104 104) u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R Z4296 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4411,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R Z5102 u84 84) u96 96),Z940,Z940⟩,⟨(R Z1974 u104 104),Z5826,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3382,Z7253,Z3382,Z3382⟩⟩,⟨⟨Z270,Z4699,Z270,Z270⟩,⟨Z1125,Z5269,Z1125,Z1125⟩,⟨(R u36 Z2262 36),(R Z6759 u104 104),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3613,Z7548,Z3613,Z3613⟩⟩,⟨⟨Z456,(R (R Z4813 u76 76) u96 96),Z456,Z456⟩,⟨Z1408,Z5426,Z1408,Z1408⟩,⟨(R Z2612 u116 116),Z6884,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3862,(R (R Z7844 u104 104) u116 116),Z3862,Z3862⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4950 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1759 u100 100),(R Z5612 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u64 Z2895 64),(R Z7048 u104 104),(R u64 Z2895 64),(R u64 Z2895 64)⟩,(R (R Z4138 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4451 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R Z5149 u84 84),Z980,Z980⟩,⟨(R u57 Z2086 57),Z6002,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3439,Z7301,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z314 7),(R Z4740 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5301,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u126 Z2380 126),Z6795,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3689,(R Z7594 u111 111),Z3689,Z3689⟩⟩,⟨⟨Z515,(R Z4850 u76 76),Z515,Z515⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5469,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u36 Z2672 36),Z6902,(R u36 Z2672 36),(R u36 Z2672 36)⟩,(R Z3995 u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z4986 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1819 36),(R Z5639 u96 96),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 Z2961 121),Z7076,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z88,Z4535,Z88,Z88⟩,⟨Z1067,(R Z5181 u84 84),Z1067,Z1067⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6634 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3488,(R Z7409 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4759 u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1290,(R (R Z5346 u90 90) u96 96),Z1290,Z1290⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6818,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3752,Z7705,Z3752,Z3752⟩⟩,⟨⟨Z557,(R Z4880 u76 76),Z557,Z557⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5516 u96 96),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2719,Z6939,Z2719,Z2719⟩,(R Z4032 u76 76)⟩,⟨⟨(R u112 Z799 112),Z5030,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u36 Z1837 36),Z5743,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z3095 u58 58),(R Z7134 u111 111),(R Z3095 u58 58),(R Z3095 u58 58)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4603,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5220,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2224,Z6735,Z2224,Z2224⟩,⟨Z3545,Z7495,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z392 1),(R Z4781 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1381,(R Z5384 u90 90),Z1381,Z1381⟩,⟨Z2556,Z6856,Z2556,Z2556⟩,⟨Z3805,(R Z7757 u116 116),Z3805,Z3805⟩⟩,⟨⟨Z635,(R Z4919 u84 84),Z635,Z635⟩,⟨(R u65 Z1704 65),Z5575,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2812 126),(R Z6977 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4083⟩,⟨⟨Z875,(R Z5070 u84 84),Z875,Z875⟩,⟨Z1923,Z5781,Z1923,Z1923⟩,⟨Z3319,Z7195,Z3319,Z3319⟩,(R Z4302 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4427 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5112 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1981 7),Z5833,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3388,(R Z7270 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z289,Z4711,Z289,Z289⟩,⟨(R u7 Z1132 7),Z5275,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u112 Z2280 112),Z6767,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3621,(R (R Z7559 u104 104) u116 116),Z3621,Z3621⟩⟩,⟨⟨Z473,(R Z4823 u76 76),Z473,Z473⟩,⟨Z1412,(R Z5433 u96 96),Z1412,Z1412⟩,⟨(R Z2635 u55 55),Z6888,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3868⟩,⟨⟨Z680,Z4962,Z680,Z680⟩,⟨(R Z1764 u100 100),(R Z5617 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u119 Z2908 119),Z7058,(R u119 Z2908 119),(R u119 Z2908 119)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4456 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R Z5155 u84 84),Z985,Z985⟩,⟨(R u121 Z2115 121),Z6054,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3446,Z7325,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z319 71),(R Z4745 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R (R Z5314 u90 90) u96 96),Z1235,Z1235⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6800,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3710,(R Z7613 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R Z540 u76 76),(R Z4860 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1476 95),Z5482,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u36 Z2676 36),Z6910,(R u36 Z2676 36),(R u36 Z2676 36)⟩,(R Z4006 u76 76)⟩,⟨⟨(R u7 Z723 7),Z5002,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1823 36),(R Z5644 u96 96),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7083,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4548,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1074,(R Z5190 u84 84),Z1074,Z1074⟩,⟨Z2173,Z6715,Z2173,Z2173⟩,⟨Z3505,(R Z7451 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4764 u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5350 u90 90) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2509 57),(R Z6826 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3763,(R Z7713 u104 104),Z3763,Z3763⟩⟩,⟨⟨Z569,(R Z4894 u76 76),Z569,Z569⟩,⟨(R (R Z1627 u30 30) u31 31),Z5532,(R (R Z1627 u30 30) u31 31),(R (R Z1627 u30 30) u31 31)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6944 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4039 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5043,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5753,Z1871,Z1871⟩,⟨(R u126 Z3204 126),Z7148,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4631,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5230,Z1108,Z1108⟩,⟨(R (R Z2240 u111 111) u123 123),Z6742,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3566,(R Z7510 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4786 u76 76) u90 90) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1395,(R Z5392 u90 90),Z1395,Z1395⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6864 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3823,(R Z7798 u104 104),Z3823,Z3823⟩⟩,⟨⟨Z646,Z4927,Z646,Z646⟩,⟨(R u36 Z1715 36),Z5584,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u126 Z2818 126),Z6995,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4100⟩,⟨⟨Z884,(R (R (R Z5075 u84 84) u90 90) u96 96),Z884,Z884⟩,⟨Z1931,Z5791,Z1931,Z1931⟩,⟨Z3337,Z7204,Z3337,Z3337⟩,(R Z4308 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4364,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5084 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1956,Z5807,Z1956,Z1956⟩,⟨Z3355,(R Z7225 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4676,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5239 u96 96),Z1114,Z1114⟩,⟨Z2246,Z6749,Z2246,Z2246⟩,⟨Z3579,Z7524,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4793 u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1400,(R Z5408 u90 90),Z1400,Z1400⟩,⟨Z2592,(R Z6871 u111 111),Z2592,Z2592⟩,⟨Z3839,(R Z7821 u116 116),Z3839,Z3839⟩⟩,⟨⟨Z652,(R (R Z4939 u90 90) u96 96),Z652,Z652⟩,⟨Z1743,(R Z5603 u96 96),Z1743,Z1743⟩,⟨(R u127 (R u119 Z2856 119) 127),(R Z7017 u104 104),(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4434 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,(R (R Z5122 u84 84) u96 96),Z972,Z972⟩,⟨(R u7 Z1995 7),Z5858,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3424,(R Z7281 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z295,Z4723,Z295,Z295⟩,⟨Z1195,Z5283,Z1195,Z1195⟩,⟨(R (R Z2320 u46 46) u61 61),Z6783,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3663,Z7581,Z3663,Z3663⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4830 u76 76) u96 96),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5439 u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u119 Z2658 119),Z6894,(R u119 Z2658 119),(R u119 Z2658 119)⟩,(R Z3974 u76 76)⟩,⟨⟨Z693,Z4976,Z693,Z693⟩,⟨Z1791,(R Z5623 u96 96),Z1791,Z1791⟩,⟨(R u57 Z2945 57),Z7064,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4463 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z996,(R Z5166 u84 84),Z996,Z996⟩,⟨(R u121 Z2125 121),Z6538,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3455,(R Z7357 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4751 u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R Z5335 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2412,Z6808,Z2412,Z2412⟩,⟨Z3718,(R Z7641 u116 116),Z3718,Z3718⟩⟩,⟨⟨Z547,(R Z4866 u76 76),Z547,Z547⟩,⟨(R Z1498 u125 125),Z5504,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2681,Z6925,Z2681,Z2681⟩,(R Z4014 u76 76)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5015,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u36 Z1828 36),Z5713,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u57 Z3022 57),Z7107,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4239⟩⟩,⟨⟨⟨Z141,Z4575,Z141,Z141⟩,⟨Z1082,(R Z5202 u90 90),Z1082,Z1082⟩,⟨Z2188,Z6720,Z2188,Z2188⟩,⟨Z3521,(R Z7472 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4771 u76 76) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1365,(R Z5374 u90 90),Z1365,Z1365⟩,⟨(R u121 Z2538 121),Z6833,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3782,(R Z7743 u104 104),Z3782,Z3782⟩⟩,⟨⟨Z609,(R Z4904 u84 84),Z609,Z609⟩,⟨(R u65 Z1692 65),Z5545,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u119 Z2761 119),(R Z6957 u116 116),(R u119 Z2761 119),(R u119 Z2761 119)⟩,(R Z4052 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5052,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z5764,Z1902,Z1902⟩,⟨(R u126 Z3209 126),(R Z7156 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4391,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R Z5094 u84 84),Z926,Z926⟩,⟨(R Z1971 u104 104),Z5814,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3375,(R Z7246 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z267,Z4687,Z267,Z267⟩,⟨Z1121,(R Z5244 u96 96),Z1121,Z1121⟩,⟨(R u36 Z2256 36),Z6756,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3594,(R Z7541 u104 104),Z3594,Z3594⟩⟩,⟨⟨Z446,(R (R Z4797 u76 76) u90 90),Z446,Z446⟩,⟨Z1405,(R Z5413 u90 90),Z1405,Z1405⟩,⟨(R Z2608 u116 116),(R (R Z6876 u104 104) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3858,(R Z7828 u116 116),Z3858,Z3858⟩⟩,⟨⟨Z663,(R Z4947 u90 90),Z663,Z663⟩,⟨Z1756,(R Z5608 u96 96),Z1756,Z1756⟩,⟨(R u127 (R u119 Z2868 119) 127),(R (R Z7034 u111 111) u116 116),(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4440 u96 96),Z35,Z35⟩,⟨Z977,(R Z5138 u84 84),Z977,Z977⟩,⟨(R u36 Z2042 36),Z5869,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3430,Z7297,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4735 u76 76) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1205,Z5289,Z1205,Z1205⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6791 u116 116),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3675,Z7591,Z3675,Z3675⟩⟩,⟨⟨Z500,(R (R Z4835 u76 76) u96 96),Z500,Z500⟩,⟨Z1447,Z5460,Z1447,Z1447⟩,⟨(R u36 Z2669 36),(R Z6898 u111 111),(R u36 Z2669 36),(R u36 Z2669 36)⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨Z703,(R Z4982 u96 96),Z703,Z703⟩,⟨(R Z1815 u100 100),(R Z5629 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2951 121),Z7072,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4531,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R Z5170 u84 84),Z1046,Z1046⟩,⟨Z2136,Z6602,Z2136,Z2136⟩,⟨Z3470,Z7377,Z3470,Z3470⟩⟩,⟨⟨Z334,(R (R (R Z4755 u76 76) u84 84) u96 96),Z334,Z334⟩,⟨(R u121 Z1279 121),(R (R Z5342 u90 90) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2427 u63 63),(R Z6813 u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3738,(R Z7676 u116 116),Z3738,Z3738⟩⟩,⟨⟨Z551,(R Z4874 u76 76),Z551,Z551⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5512 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u36 Z2685 36),Z6934,(R u36 Z2685 36),(R u36 Z2685 36)⟩,(R Z4027 u76 76)⟩,⟨⟨(R Z780 u48 48),Z5019,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u36 Z1834 36),Z5730,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z3071,(R Z7126 u116 116),Z3071,Z3071⟩,Z4246⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4583,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1099 u54 54),(R Z5209 u96 96),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2213,Z6731,Z2213,Z2213⟩,⟨Z3531,Z7490,Z3531,Z3531⟩⟩,⟨⟨(R Z386 u104 104),(R Z4778 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u95 Z1372 95),(R Z5379 u90 90),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u121 Z2547 121),(R Z6843 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3799,(R Z7752 u116 116),Z3799,Z3799⟩⟩,⟨⟨Z625,(R Z4913 u84 84),Z625,Z625⟩,⟨(R u65 Z1700 65),Z5560,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2806 126),Z6974,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4063⟩,⟨⟨(R u65 Z856 65),(R Z5063 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,Z5776,Z1920,Z1920⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z7170 u111 111) u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩,(R Z4298 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R Z5107 u84 84),Z942,Z942⟩,⟨Z1975,Z5828,Z1975,Z1975⟩,⟨Z3384,(R Z7255 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z285,Z4703,Z285,Z285⟩,⟨Z1126,Z5271,Z1126,Z1126⟩,⟨(R u112 Z2269 112),(R Z6762 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3615,(R Z7550 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z459,(R Z4816 u76 76),Z459,Z459⟩,⟨Z1409,Z5428,Z1409,Z1409⟩,⟨Z2613,Z6885,Z2613,Z2613⟩,Z3863⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4953 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1760 u100 100),(R Z5613 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u64 Z2896 64),(R Z7051 u116 116),(R u64 Z2896 64),(R u64 Z2896 64)⟩,(R (R Z4139 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4452 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5151 u84 84),Z982,Z982⟩,⟨(R u57 Z2089 57),(R Z6010 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3441,(R Z7302 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z316 7),(R Z4741 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z5305,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u126 Z2382 126),Z6796,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3696,(R Z7595 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z519,(R Z4854 u76 76),Z519,Z519⟩,⟨(R (R Z1472 u30 30) u61 61),Z5470,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2673,Z6903,Z2673,Z2673⟩,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨(R u7 Z714 7),(R Z4987 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1820 36),(R Z5640 u96 96),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2962 121),(R Z7077 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4202 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4539,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u87 87),(R Z5184 u84 84),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6646 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3498,Z7413,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4760 u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5347 u90 90) u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),Z6819,(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,⟨Z3754,(R Z7707 u104 104),Z3754,Z3754⟩⟩,⟨⟨Z558,(R Z4881 u76 76),Z558,Z558⟩,⟨(R (R u95 (R Z1600 u87 87) 95) u96 96),(R Z5517 u96 96),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R u95 (R Z1600 u87 87) 95) u96 96)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6940,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,(R Z4035 u76 76)⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5032,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u36 Z1838 36),Z5745,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z7135 u116 116),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩,(R (R Z4262 u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4610,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1103,(R Z5222 u96 96),Z1103,Z1103⟩,⟨Z2230,Z6738,Z2230,Z2230⟩,⟨Z3547,(R Z7499 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z398 1),(R Z4782 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1384 95),(R Z5385 u90 90),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2560,(R Z6858 u104 104),Z2560,Z2560⟩,⟨Z3806,(R (R Z7761 u104 104) u116 116),Z3806,Z3806⟩⟩,⟨⟨Z638,(R Z4921 u90 90),Z638,Z638⟩,⟨Z1706,Z5578,Z1706,Z1706⟩,⟨(R u126 Z2813 126),(R Z6980 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4084⟩,⟨⟨Z877,(R Z5071 u84 84),Z877,Z877⟩,⟨Z1924,Z5784,Z1924,Z1924⟩,⟨Z3321,(R Z7197 u104 104),Z3321,Z3321⟩,(R Z4303 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4428 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5117 u84 84) u96 96),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1984 7),Z5835,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3390,Z7272,Z3390,Z3390⟩⟩,⟨⟨Z290,Z4712,Z290,Z290⟩,⟨(R u7 Z1135 7),Z5277,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6772,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3644,(R (R Z7564 u111 111) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z484,(R Z4824 u76 76),Z484,Z484⟩,⟨Z1413,(R Z5434 u96 96),Z1413,Z1413⟩,⟨Z2637,Z6889,Z2637,Z2637⟩,Z3875⟩,⟨⟨Z681,Z4964,Z681,Z681⟩,⟨Z1765,(R Z5619 u96 96),Z1765,Z1765⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7060,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4458 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,(R Z5157 u84 84),Z986,Z986⟩,⟨(R u121 Z2117 121),Z6130,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3449,Z7337,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z320 71),(R Z4746 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R Z5318 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6801 u104 104),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3712,(R Z7616 u116 116),Z3712,Z3712⟩⟩,⟨⟨(R Z541 u76 76),(R Z4862 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1481,Z5485,Z1481,Z1481⟩,⟨Z2677,(R Z6915 u116 116),Z2677,Z2677⟩,(R Z4008 u76 76)⟩,⟨⟨(R u71 Z733 71),Z5008,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1824 36),(R Z5645 u96 96),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7084,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4215⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4555,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u87 87),(R (R Z5195 u90 90) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2177,Z6716,Z2177,Z2177⟩,⟨Z3509,(R Z7466 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4765 u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5363 u90 90),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2512 57),(R Z6827 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3775,(R Z7716 u116 116),Z3775,Z3775⟩⟩,⟨⟨Z571,(R Z4895 u76 76),Z571,Z571⟩,⟨Z1659,Z5533,Z1659,Z1659⟩,⟨(R (R Z2745 u55 55) u61 61),Z6947,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5045,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z5756,Z1879,Z1879⟩,⟨(R u126 Z3205 126),(R Z7150 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4639,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,Z5233,Z1109,Z1109⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z6743 u104 104),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3568,Z7512,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4788 u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1396,(R Z5394 u90 90),Z1396,Z1396⟩,⟨(R (R Z2582 u54 54) u58 58),Z6865,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3830,(R Z7801 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z647,Z4929,Z647,Z647⟩,⟨(R u36 Z1723 36),(R Z5598 u96 96),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2821,(R Z6996 u104 104),Z2821,Z2821⟩,Z4103⟩,⟨⟨Z887,(R (R Z5078 u84 84) u90 90),Z887,Z887⟩,⟨Z1937,Z5793,Z1937,Z1937⟩,⟨Z3339,Z7208,Z3339,Z3339⟩,(R Z4318 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24917 ok24917)
