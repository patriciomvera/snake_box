import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s22852 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100059853537324) (lf 155653) (lf 155653)) (node (lf 1351106279510458380) (lf 828750301493461000) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 9371954918371161129118) (lf 15973417070) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3457387)) (node (node (lf 1155085) (lf 119860459126838) (lf 1155085) (lf 1155085)) (node (lf 828762948696850582) (lf 90169349013516) (lf 828762948696850582) (lf 828762948696850582)) (lf 66528037642343) (lf 128652189450284)) (node (node (lf 14295408773) (lf 1144050653250650170) (lf 14295408773) (lf 14295408773)) (node (lf 98531217785703672605851654) (lf 6493992586751244533782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129454063665) (lf 119856968450072)) (node (node (lf 12819112095) (lf 131956026736752) (lf 12819112095) (lf 12819112095)) (node (lf 132506252353743) (lf 104464611000356) (lf 132506252353743) (lf 132506252353743)) (lf 3293453) (lf 1785920))) (node (node (node (lf 1335435) (lf 131948912050220) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 12349145096) (lf 16040452267) (lf 16040452267)) (node (lf 15772459235) (lf 108864805060676) (lf 15772459235) (lf 15772459235)) (lf 3506553)) (node (node (lf 1433739) (lf 8855473083357955145782) (lf 1433739) (lf 1433739)) (node (lf 35738356211759) (lf 127552744914956) (lf 35738356211759) (lf 35738356211759)) (lf 136355549880548) (lf 14630838336)) (node (node (lf 7896026202252887867526) (lf 1080981565829988416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 44535120437257) (lf 6125039693076896153626) (lf 44535120437257) (lf 44535120437257)) (lf 1666396739890462770) (lf 123159933288472)) (node (node (lf 123156108083344) (lf 1144040763417411686) (lf 123156108083344) (lf 123156108083344)) (node (lf 14295916691) (lf 114360350015526) (lf 14295916691) (lf 14295916691)) (lf 3227941) (lf 16107044936))) (node (node (node (lf 10000375941) (lf 128657491050540) (lf 10000375941) (lf 10000375941)) (node (lf 3959873587) (lf 114358336749576) (lf 3959873587) (lf 3959873587)) (lf 128108474179749) (lf 819738704393715736)) (node (node (lf 5436088337) (lf 14630322234) (lf 5436088337) (lf 5436088337)) (node (lf 175926222913568) (lf 6493974571253223391252) (lf 175926222913568) (lf 175926222913568)) (lf 62129856929895) (lf 1144042956669141003)) (node (node (lf 88520954912905) (lf 14228750408) (lf 88520954912905) (lf 88520954912905)) (node (lf 8634004080183119200394) (lf 91270202834976) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 206716307161192) (lf 16107044908)) (node (node (lf 10773348923200854310916) (lf 131956429504624) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 122609976631447) (lf 12349472816) (lf 122609976631447) (lf 122609976631447)) (lf 3359035) (lf 16644735096))) (node (node (node (lf 1122313) (lf 116560446881846) (lf 1122313) (lf 1122313)) (node (lf 101167016476820) (lf 6272586616372495335436) (lf 101167016476820) (lf 101167016476820)) (lf 131407277777095) (lf 1138760)) (node (node (lf 12013707411) (lf 139652204838970) (lf 12013707411) (lf 12013707411)) (node (lf 125907840311491) (lf 1044936278552674324) (lf 125907840311491) (lf 125907840311491)) (lf 140203773485287) (lf 131951596797976)) (node (node (lf 2214813717) (lf 1117021358502264904) (lf 2214813717) (lf 2214813717)) (node (lf 6375989319) (lf 8560181050895361425440) (lf 6375989319) (lf 6375989319)) (lf 17114579134) (lf 139650191573046)) (node (node (lf 1400875) (lf 6272523563778688778248) (lf 1400875) (lf 1400875)) (node (lf 1826911) (lf 999903583229689918) (lf 1826911) (lf 1826911)) (lf 3293511) (lf 17047486590)))) (node (node (node (node (lf 286739) (lf 1144014369366392876) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 8560009900915381501960) (lf 3154468903) (lf 3154468903)) (node (lf 15101313232) (lf 8560172060188781084734) (lf 15101313232) (lf 15101313232)) (lf 3408241)) (node (node (lf 918813498284261508) (lf 1144030865799495734) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16711622839) (lf 8560054939110678544396) (lf 16711622839) (lf 16711622839)) (lf 62129454227529) (lf 119858982379574)) (node (node (lf 47832447049751) (lf 136347495497792) (lf 47832447049751) (lf 47832447049751)) (node (lf 963883583311200390) (lf 96767089967126) (lf 963883583311200390) (lf 963883583311200390)) (lf 132507192074449) (lf 1143997876692008984)) (node (node (lf 14966579355) (lf 1080981572541087830) (lf 14966579355) (lf 14966579355)) (node (lf 132506252353681) (lf 127554355527716) (lf 132506252353681) (lf 132506252353681)) (lf 3260687) (lf 15704342592))) (node (node (node (lf 1597603) (lf 136347495497772) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715651750) (lf 7674701293364533772296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15504007363) (lf 127556503011396) (lf 15504007363) (lf 15504007363)) (lf 3416479)) (node (node (lf 1695879) (lf 9372062982216054931510) (lf 1695879) (lf 1695879)) (node (lf 69823216705591) (lf 828744804740546580) (lf 69823216705591) (lf 69823216705591)) (lf 1630363545429098538) (lf 13691347016)) (node (node (lf 18143619768341) (lf 131956025983040) (lf 18143619768341) (lf 18143619768341)) (node (lf 1663051) (lf 7231844337501482516506) (lf 1663051) (lf 1663051)) (lf 15168323762) (lf 9372062965723380514840)) (node (node (lf 11208532131) (lf 1117024663211278448) (lf 11208532131) (lf 11208532131)) (node (lf 14698569923) (lf 7010555475006696325162) (lf 14698569923) (lf 14698569923)) (lf 3260711) (lf 1835212))) (node (node (node (lf 13221666949) (lf 1117019159478976556) (lf 13221666949) (lf 13221666949)) (node (lf 12282388643) (lf 130851011411976) (lf 12282388643) (lf 12282388643)) (lf 125909249589412) (lf 963853892201398296)) (node (node (lf 11879456909) (lf 131948912115770) (lf 11879456909) (lf 11879456909)) (node (lf 13624713411) (lf 7305631310497920057364) (lf 13624713411) (lf 13624713411)) (lf 61030076833871) (lf 100065759117336)) (node (node (lf 720660063086346376) (lf 126458065109064) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 114912724082885) (lf 882806692772347936) (lf 114912724082885) (lf 114912724082885)) (lf 2040040) (lf 12214337590)) (node (node (lf 125355399856260) (lf 1080989269525135460) (lf 125355399856260) (lf 125355399856260)) (node (lf 122060220809366) (lf 107763951239216) (lf 122060220809366) (lf 122060220809366)) (lf 3350935) (lf 136353804124246))) (node (node (node (lf 684626317392527492) (lf 1035927976698970166) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11437512784544503578646) (lf 7305604284502109274124) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131407143526567) (lf 1785867)) (node (node (lf 14161207443) (lf 1117010363385823290) (lf 14161207443) (lf 14161207443)) (node (lf 125907840311429) (lf 107762072190996) (lf 125907840311429) (lf 125907840311429)) (lf 140203773452495) (lf 119856968335384)) (node (node (lf 2214764557) (lf 1144050653250650184) (lf 2214764557) (lf 2214764557)) (node (lf 14027448519) (lf 8560226086891635212320) (lf 14027448519) (lf 14027448519)) (lf 3195139) (lf 1736762)) (node (node (lf 90068884532267569981440010) (lf 5903624711100845686792) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140202833862875) (lf 13154844740) (lf 140202833862875) (lf 140202833862875)) (lf 3342687) (lf 139653278580836)))) (node (node (node (node (lf 1138821) (lf 117653516009516) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 91268592222216) (lf 7449468967) (lf 7449468967)) (node (lf 15101198496) (lf 8781541996272953114686) (lf 15101198496) (lf 15101198496)) (lf 3359091)) (node (node (lf 647179) (lf 9371909859828724056118) (lf 647179) (lf 647179)) (node (lf 34638576050203) (lf 855785093665898508) (lf 34638576050203) (lf 34638576050203)) (lf 136904835916005) (lf 14630838330)) (node (node (lf 84023517546408279781031942) (lf 14631403584) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8486466157489704943750) (lf 104463671476246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507124957392) (lf 1143997876692058136)) (node (node (lf 1318945) (lf 136354073313400) (lf 1318945) (lf 1318945)) (node (lf 1080987069898670224) (lf 891813892429758502) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3211543) (lf 1671240))) (node (node (node (lf 2483134469) (lf 126458065109036) (lf 2483134469) (lf 2483134469)) (node (lf 11215908654132681342992) (lf 7305793433487435923464) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8634112179769926238370) (lf 127556905664586) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3441023)) (node (node (lf 7600842271574581133446) (lf 14630256698) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 139650796011694) (lf 6272586620770541846548) (lf 139650796011694) (lf 139650796011694)) (lf 131407411962027) (lf 15034056843)) (node (node (lf 1261025489527685140) (lf 136354475212864) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 129206509478091) (lf 8560054946807259938842) (lf 129206509478091) (lf 129206509478091)) (lf 8121147447) (lf 589868)) (node (node (lf 11476983971) (lf 1080983771698561110) (lf 11476983971) (lf 11476983971)) (node (lf 14295908548) (lf 1044936280029069354) (lf 14295908548) (lf 14295908548)) (lf 3244331) (lf 16107798640))) (node (node (node (lf 73735) (lf 116560446832694) (lf 73735) (lf 73735)) (node (lf 12416606357) (lf 7305577262904345001996) (lf 12416606357) (lf 12416606357)) (lf 61029942616103) (lf 12214255627)) (node (node (lf 14026940553) (lf 15034056762) (lf 14026940553) (lf 14026940553)) (node (lf 14161600707) (lf 6272631656766815633428) (lf 14161600707) (lf 14161600707)) (lf 140203907735787) (lf 13691453464)) (node (node (lf 828750302635262088) (lf 139652204838984) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 114362968260804) (lf 7305766425083811184672) (lf 114362968260804) (lf 114362968260804)) (lf 2089087) (lf 117659958689846)) (node (node (lf 100617059360931) (lf 9372063008604333998182) (lf 100617059360931) (lf 100617059360931)) (node (lf 122610245066955) (lf 122057602613296) (lf 122610245066955) (lf 122610245066955)) (lf 3473729) (lf 16107913328))) (node (node (node (lf 106507) (lf 116560446947382) (lf 106507) (lf 106507)) (node (lf 105015777091735) (lf 828750301761896460) (lf 105015777091735) (lf 105015777091735)) (lf 1071984270166999206) (lf 15704612970)) (node (node (lf 1220629) (lf 139652607492154) (lf 1220629) (lf 1220629)) (node (lf 1026932878448541828) (lf 122055723565076) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8855513644349823500462) (lf 1143997876691894296)) (node (node (lf 2214846487) (lf 126458065944678) (lf 2214846487) (lf 2214846487)) (node (lf 14966972619) (lf 130852622024736) (lf 14966972619) (lf 14966972619)) (lf 3514795) (lf 15704342586)) (node (node (lf 128654538793098) (lf 8559955857719852957704) (lf 128654538793098) (lf 128654538793098)) (node (lf 140202833862863) (lf 1044943977549987910) (lf 140202833862863) (lf 140202833862863)) (lf 3457381) (lf 139653412798566)))) (node (node (node (node (lf 1204359) (lf 139646432919596) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 855785093397463048) (lf 12819243183) (lf 12819243183)) (node (lf 6778806339) (lf 127556100358206) (lf 6778806339) (lf 6778806339)) (lf 3408249)) (node (node (lf 1302673) (lf 1144034164334379062) (lf 1302673) (lf 1302673)) (node (lf 1414162721943142426) (lf 104463000387596) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1117024664621465828) (lf 128649974464523)) (node (node (lf 118209782145171) (lf 125358553464896) (lf 118209782145171) (lf 118209782145171)) (node (lf 57729796874311) (lf 114359276273686) (lf 57729796874311) (lf 57729796874311)) (lf 132506722107568) (lf 1116976278525247512)) (node (node (lf 88521290481808) (lf 136354475966584) (lf 88521290481808) (lf 88521290481808)) (node (lf 5839151123) (lf 104464745218086) (lf 5839151123) (lf 5839151123)) (lf 3326231) (lf 1835080))) (node (node (node (lf 9463472261) (lf 119861129429036) (lf 9463472261) (lf 9463472261)) (node (lf 131953275027600) (lf 7674737322161552801800) (lf 131953275027600) (lf 131953275027600)) (node (lf 1603338648727093284) (lf 127558247841886) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 10201653272)) (node (node (lf 3288473613) (lf 131948912050234) (lf 3288473613) (lf 3288473613)) (node (lf 1144019320927797406) (lf 7305604288900155785236) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 130857655943338) (lf 128657491288170)) (node (node (lf 101715094462613) (lf 1080990361923141696) (lf 101715094462613) (lf 101715094462613)) (node (lf 129206509461699) (lf 104463939911706) (lf 129206509461699) (lf 129206509461699)) (lf 7986798679) (lf 1785900)) (node (node (lf 15235113123) (lf 9150639020528540401750) (lf 15235113123) (lf 15235113123)) (node (lf 14295793812) (lf 130853293113386) (lf 14295793812) (lf 14295793812)) (lf 3211569) (lf 1835220))) (node (node (node (lf 1122439) (lf 1035927976698921014) (lf 1122439) (lf 1122439)) (node (lf 1515685) (lf 6272568601973985820684) (lf 1515685) (lf 1515685)) (lf 108203214782563847118798886) (lf 524295)) (node (node (lf 1543675923) (lf 15034122298) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 7305703368091958116372) (lf 1613893) (lf 1613893)) (lf 132507192058063) (lf 15033630744)) (node (node (lf 981871590588432522) (lf 1080990361923141704) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5436465223) (lf 107762877497376) (lf 5436465223) (lf 5436465223)) (lf 1720444884563509310) (lf 126456051843126)) (node (node (lf 1035923583015338118) (lf 5460866824533992112136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122060489244874) (lf 882809992917844030) (lf 122060489244874) (lf 122060489244874)) (lf 3178821) (lf 15436873830))) (node (node (node (lf 1155211) (lf 1080963973643829302) (lf 1155211) (lf 1155211)) (node (lf 100617327796375) (lf 7674566187574735667212) (lf 100617327796375) (lf 100617327796375)) (lf 1908841) (lf 17046683659)) (node (node (lf 14295408787) (lf 1080989262411497530) (lf 14295408787) (lf 14295408787)) (node (lf 47834058006599) (lf 828750302432985110) (lf 47834058006599) (lf 47834058006599)) (lf 1974385) (lf 9371765728147973521432)) (node (node (lf 4228112407) (lf 139652205478014) (lf 4228112407) (lf 4228112407)) (node (lf 16040845519) (lf 7010555471708161441828) (lf 16040845519) (lf 16040845519)) (lf 3293449) (lf 589888)) (node (node (lf 26941055131661) (lf 8559964864919107715080) (lf 26941055131661) (lf 26941055131661)) (node (lf 140202699612319) (lf 13960151120) (lf 140202699612319) (lf 140202699612319)) (lf 3457383) (lf 136355548954736))))) (node (node (node (node (node (lf 286725) (lf 119858981683244) (lf 286725) (lf 286725)) (node (lf 3288719403) (lf 7305631303900850290696) (lf 3288719403) (lf 3288719403)) (node (lf 9371954918370892693662) (lf 1071984267011932264) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3285391)) (node (node (lf 9887652990688889487364) (lf 119860995997750) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855785096552431766) (lf 8560027917512914272268) (lf 855785096552431766) (lf 855785096552431766)) (lf 62129454243913) (lf 136348770959404)) (node (node (lf 954846693886673028) (lf 14227669056) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 98531217821735768226848774) (lf 90170020102166) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1657386792662138960) (lf 1026904284635545624)) (node (node (lf 14966595743) (lf 136354073247864) (lf 14966595743) (lf 14966595743)) (node (lf 132506252353741) (lf 8560145024297365651492) (lf 132506252353741) (lf 132506252353741)) (lf 3162383) (lf 1835072))) (node (node (node (lf 1597579) (lf 136347495432236) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 1044936277747367944) (lf 12819226791) (lf 12819226791)) (node (lf 15369789635) (lf 8560181070686570725444) (lf 15369789635) (lf 15369789635)) (lf 3539321)) (node (node (lf 1695883) (lf 9371981917422762115126) (lf 1695883) (lf 1695883)) (node (lf 35738356211743) (lf 130851279847436) (lf 35738356211743) (lf 35738356211743)) (lf 1925227) (lf 14630871104)) (node (node (lf 7896026205551489900678) (lf 1117010363385823296) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 57729259970569) (lf 6272613645666841002010) (lf 57729259970569) (lf 57729259970569)) (lf 1859795) (lf 1026943870544150552)) (node (node (lf 2617548835) (lf 1080992567657365610) (lf 2617548835) (lf 2617548835)) (node (lf 14698602707) (lf 122056931524646) (lf 14698602707) (lf 14698602707)) (lf 3162407) (lf 16643981384))) (node (node (node (lf 11074117765) (lf 125359358771244) (lf 11074117765) (lf 11074117765)) (node (lf 1499315) (lf 8560226073697495678984) (lf 1499315) (lf 1499315)) (lf 127558718603460) (lf 83572212318232)) (node (node (lf 5436219409) (lf 15032975418) (lf 5436219409) (lf 5436219409)) (node (lf 4765294659) (lf 828750302298767380) (lf 4765294659) (lf 4765294659)) (lf 69826572574827) (lf 1144046255204073483)) (node (node (lf 101715094446217) (lf 136353133035592) (lf 101715094446217) (lf 101715094446217)) (node (lf 8634058124478226456714) (lf 93469226123296) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 206716307161192) (lf 16643981356)) (node (node (lf 1315106069256880132) (lf 136354476015736) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 118211661586583) (lf 1044936280431722544) (lf 118211661586583) (lf 118211661586583)) (lf 3391803) (lf 17047388286))) (node (node (node (lf 9739988966106397196292) (lf 119858981765174) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1499191) (lf 828747003226963980) (lf 1499191) (lf 1499191)) (lf 131407277777063) (lf 1736715)) (node (node (lf 14161191059) (lf 119861129429050) (lf 14161191059) (lf 14161191059)) (node (lf 125908377182403) (lf 104463537258516) (lf 125908377182403) (lf 125908377182403)) (lf 131407411994799) (lf 136349643374616)) (node (node (lf 2214813709) (lf 1144042956669141064) (lf 2214813709) (lf 2214813709)) (node (lf 7449731143) (lf 8781541979780278698016) (lf 7449731143) (lf 7449731143)) (lf 140203706269886) (lf 524346)) (node (node (lf 58827831877675) (lf 6493884492663606050824) (lf 58827831877675) (lf 58827831877675)) (node (lf 1576312102153994270) (lf 1044939579503476798) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3490121) (lf 126459138850916)))) (node (node (node (node (lf 548899) (lf 4295442476) (lf 548899) (lf 548899)) (node (lf 4228243499) (lf 6272631650169745866760) (lf 4228243499) (lf 4228243499)) (node (lf 15101313184) (lf 7674737351848366751806) (lf 15101313184) (lf 15101313184)) (lf 3457393)) (node (node (lf 112159850864778) (lf 981902378725457974) (lf 112159850864778) (lf 112159850864778)) (node (lf 136901614297241) (lf 7010555458514021908492) (lf 136901614297241) (lf 136901614297241)) (lf 66527500738633) (lf 1080963973643681803)) (node (node (lf 84022336846697872777953286) (lf 139646433034304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1035941177349128326) (lf 855785094336987158) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507192074417) (lf 83567716073496)) (node (node (lf 12819095703) (lf 15034171604) (lf 12819095703) (lf 12819095703)) (node (lf 1080987069898670284) (lf 130852890460196) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3293455) (lf 16107044928))) (node (node (node (lf 7158066364012550996100) (lf 14631403564) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 104462731952136) (lf 1450033) (lf 1450033)) (node (lf 15504007331) (lf 114362497499206) (lf 15504007331) (lf 15504007331)) (lf 3359103)) (node (node (lf 1433759) (lf 4832362554) (lf 1433759) (lf 1433759)) (node (lf 140200551833775) (lf 82473304375316) (lf 140200551833775) (lf 140200551833775)) (lf 1630363545428901930) (lf 136348770959432)) (node (node (lf 13745439023113) (lf 139652607492160) (lf 13745439023113) (lf 13745439023113)) (node (lf 1486230763019452426) (lf 7305631313796454940698) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 8523817079) (lf 12214255660)) (node (node (lf 11476967587) (lf 1144046260975550576) (lf 11476967587) (lf 11476967587)) (node (lf 14698569875) (lf 96768432144426) (lf 14698569875) (lf 14698569875)) (lf 3309863) (lf 15302492260))) (node (node (node (lf 13221798021) (lf 1144050653250650156) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 6272559594774731063308) (lf 12282388627) (lf 12282388627)) (lf 127558718357668) (lf 123155503964184)) (node (node (lf 14026940557) (lf 136347495497786) (lf 14026940557) (lf 14026940557)) (node (lf 14161584323) (lf 7674566191972782178324) (lf 14161584323) (lf 14161584323)) (lf 110620845065368920025317422) (lf 10201022488)) (node (node (lf 828750302635278484) (lf 128657088397384) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 114912724082829) (lf 891813892027105312) (lf 114912724082829) (lf 114912724082829)) (lf 16712007864) (lf 12214403126)) (node (node (lf 10846928735012479320070) (lf 1144039664308437092) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118211594469526) (lf 108863462883376) (lf 118211594469526) (lf 118211594469526)) (lf 3375425) (lf 1835226))) (node (node (node (lf 79174032212100) (lf 1116992771199598646) (lf 79174032212100) (lf 79174032212100)) (node (lf 11437512780695877238806) (lf 7674539165976971395084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 127008828350631) (lf 1835143)) (node (node (lf 12013756563) (lf 15034171450) (lf 12013756563) (lf 12013756563)) (node (lf 125908377182341) (lf 108861583835156) (lf 125908377182341) (lf 125908377182341)) (lf 140203773452463) (lf 1026904284635430936)) (node (node (lf 270357) (lf 14631469260) (lf 270357) (lf 270357)) (node (lf 14966989007) (lf 8781587015776552484896) (lf 14966989007) (lf 14966989007)) (lf 3318163) (lf 1785914)) (node (node (lf 129204361715875) (lf 6493920521460625080328) (lf 129204361715875) (lf 129204361715875)) (node (lf 123710025162959) (lf 1044942878038360132) (lf 123710025162959) (lf 123710025162959)) (lf 3514795) (lf 128658296356966)))) (node (node (node (node (lf 1204357) (lf 14630207532) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 6494019600652427411464) (lf 7449600047) (lf 7449600047)) (node (lf 1859683) (lf 111063425695806) (lf 1859683) (lf 1859683)) (lf 3391859)) (node (node (lf 81605370723245044590002182) (lf 1026940574022533174) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1414164371814629418) (lf 936849886958714892) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 136905372803303) (lf 14630871098)) (node (node (lf 100615582834835) (lf 15034056768) (lf 100615582834835) (lf 100615582834835)) (node (lf 44535120453701) (lf 107762206408726) (lf 44535120453701) (lf 44535120453701)) (lf 132507124957360) (lf 119856968564760)) (node (node (lf 4362346521) (lf 125359359688804) (lf 4362346521) (lf 4362346521)) (node (lf 1080987069898653840) (lf 12349390886) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3227927) (lf 1736776))) (node (node (node (lf 4630618117) (lf 128657088397356) (lf 4630618117) (lf 4630618117)) (node (lf 11216124826914795126800) (lf 7674728314962298044424) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1876069) (lf 122059750096976) (lf 1876069) (lf 1876069)) (lf 3473791)) (node (node (lf 1187857) (lf 15032909882) (lf 1187857) (lf 1187857)) (node (lf 139650796011678) (lf 828747003763834900) (lf 139650796011678) (lf 139650796011678)) (lf 131407411765419) (lf 136353133191288)) (node (node (lf 1261025489527685128) (lf 139653010145344) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 120410282221763) (lf 855785094605422618) (lf 120410282221763) (lf 120410282221763)) (lf 8523800679) (lf 1671212)) (node (node (lf 12013854883) (lf 8855473100950141190230) (lf 12013854883) (lf 12013854883)) (node (lf 14295908500) (lf 104465013653546) (lf 14295908500) (lf 14295908500)) (lf 3375405) (lf 16644669560))) (node (node (node (lf 188423) (lf 119858981716022) (lf 188423) (lf 188423)) (node (lf 1466533) (lf 81373255860236) (lf 1466533) (lf 1466533)) (lf 57731273252903) (lf 12214951990)) (node (node (lf 11879587985) (lf 125358016593978) (lf 11879587985) (lf 11879587985)) (node (lf 15235342531) (lf 6493992585651732906004) (lf 15235342531) (lf 15235342531)) (lf 132507192090831) (lf 14228324376)) (node (node (lf 1269787) (lf 15034171464) (lf 1269787) (lf 1269787)) (node (lf 114362968260748) (lf 7674701306558673305632) (lf 114362968260748) (lf 114362968260748)) (lf 69826438225983) (lf 14631223350)) (node (node (lf 127005875298467) (lf 9150666053121420951658) (lf 127005875298467) (lf 127005875298467)) (node (lf 122610245066907) (lf 127555160834096) (lf 122610245066907) (lf 122610245066907)) (lf 3506497) (lf 16644784248))) (node (node (node (lf 221195) (lf 119858981830710) (lf 221195) (lf 221195)) (node (lf 101717107859607) (lf 7010483400919983849484) (lf 101717107859607) (lf 101717107859607)) (lf 1044962122311188646) (lf 16107266160)) (node (node (lf 1243006692703223812) (lf 125359358771258) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1026937276495052932) (lf 127553281785876) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9372026984762365821102) (lf 819738698957897752)) (node (node (lf 4228128799) (lf 128657089200234) (lf 4228128799) (lf 4228128799)) (node (lf 16040714443) (lf 7010528450110397169700) (lf 16040714443) (lf 16040714443)) (lf 3383707) (lf 16107044922)) (node (node (lf 128654337392778) (lf 6493929528659879837704) (lf 128654337392778) (lf 128654337392778)) (node (lf 140202833862815) (lf 1071965575314260038) (lf 140202833862815) (lf 140202833862815)) (lf 3506533) (lf 131957099724906)))) (node (node (node (node (lf 1335431) (lf 13690732588) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 882806691161735176) (lf 16040468655) (lf 16040468655)) (node (lf 7181492323) (lf 130854635290686) (lf 7181492323) (lf 7181492323)) (lf 3424633)) (node (node (lf 1433745) (lf 1035951071812173878) (lf 1433745) (lf 1433745)) (node (lf 1564735) (lf 107761535320076) (lf 1564735) (lf 1564735)) (lf 131957033582820) (lf 131948912001035)) (node (node (lf 118209782210711) (lf 136353669906496) (lf 118209782210711) (lf 118209782210711)) (node (lf 44535120453641) (lf 122055857782806) (lf 44535120453641) (lf 44535120453641)) (lf 974947) (lf 119860995751960)) (node (node (lf 123156108132504) (lf 1053967671358210148) (lf 123156108132504) (lf 123156108132504)) (node (lf 14430150867) (lf 8560145025396877279270) (lf 14430150867) (lf 14430150867)) (lf 3490073) (lf 15301640264))) (node (node (node (lf 10000343173) (lf 1117010363385823276) (lf 10000343173) (lf 10000343173)) (node (lf 131953275027600) (lf 108860778528776) (lf 131953275027600) (lf 131953275027600)) (node (lf 128108474425541) (lf 130857453863016) (lf 128108474425541) (lf 128108474425541)) (lf 10200743947)) (node (node (lf 2214731785) (lf 136347495432250) (lf 2214731785) (lf 2214731785)) (node (lf 35738356162593) (lf 7674539170375017906196) (lf 35738356162593) (lf 35738356162593)) (lf 129207784521898) (lf 128657491320938)) (node (node (lf 88520954929289) (lf 1144040757645852736) (lf 88520954929289) (lf 88520954929289)) (node (lf 129207314800843) (lf 8560145018799807512602) (lf 129207314800843) (lf 129207314800843)) (lf 7986798647) (lf 1835052)) (node (node (lf 8338730055520019054755) (lf 9372062999808240975958) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1761367) (lf 855785096081817648) (lf 1761367) (lf 1761367)) (lf 3359031) (lf 15436775526))) (node (node (node (lf 1237127) (lf 1116992771199549494) (lf 1237127) (lf 1237127)) (node (lf 1515669) (lf 6493929530858903093260) (lf 1515669) (lf 1515669)) (lf 131407277777123) (lf 524299)) (node (node (lf 1812127763) (lf 125358553464890) (lf 1812127763) (lf 1812127763)) (node (lf 55530236715075) (lf 855785094202769428) (lf 55530236715075) (lf 55530236715075)) (lf 132507192058031) (lf 125354526933016)) (node (node (lf 119857371897994) (lf 1117019159478976584) (lf 119857371897994) (lf 119857371897994)) (node (lf 7449747535) (lf 7674737335355692335136) (lf 7449747535) (lf 7449747535)) (lf 140203773386943) (lf 128655075131446)) (node (node (lf 1035927981061849222) (lf 5682227753418909384712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 122060489244826) (lf 891817192172601406) (lf 122060489244826) (lf 122060489244826)) (lf 3162439) (lf 15705309290))) (node (node (node (lf 1269899) (lf 1116992771199664182) (lf 1269899) (lf 1269899)) (node (lf 105015642742935) (lf 87970325725196) (lf 105015642742935) (lf 105015642742935)) (lf 62129454243941) (lf 9328607276)) (node (node (lf 10268876933) (lf 1144039658134208570) (lf 10268876933) (lf 10268876933)) (node (lf 56630687899719) (lf 87970996813846) (lf 56630687899719) (lf 56630687899719)) (lf 62129856913489) (lf 83567179153432)) (node (node (lf 6375596055) (lf 15034171596) (lf 6375596055) (lf 6375596055)) (node (lf 1712209) (lf 96768029491236) (lf 1712209) (lf 1712209)) (lf 3178765) (lf 1671232)) (node (node (lf 24741897609229) (lf 5903651732698609958920) (lf 24741897609229) (lf 24741897609229)) (node (lf 140202699579599) (lf 1044949475108126800) (lf 140202699579599) (lf 140202699579599)) (lf 3359083) (lf 139654083887216))))) (node (node (node (node (node (lf 548869) (lf 123157516566572) (lf 548869) (lf 548869)) (node (lf 3288719399) (lf 7674566185375712411656) (lf 3288719399) (lf 3288719399)) (node (lf 9371950412022486253726) (lf 7305793463174249873470) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3309935)) (node (node (lf 112709673787525) (lf 123159530881078) (lf 112709673787525) (lf 112709673787525)) (node (lf 855784546461073558) (lf 7010528436916257636364) (lf 855784546461073558) (lf 855784546461073558)) (lf 66527500755017) (lf 139646432804875)) (node (node (lf 1237015) (lf 14630322240) (lf 1237015) (lf 1237015)) (node (lf 127008023044291) (lf 91269531746326) (lf 127008023044291) (lf 127008023044291)) (lf 1657386792662138928) (lf 1035911484024504344)) (node (node (lf 10671579287) (lf 125359359623268) (lf 10671579287) (lf 10671579287)) (node (lf 123709085556881) (lf 108862657576996) (lf 123709085556881) (lf 123709085556881)) (lf 3211535) (lf 15301640256))) (node (node (node (lf 1335443) (lf 139646432968748) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 7231979435594699227144) (lf 16040452263) (lf 16040452263)) (node (lf 15369789603) (lf 114362363281476) (lf 15369789603) (lf 15369789603)) (lf 3187075)) (node (node (lf 1302663) (lf 8855491097756464660534) (lf 1302663) (lf 1302663)) (node (lf 69823350956087) (lf 5682272796012252938260) (lf 69823350956087) (lf 69823350956087)) (lf 61030076604459) (lf 131948912050187)) (node (node (lf 7896026205551422750854) (lf 15034171456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729796874249) (lf 828750302701420570) (lf 57729796874249) (lf 57729796874249)) (lf 1859763) (lf 1117015863091724312)) (node (node (lf 2885984291) (lf 1117021364676395114) (lf 2885984291) (lf 2885984291)) (node (lf 14430134467) (lf 127554489745446) (lf 14430134467) (lf 14430134467)) (lf 3211559) (lf 17046683720))) (node (node (node (lf 13221601413) (lf 136354475212844) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 122054918258696) (lf 1466531) (lf 1466531)) (lf 127558718603428) (lf 112160387719192)) (node (node (lf 9731940489) (lf 125351037042746) (lf 9731940489) (lf 9731940489)) (node (lf 5033746499) (lf 7010483405318030360596) (lf 5033746499) (lf 5033746499)) (lf 69826572574823) (lf 1144050654123114616)) (node (node (lf 101715631349897) (lf 14631469128) (lf 101715631349897) (lf 101715631349897)) (node (lf 8634058123378647646346) (lf 96767761055776) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 25233924214) (lf 17046683692)) (node (node (lf 15369281699) (lf 139653010899070) (lf 15369281699) (lf 15369281699)) (node (lf 122609976533143) (lf 104465416306736) (lf 122609976533143) (lf 122609976533143)) (lf 3473723) (lf 14631485526))) (node (node (node (lf 9740205138888510980100) (lf 123157516648502) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638307581975) (lf 7010456379322219577356) (lf 34638307581975) (lf 34638307581975)) (lf 128108608413863) (lf 14362402902)) (node (node (lf 10403111059) (lf 1026938369496236090) (lf 10403111059) (lf 10403111059)) (node (lf 125908377247941) (lf 8560145015501272629268) (lf 125908377247941) (lf 125908377247941)) (lf 140203773485263) (lf 139648178307096)) (node (node (lf 270363) (lf 1117024657037197384) (lf 270363) (lf 270363)) (node (lf 7449862223) (lf 114359947362336) (lf 7449862223) (lf 7449862223)) (lf 140203706269886) (lf 589882)) (node (node (lf 90067113590792198824411146) (lf 76974940848136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123710025195735) (lf 891820490707484740) (lf 123710025195735) (lf 123710025195735)) (lf 3195211) (lf 131956697071716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690683436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468971) (lf 6493992579054663139336) (lf 7449468971) (lf 7449468971)) (node (lf 123709957996704) (lf 108864402407486) (lf 123709957996704) (lf 123709957996704)) (lf 3482023)) (node (node (lf 112159649513604) (lf 1008923976489680950) (lf 112159649513604) (lf 112159649513604)) (node (lf 16711622809) (lf 96766418878476) (lf 16711622809) (lf 16711622809)) (lf 66528037642313) (lf 1116992772475125814)) (node (node (lf 84023517438318590189256710) (lf 14228750400) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1035945575395639430) (lf 12349259798) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507191877809) (lf 112160387104792)) (node (node (lf 14966579351) (lf 126458468663398) (lf 14966579351) (lf 14966579351)) (node (lf 1008921229322190992) (lf 8781695104366632828964) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3195157) (lf 16643981376))) (node (node (node (lf 1409359877) (lf 117661971955756) (lf 1409359877) (lf 1409359877)) (node (lf 35737416605713) (lf 8560145008904202862600) (lf 35737416605713) (lf 35737416605713)) (node (lf 15772442819) (lf 8560226107782356140102) (lf 15772442819) (lf 15772442819)) (lf 3383707)) (node (node (lf 1695903) (lf 13690732602) (lf 1695903) (lf 1695903)) (node (lf 140200551833759) (lf 8559964871516177481748) (lf 140200551833759) (lf 140200551833759)) (lf 1630361895557480490) (lf 14228750475)) (node (node (lf 18143619768329) (lf 125359358771264) (lf 18143619768329) (lf 18143619768329)) (node (lf 113813212455107) (lf 7674566195271317061658) (lf 113813212455107) (lf 113813212455107)) (lf 8121147495) (lf 475180)) (node (node (lf 12013838499) (lf 1035947775424774230) (lf 12013838499) (lf 12013838499)) (node (lf 8043744303020015894674) (lf 8560081977201117233194) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326247) (lf 15436709990))) (node (node (node (lf 7231862348606289805445) (lf 100060390441014) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515699) (lf 828743704692031500) (lf 1515699) (lf 1515699)) (lf 1892455) (lf 1105964)) (node (node (lf 10805715081) (lf 139646433034298) (lf 10805715081) (lf 10805715081)) (node (lf 15235326147) (lf 87970862596116) (lf 15235326147) (lf 15235326147)) (lf 110621361578709332299202606) (lf 10201071640)) (node (node (lf 828746454143238280) (lf 131955623329864) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 112713566560397) (lf 12349341728) (lf 112713566560397) (lf 112713566560397)) (lf 2039992) (lf 13691699254)) (node (node (lf 10847144907794593103878) (lf 9150639029324633423974) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 122060220711062) (lf 8560181059691454447664) (lf 122060220711062) (lf 122060220711062)) (lf 3408193) (lf 15302606948))) (node (node (node (lf 83572078723204) (lf 1144014369366474806) (lf 83572078723204) (lf 83572078723204)) (node (lf 101717107957927) (lf 84671790792716) (lf 101717107957927) (lf 101717107957927)) (lf 131407143297191) (lf 15435874315)) (node (node (lf 14161240211) (lf 125358956118074) (lf 14161240211) (lf 14161240211)) (node (lf 1026937276964839618) (lf 8781541973183208931348) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 9372026984762366017742) (lf 1053925882802307096)) (node (node (lf 270349) (lf 15034122444) (lf 270349) (lf 270349)) (node (lf 16040730831) (lf 122056528871456) (lf 16040730831) (lf 16040730831)) (lf 3449251) (lf 1835066)) (node (node (lf 95668988559498) (lf 828743704423596040) (lf 95668988559498) (lf 95668988559498)) (node (lf 140202833862871) (lf 936857586492899398) (lf 140202833862871) (lf 140202833862871)) (lf 3375461) (lf 131956831289446)))) (node (node (node (node (lf 1335429) (lf 126450682773548) (lf 1335429) (lf 1335429)) (node (lf 11879702699) (lf 828759097586614280) (lf 11879702699) (lf 11879702699)) (node (lf 6913040483) (lf 114361960628286) (lf 6913040483) (lf 6913040483)) (lf 3252619)) (node (node (lf 1187979) (lf 1053962171786805302) (lf 1187979) (lf 1187979)) (node (lf 1414164371814629402) (lf 12349177868) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 136905372803301) (lf 15033524282)) (node (node (lf 100615985504407) (lf 14631469120) (lf 100615985504407) (lf 100615985504407)) (node (lf 57729259987013) (lf 108861718052886) (lf 57729259987013) (lf 57729259987013)) (lf 1085498367650955440) (lf 123155503448088)) (node (node (lf 123705863954585) (lf 126458871316582) (lf 123705863954585) (lf 123705863954585)) (node (lf 1728595) (lf 1044936279760633894) (lf 1728595) (lf 1728595)) (lf 3277079) (lf 14362001480))) (node (node (node (lf 2483200005) (lf 136353669906476) (lf 2483200005) (lf 2483200005)) (node (lf 11879694480) (lf 107761266884616) (lf 11879694480) (lf 11879694480)) (node (lf 1603338648727339076) (lf 127557308317776) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3539327)) (node (node (lf 1140957193) (lf 125351036977210) (lf 1140957193) (lf 1140957193)) (node (lf 139650795946142) (lf 7010456383720266088468) (lf 139650795946142) (lf 139650795946142)) (lf 130857656139978) (lf 15034122379)) (node (node (lf 88520954929301) (lf 1053967664244621376) (lf 88520954929301) (lf 88520954929301)) (node (lf 129206375243971) (lf 12349292570) (lf 129206375243971) (lf 129206375243971)) (lf 8523800663) (lf 1736748)) (node (node (lf 15235080355) (lf 9371981935014948159574) (lf 15235080355) (lf 15235080355)) (node (lf 117112082825364) (lf 8560199070791429079082) (lf 117112082825364) (lf 117112082825364)) (lf 3391789) (lf 17047322750))) (node (node (node (lf 319495) (lf 123157516599350) (lf 319495) (lf 319495)) (node (lf 1466517) (lf 5682272791614206427148) (lf 1466517) (lf 1466517)) (lf 61029808136231) (lf 475147)) (node (node (lf 14027071633) (lf 136353133035578) (lf 14027071633) (lf 14027071633)) (node (lf 14161633475) (lf 6494019607249497178132) (lf 14161633475) (lf 14161633475)) (lf 132507192090799) (lf 117657945423896)) (node (node (lf 120407194820755) (lf 136354072559688) (lf 120407194820755) (lf 120407194820755)) (node (lf 112713499443340) (lf 104464342564896) (lf 112713499443340) (lf 112713499443340)) (lf 1720444884563640414) (lf 15033876534)) (node (node (lf 127005875364007) (lf 9372063010803357253738) (lf 127005875364007) (lf 127005875364007)) (node (lf 122610245001371) (lf 130853695766576) (lf 122610245001371) (lf 122610245001371)) (lf 3522881) (lf 17047437438))) (node (node (node (lf 352267) (lf 123157516714038) (lf 352267) (lf 352267)) (node (lf 105015642841255) (lf 7231844329804901122060) (lf 105015642841255) (lf 105015642841255)) (lf 1071984270166769830) (lf 16643981323)) (node (node (lf 10268876947) (lf 139653010145338) (lf 10268876947) (lf 10268876947)) (node (lf 8412670172895966150788) (lf 5903651740395191353366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9372026984762097385646) (lf 819738699360550936)) (node (node (lf 6375612447) (lf 131955624083568) (lf 6375612447) (lf 6375612447)) (node (lf 14966972615) (lf 93469494558756) (lf 14966972615) (lf 14966972615)) (lf 3178761) (lf 16643981370)) (node (node (lf 1053937981793255562) (lf 828744803935240200) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 140202699612375) (lf 13557497930) (lf 140202699612375) (lf 140202699612375)) (lf 3359079) (lf 136355146301546)))) (node (node (node (node (lf 1597575) (lf 125351036977196) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 891813890416492552) (lf 11745452199) (lf 11745452199)) (node (lf 7181459523) (lf 8781695118660283990078) (lf 7181459523) (lf 7181459523)) (lf 3449251)) (node (node (lf 1695889) (lf 1144037462869262390) (lf 1695889) (lf 1695889)) (node (lf 35738356244535) (lf 108861046964236) (lf 35738356244535) (lf 35738356244535)) (lf 136355080093924) (lf 136348770959418)) (node (node (lf 6715326495144419672198) (lf 139652204838976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 57729259986953) (lf 127553416003606) (lf 57729259986953) (lf 57729259986953)) (lf 974899) (lf 123159530635288)) (node (node (lf 123156108132496) (lf 1053968770869837926) (lf 123156108132496) (lf 123156108132496)) (node (lf 14698586323) (lf 107763280150566) (lf 14698586323) (lf 14698586323)) (lf 3490077) (lf 15435874376))) (node (node (node (lf 11074084997) (lf 15034171436) (lf 11074084997) (lf 11074084997)) (node (lf 131953275027600) (lf 8560181037701221892104) (lf 131953275027600) (lf 131953275027600)) (lf 128108474425509) (lf 10201686040)) (node (node (lf 3288473609) (lf 13690798138) (lf 3288473609) (lf 3288473609)) (node (lf 175926223028272) (lf 84672327663636) (lf 175926223028272) (lf 175926223028272)) (lf 1071985919098699946) (lf 136354072715384)) (node (node (lf 101715631349911) (lf 1080992560946430016) (lf 101715631349911) (lf 101715631349911)) (node (lf 129207314768067) (lf 127553684439066) (lf 129207314768067) (lf 129207314768067)) (lf 7986667575) (lf 15301640236)) (node (node (lf 1351717) (lf 126458871365734) (lf 1351717) (lf 1351717)) (node (lf 52232641372183) (lf 882806693846089776) (lf 52232641372183) (lf 52232641372183)) (lf 3408183) (lf 15705210986))) (node (node (node (lf 1368199) (lf 100060390490166) (lf 1368199) (lf 1368199)) (node (lf 12416491669) (lf 82472767504396) (lf 12416491669) (lf 12416491669)) (lf 128108608643271) (lf 1138752)) (node (node (lf 10134659219) (lf 131955623329850) (lf 10134659219) (lf 10134659219)) (node (lf 11953940559313576148996) (lf 936849887495585812) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 140203907735759) (lf 126454038577176)) (node (node (lf 119857170497674) (lf 1144040757645852744) (lf 119857170497674) (lf 119857170497674)) (node (lf 5302214727) (lf 108862389141536) (lf 5302214727) (lf 5302214727)) (lf 17114710238) (lf 131953610063926)) (node (node (lf 1035927981531652230) (lf 5903588682303826657288) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 122060489179290) (lf 936853188446388286) (lf 122060489179290) (lf 122060489179290)) (lf 3227975) (lf 16107962480))) (node (node (node (lf 1400971) (lf 1144014369366540342) (lf 1400971) (lf 1400971)) (node (lf 855785096552530086) (lf 8781370831999322030092) (lf 855785096552530086) (lf 855785096552530086)) (lf 66527500755045) (lf 9328656428)) (node (node (lf 117108257235077) (lf 1144040757645852730) (lf 117108257235077) (lf 117108257235077)) (node (lf 56630687948871) (lf 8560009908611962896406) (lf 56630687948871) (lf 56630687948871)) (lf 62129856913457) (lf 112160387055640)) (node (node (lf 10805829787) (lf 125358956970084) (lf 10805829787) (lf 10805829787)) (node (lf 123709085573325) (lf 8560081973902582349860) (lf 123709085573325) (lf 123709085573325)) (lf 3195149) (lf 1736768)) (node (node (lf 26941055082509) (lf 84671522357256) (lf 26941055082509) (lf 26941055082509)) (node (lf 140202699579551) (lf 14899675230) (lf 140202699579551) (lf 140202699579551)) (lf 3391851) (lf 139654620758136))))) (node (node (node (node (node (lf 286731) (lf 1035927976698888236) (lf 286731) (lf 286731)) (node (lf 7449485359) (lf 87970057289736) (lf 7449485359) (lf 7449485359)) (node (lf 123710025113761) (lf 107764890763326) (lf 123710025113761) (lf 123710025113761)) (lf 3342703)) (node (node (lf 79174300680324) (lf 1117009268035223606) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416639129) (lf 93467883945996) (lf 12416639129) (lf 12416639129)) (lf 66528037642341) (lf 100064886734902)) (node (node (lf 47832447000599) (lf 131948912115776) (lf 47832447000599) (lf 47832447000599)) (node (lf 127008023109831) (lf 6494019608349008805910) (lf 127008023109831) (lf 127008023109831)) (lf 1657386792259289136) (lf 1116976278525132824)) (node (node (lf 12819095707) (lf 136354475901048) (lf 12819095707) (lf 12819095707)) (node (lf 132505178579089) (lf 114360215797796) (lf 132505178579089) (lf 132505178579089)) (lf 3244303) (lf 15435874368))) (node (node (node (lf 1597587) (lf 14227669036) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 7305766411889671651336) (lf 16040583343) (lf 16040583343)) (node (lf 15772475619) (lf 8560226106682844512324) (lf 15772475619) (lf 15772475619)) (lf 3219847)) (node (node (lf 1433735) (lf 9372026953419035902006) (lf 1433735) (lf 1433735)) (node (lf 34638576148511) (lf 6493929535256949604372) (lf 34638576148511) (lf 34638576148511)) (lf 1630363545429098570) (lf 136348770959424)) (node (node (lf 1253401) (lf 125358956118080) (lf 1253401) (lf 1253401)) (node (lf 12101532530700077023300) (lf 7010483408616565243930) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1728691) (lf 1144037460855996440)) (node (node (lf 2886000675) (lf 1144042962440667242) (lf 2886000675) (lf 2886000675)) (node (lf 14430134419) (lf 130853024677926) (lf 14430134419) (lf 14430134419)) (lf 3227943) (lf 1736908))) (node (node (node (lf 11074183301) (lf 1035953265466703916) (lf 11074183301) (lf 11074183301)) (node (lf 1466515) (lf 127552476479496) (lf 1466515) (lf 1466515)) (lf 1044961022799544484) (lf 116558434197528)) (node (node (lf 10805715085) (lf 128649974579258) (lf 10805715085) (lf 10805715085)) (node (lf 13356277955) (lf 7231844334202947633172) (lf 13356277955) (lf 13356277955)) (lf 69826438324327) (lf 10200907800)) (node (node (lf 6789122479188201341064) (lf 15034122312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8634058124478159274122) (lf 855785095008075808) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 25233924200) (lf 12214288438)) (node (node (lf 15369281669) (lf 1053967671760863332) (lf 15369281669) (lf 15369281669)) (node (lf 122060220809414) (lf 8560145030894435418160) (lf 122060220809414) (lf 122060220809414)) (lf 3522875) (lf 131955757547606))) (node (node (node (lf 684626317392527492) (lf 1026920777310011446) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11437512784544503578662) (lf 7231817308207136849932) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 131407143526599) (lf 14362435670)) (node (node (lf 12013723795) (lf 1080981565829988410) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289221) (lf 7305793440084505690132) (lf 117111747289221) (lf 117111747289221)) (lf 140203773485231) (lf 83567715909656)) (node (node (lf 1812111373) (lf 1144046255204073544) (lf 1812111373) (lf 1812111373)) (node (lf 14027448523) (lf 8191291205416773091360) (lf 14027448523) (lf 14027448523)) (lf 3187075) (lf 1671226)) (node (node (lf 90068884478223274941366282) (lf 5682263782215928414216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123710025195727) (lf 936856486981271620) (lf 123710025195727) (lf 123710025195727)) (lf 3318163) (lf 136354743648356)))) (node (node (node (node (lf 1106053) (lf 14227554348) (lf 1106053) (lf 1106053)) (node (lf 4228243495) (lf 90169080578056) (lf 4228243495) (lf 4228243495)) (node (lf 123709957996704) (lf 8560181067388035842110) (lf 123709957996704) (lf 123709957996704)) (lf 3539313)) (node (node (lf 385035) (lf 8486466144289054965814) (lf 385035) (lf 385035)) (node (lf 136351858475160) (lf 8560081960708442816524) (lf 136351858475160) (lf 136351858475160)) (lf 132506789404901) (lf 9328656442)) (node (node (lf 84023517546408279848181766) (lf 117661435084864) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1035945575865442438) (lf 1044936278686892054) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 132506789224625) (lf 1116976278525181976)) (node (node (lf 14966841503) (lf 131956026802288) (lf 14966841503) (lf 14966841503)) (node (lf 1080978823360118928) (lf 855785095410728998) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3162391) (lf 17046683712))) (node (node (node (lf 2483101701) (lf 14631469100) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446957) (lf 8781505937789120135176) (lf 62126769446957) (lf 62126769446957)) (node (lf 15772442787) (lf 127556637229126) (lf 15772442787) (lf 15772442787)) (lf 3408255)) (node (node (lf 1695919) (lf 14227603514) (lf 1695919) (lf 1695919)) (node (lf 105015575691422) (lf 6125012668180596998164) (lf 105015575691422) (lf 105015575691422)) (lf 131407411962059) (lf 14631403659)) (node (node (lf 18143619751945) (lf 131956428636224) (lf 18143619751945) (lf 18143619751945)) (node (lf 120410416455883) (lf 87971265249306) (lf 120410416455883) (lf 120410416455883)) (lf 8121147479) (lf 524332)) (node (node (lf 15235063971) (lf 1053962173934288982) (lf 15235063971) (lf 15235063971)) (node (lf 117112149942421) (lf 12349423658) (lf 117112149942421) (lf 117112149942421)) (lf 3195179) (lf 15705145450))) (node (node (node (lf 1105927) (lf 112162400321590) (lf 1105927) (lf 1105927)) (node (lf 12416606373) (lf 7010429357724455305228) (lf 12416606373) (lf 12416606373)) (lf 61029942616135) (lf 1138732)) (node (node (lf 11879456905) (lf 14631403578) (lf 11879456905) (lf 11879456905)) (node (lf 13624729795) (lf 8560009907512451268628) (lf 13624729795) (lf 13624729795)) (lf 132507192090855) (lf 10201137176)) (node (node (lf 828750302635278472) (lf 136353669906504) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 114912724033677) (lf 1044936279357980704) (lf 114912724033677) (lf 114912724033677)) (lf 16712007864) (lf 14228570166)) (node (node (lf 10847144912193109417990) (lf 9150666050922397696102) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 999917328870719638) (lf 114361021104176) (lf 999917328870719638) (lf 999917328870719638)) (lf 3440961) (lf 15436824678))) (node (node (node (lf 83572548509830) (lf 112162400436278) (lf 83572548509830) (lf 83572548509830)) (node (lf 105015777091751) (lf 6272613637970259607564) (lf 105015777091751) (lf 105015777091751)) (lf 1071984270166999238) (lf 15436177510)) (node (node (lf 7748434236364146507923) (lf 131956025983034) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 954875284410613892) (lf 114359142055956) (lf 954875284410613892) (lf 954875284410613892)) (lf 9372026984762366017710) (lf 1080947480969183256)) (node (node (lf 1279039888104259596) (lf 125358554316900) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 13893198023) (lf 127554087092256) (lf 13893198023) (lf 13893198023)) (lf 3482023) (lf 15301640250)) (node (node (lf 1053937981793255562) (lf 81372987424776) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123710025162911) (lf 13289062470) (lf 123710025162911) (lf 123710025162911)) (lf 3391845) (lf 136354877866086)))) (node (node (node (node (lf 1597573) (lf 136347495383084) (lf 1597573) (lf 1597573)) (node (lf 11879702695) (lf 96766150443016) (lf 11879702695) (lf 11879702695)) (node (lf 7181475939) (lf 8560226103384309628990) (lf 7181475939) (lf 7181475939)) (lf 3375481)) (node (node (lf 1187975) (lf 1080983769551077430) (lf 1187975) (lf 1187975)) (node (lf 1414164371814563866) (lf 1044936278015803404) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1117024664621465828) (lf 125351036928011)) (node (node (lf 118209782161559) (lf 15034122304) (lf 118209782161559) (lf 118209782161559)) (node (lf 40136939708425) (lf 8560181045397803286550) (lf 40136939708425) (lf 40136939708425)) (lf 132507124760752) (lf 1080947480969412632)) (node (node (lf 123705863905425) (lf 128657894572138) (lf 123705863905425) (lf 123705863905425)) (node (lf 5839151171) (lf 1071957877524906022) (lf 5839151171) (lf 5839151171)) (lf 3293463) (lf 1785928))) (node (node (node (lf 4630814725) (lf 139652204838956) (lf 4630814725) (lf 4630814725)) (node (lf 16107577518) (lf 8560172030501967134728) (lf 16107577518) (lf 16107577518)) (node (lf 1603338648727339044) (lf 130855843250256) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 83571943604235)) (node (node (lf 2214731789) (lf 126450682822714) (lf 2214731789) (lf 2214731789)) (node (lf 1144019320927797406) (lf 7231817312605183361044) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 130857656139946) (lf 15034171531)) (node (node (lf 84122774184073) (lf 1144039658134208576) (lf 84122774184073) (lf 84122774184073)) (node (lf 129207314784459) (lf 1044936278955327514) (lf 129207314784459) (lf 129207314784459)) (lf 8523800631) (lf 14362001452)) (node (node (lf 12013887651) (lf 8855491115348650704982) (lf 12013887651) (lf 12013887651)) (node (lf 117112082825364) (lf 127554758180906) (lf 117112082825364) (lf 117112082825364)) (lf 3178801) (lf 1786068))) (node (node (node (lf 581639) (lf 1026920777309962294) (lf 581639) (lf 581639)) (node (lf 12013838485) (lf 6051207673089068548108) (lf 12013838485) (lf 12013838485)) (lf 108203214782563847118798918) (lf 1138746)) (node (node (lf 14027202705) (lf 14631469114) (lf 14027202705) (lf 14027202705)) (node (lf 15235375299) (lf 7305676346494193844244) (lf 15235375299) (lf 15235375299)) (lf 140203907735783) (lf 14630977560)) (node (node (lf 86871821664394) (lf 1053968763756265544) (lf 86871821664394) (lf 86871821664394)) (node (lf 114362968211596) (lf 8560145022098342395936) (lf 114362968211596) (lf 114362968211596)) (lf 1720444884563640382) (lf 125356540198966)) (node (node (lf 819750800901554310) (lf 9372063014101892137072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410684874907) (lf 8781695110963702595632) (lf 120410684874907) (lf 120410684874907)) (lf 3547567) (lf 15302656100))) (node (node (node (lf 614411) (lf 1026920777310076982) (lf 614411) (lf 614411)) (node (lf 105015642841239) (lf 7305631306099873546252) (lf 105015642841239) (lf 105015642841239)) (lf 1071983720075411622) (lf 16644137080)) (node (node (lf 117108257235091) (lf 1035953265466703930) (lf 117108257235091) (lf 117108257235091)) (node (lf 1026937276964839556) (lf 6493974572352735019030) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9372022478413690945710) (lf 819738699897421848)) (node (node (lf 2080595991) (lf 136353670594680) (lf 2080595991) (lf 2080595991)) (node (lf 16040714439) (lf 8560054952304818077732) (lf 16040714439) (lf 16040714439)) (lf 3211529) (lf 17046683706)) (node (node (lf 26941055131685) (lf 82472499068936) (lf 26941055131685) (lf 26941055131685)) (node (lf 140202699612367) (lf 1044946176573243466) (lf 140202699612367) (lf 140202699612367)) (lf 3408231) (lf 139653681234026)))) (node (node (node (node (lf 1204363) (lf 126450682822700) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 936849886690279432) (lf 12819226795) (lf 12819226795)) (node (lf 15504023779) (lf 7674737355146901635140) (lf 15504023779) (lf 15504023779)) (lf 3473785)) (node (node (lf 1302667) (lf 9371972910223507357750) (lf 1302667) (lf 1302667)) (node (lf 69823350956091) (lf 114358605185036) (lf 69823350956091) (lf 69823350956091)) (lf 136355549880550) (lf 139647305891898)) (node (node (lf 7895918115861830975622) (lf 119861129429056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 57729796874309) (lf 130851950936086) (lf 57729796874309) (lf 57729796874309)) (lf 811059) (lf 9150548914451132366872)) (node (node (lf 1008894837821472912) (lf 1080990368634110054) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14295916739) (lf 108862791794726) (lf 14295916739) (lf 14295916739)) (lf 3195173) (lf 15704342600))) (node (node (node (lf 13221568645) (lf 125358956118060) (lf 13221568645) (lf 13221568645)) (node (lf 16107577488) (lf 111059801817096) (lf 16107577488) (lf 16107577488)) (lf 125909316706469) (lf 83572212203544)) (node (node (lf 3288604689) (lf 14227669050) (lf 3288604689) (lf 3288604689)) (node (lf 175926223028256) (lf 6272613642368306118676) (lf 175926223028256) (lf 175926223028256)) (lf 1957999) (lf 1144039658134208523)) (node (node (lf 101715094462601) (lf 1144050653250650176) (lf 101715094462601) (lf 101715094462601)) (node (lf 8043708269824413548682) (lf 90170691190816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2039929) (lf 15435874348)) (node (node (lf 1315075282931302404) (lf 128657894621290) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 122609976631495) (lf 936849889374634032) (lf 122609976631495) (lf 122609976631495)) (lf 3424567) (lf 16107864176))) (node (node (node (lf 1630343) (lf 112162400370742) (lf 1630343) (lf 1630343)) (node (lf 1351829) (lf 6125012663782550487052) (lf 1351829) (lf 1351829)) (lf 128108608643239) (lf 1105992)) (node (node (lf 10403094675) (lf 136353669906490) (lf 10403094675) (lf 10403094675)) (node (lf 117111747289283) (lf 12349243412) (lf 117111747289283) (lf 117111747289283)) (lf 140203907735727) (lf 128653061865496)) (node (node (lf 981871590588432522) (lf 1080992560946430024) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 7449731147) (lf 8191246169420499304480) (lf 7449731147) (lf 7449731147)) (lf 17114710206) (lf 136351656640566)) (node (node (lf 8486322024707295297670) (lf 6051162634893771505672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410617757850) (lf 12752191550) (lf 120410617757850) (lf 120410617757850)) (lf 3260743) (lf 16644833400))) (node (node (node (lf 1663115) (lf 116561924243510) (lf 1663115) (lf 1663115)) (node (lf 855785096552530070) (lf 7010501415318493364236) (lf 855785096552530070) (lf 855785096552530070)) (lf 57731273498697) (lf 14228217900)) (node (node (lf 14295441557) (lf 1144042956669141050) (lf 14295441557) (lf 14295441557)) (node (lf 98530627489893313900199942) (lf 6272631657866327261206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129856716849) (lf 963853888912834584)) (node (node (lf 10805829783) (lf 128657491853418) (lf 10805829783) (lf 10805829783)) (node (lf 132505178595533) (lf 12349374500) (lf 132505178595533) (lf 132505178595533)) (lf 3244301) (lf 14362001472)) (node (node (lf 1351106279510458404) (lf 6493974564656153624584) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8265145767599913156766) (lf 15570763880) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3441003) (lf 100059450884140))))))
set_option maxRecDepth 524288 in
private def p22852 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x662308c3ed0ab916c601d80668b4f16c42d380c483d307a42d885a70395183606580868c0f031c0cc456b80e215aa302c0550c25180602f8c7c800b015c00245eb82e233fa2ebc05f19e900060b8800083cf08240f3406580a20192031c05100c5072e02a81ca810701c4041430180ae0c0217fc05705fd0c0e02b8302839b01540e641cf80aa073a088c05302210436029810c821f014c087410b80a6042a195c077065507a603a81e88b7f18742df45b58c5216d22d0c6150b41160e31285828bab175c2ea45c78bae171a2f1c5eb0bc516762f5859c8bf7183430045f98c1a17e22f8c60d0be1148631685208beb18b42fd45e98c5a17d22e4c5c90c0d179e2e485e88b3f179c302400d8c4e00322b4c6270b3d14863088520801b15a400640c580aa330201cc0c50072019a65cc05d1971323e03e8c8e991701f46454c8d80fa3232642c07d1909316602f8c58867f01fc19f408d80f202320ebc05d03ad0d0603f8340868b01fc1a241df80ba077a0edc05d03b5076602e81d883bb01740ee41ed80fa07b20f7c07d03dd07c603e81f098a701f462941f380fa07ca185c05f0615047602d811c8247016c091412580b60492037c05900dd022603c8088811701e4045412180b6048208fc05b023d056603d815882af01ec0ab415d80f60572186c05f06190c3e02f830e8613017c1844c77859e31da035c03d00d534360688cd29a17089c66f45a982fe016c09a85a88bbb10b401545b9817a1772043c079010d16be2dc85ae9a13010c683c079018e021a188c05f062134160c184049a070e8c1ef4d0189a2158a67fc0d90252042a17ac02705e933f606f802a99f705fc0584cf98352072267bc1f70bc9315603e8c5499eb035c1b480b099e7035c1b580b08ad715ac04145e58e5e1cb414f87448b0b176c2ba4093812617942c24cc1841233022f2c6270bc90d0e03f83428b27024c2c9810c857309ec15c434780fe0d1a3f5c7eb0fda130c3f84cc580ba085c058474786d610122c1c5830125184e66281cc8b5718a430985208b0316042d5458f853e1d1a2bcc051005e018a000c12d017608140004009850e09fa000c0510002179c2d581cb0012000c2c7400180a215e42cb800099e30a7c42942398a1e08e20fac07d03e933be10d84f698cb142c632456b8ad6024a676c21b0a2133360d48ccc995701746554ceb84320ad20f2c07503c933a614f82bc8c5f18bc2e1c6290b8516062f385808b4701e406485a299cf186c2e74cb9842e075a655c2171971150e29585428b8317043168caa8c37187430d458b8b16024a2b9c2bd0ae61702672c3830a2d338e12082a9052933860638cbc8c5718b43158ca699bf0db40584567818a159a66ec05b031609c408e4cdb807a01b22d3c6150b4d177602a85dc99af18b42e04069807601a22eec02d00c5168e021808683cf01d402a81a719ae079c2d2857b8c4e16ba2b5c5830c4a15ea119c0b903fa08ca2b3c0790072021a002c5a30b56159c2b585750bc20014032458781260c042c386150bb933661b8840499af069c0e64cd58fe6078c3b9400180c600040854cd3807a319a2bec57d0b73189c2dc4cd180fe0d9c0584ccf8b26024a2c4c5890125164e2c986150b0d16262c48c7f021500160028300997b01e465e4cbf812632fc2ba4ccd8446017413781d6999333242d14ccb8c4a168a033c05900cd07d60d581f48bb718942ed415b80f6056a301c099046916a606e811c8b2b165430185a88b1f042c031858f199318942ba458d8c4e1632661c07d198531d603f8c74998f15ac2d545fd8c5217f2662c5ab012615ac2c54cc3843e07c20afc07b02bd33060d381ca82bf03940af45b78462024c2db8cbf8c4a160a65ec041010d32ee04c809b057132e60d481d6996f0a242a5460b80ba088c0d481d88adf15bc3054cb5807e3172659c07b02bd32c61ba8404989b14ac62642b386ea1022158c2b301560ac2657c0ad056932b626b855e836706cc0da85289957172c15f4ca9822e0a02653c52b0ab1326664c85c08adb186c2b685cf05793296144854c994706b401545738ae6172a650c5370ab1327e15f8269193b172c2ddc62d0b75326e07f83b28b37041c13445718ae2166a64cc62d0c2d325e2498548992b034c11a4c938ada16fc1344c918a5200940138430991f06e411081ee991b087c0f64c8b843a07ba644c2e506a10e4e19b835087170e2c04e8392990f004c01382ee990b06ac0f6406d80b201b2631c2cf18c5320e03f836f059e0d1a0a0ca41063228ea034c059019a05040344c818bbe31fe301859498fb0c2c63dc45d0a5131e605180a9005506b60d681af0a5131de02f836f061131d61b8834698e703340bf813b033131c61bc80b098df038c1d64c6d8a460f22635c2cb059a095c2944c69826a037408141a1814a06720cdc1a10132066a035c059019e01aa633c05900d53196069823c98c701fc1b7833e98b701fc1648c5a98c30da462fc05f058e0c2a62ec05901a201aa62dc34906ce0cfa62cc3690611315e0e381c50055315611081f098a706c40f64c518a8610dc627c6190bdf18a42f74c4d8a86312e2ab8c498c2e311e316862a988b14bc2a2428b851615320acc0ed02b1310e298854498830e7c1d0802a8a0f08bc2834c3f84820a741494c3d845e07fa193c2fb064d) (q (ReplayFast.packedGroup 6 0x24e61e983c892430fb43088d391b4a327c55884090b5209dc1cd83c70762119c63048e78a5a14bc4d989b107d215842ae829b097e138447389b712420e744c449218a3a146c1ed83d902a60ca414a8a99094d22e608f8284914b248430884bf1272138449e88b90952078c41048a18c2212fc450889709c2357c4528329094d381602e81d9004202c2701c6190bde10d2700c4d70ab937fe29685409b7f0e6c2944db9882e10d2691c3a307b236f41e74c93884234546df84b496f30cdc1aa4b23888a110c0258db885eb004c17a4b21854a0afa57ac04501192b1603f807d1a452afe5d88a9703f22f0a55ac29b0abd2ace284839095630e6c1f683c8955f12fc2b14a4d899e144a338c07f00fa12ec338468d95862acc0b18a4c8d0f1a3453982910d0d2a961af8a8b899a162e2cf858a94ff0aa4626468780f201ec3438a7294df07ec0fb8a8a94c329fc0fc8b7894bf01fc03c838306a5295620b8436949701fc03d83e907b91a3603e8a610d1a058c0b38abe8d1b298403c807d14960584537468988f211122cdc07f00f61a2229ec53d0b351a261ce83de8d0f297c1328aa515ea05a452a41398d0e1a2400f809f023a049405082af02721a3235ec4950a911a362a6807f00f6340c35e4139827a04e453946878d121a1c00f809f023a36cc3464a5f80f201ec5908aaf02d2297a346c68d053a1a9a54cc5fb0b89298603c807d00f62984591816915612a4603f807d1a5929ce03c807b14cb293c5324689813e007c0928ab515221a22535cae302ce2a62527ca4f158a059c53946898d0e1a242988241020a028404f8079055e1a8c14e8a6b04d2293c14a85c30b792c9e649863094cb29945934a91813e02841578a90993f0fb42054a91803e027c08e813915221a1a56dc39106a52ad603f807b1a052a4603e807b166a2ebc1488bde94d714c4120829d193d1a1e3438a908d2b05a40b08a6a8d1f134428b4687803e027c08e8139027a1a1c09280a100f201ec157868f15b61a5469c869f054a293c532cab502d22992527c16102c6293a56dc07915b62b34599c16714f52b6e03d8b2e95231a3c343801f013e049405082af1bfe1a3c343809f003e049405082af012a01e403d85a9033a34e434f82a516662a440b38ada9bff01e47008dff1522058c5a34e0180f62ccc6ffc29d054a1a5469c869e9bfb2b7c59a8167152937ee10e81b103b137e610b8df29bef0dd43004df5836e06e42944df3835207626f8cdc5068d37be29985569bdb06040584deb81a6060c0584de986ee0c3a6f3c2151909379601385af1882040a315c62b0c2d378e62785409bc30e9416985289bb7016c6ed4ddf8096346a6eec5050ade187a6edc05f079937661bb855c9baf0c845894dd584460aba641c4b71905374e11181d69ba308641574dcf83020aba2c9c0530b253736025802a83cb06940fd81e48b5f10a42944231840608c42d781e49b9702bc04e81d9002a319a6e4c18501ca04926e3c375061d36f61b78dbc999f05c4667810e847f03240444237847e026c11b45598552310c62485589b8b0e8c1ed4dc38986155a6e0c39d076136fe1108c849b7b0b3c18542f784b61532176c2ed002e0bda6ddc0cb011136e616482ee9b6f12546bc4db584b211126d9c28d0a9936c61ce83b29b5f0cdc6af4dad873a0eda6d5c29f052d36a61ce82e5076d369e29184450886012c16582ee9b4b0e6c1d94da385ca0ee26d0c24304c1367e17284489b3b037c0ab4d9b870610426ccc11704fd12ae26184aa9b2f108425a4d95866e0f626c9c4250055364629585449b1f087c15a4d8d884a108c0154d8b873a0f626c4c1910815361e26f80b09b0b339c15f4d8383221032100c22f0401360611384f09aff0f742b08d7d830e35626bdc29b057d35e621084449aef01dc03a8d709aeb186c2ff4d7386d60e240584d71882e12b26b7c37309e135b603c80c70161189e16383088b0b0d0c1a382c906ad0c0606a862680cb0c042c280649ad7109c25a4d69862e2f226b3c2191a8532ce03d83f107d202c400c8cb287a70614072815682b30f4c0ac4d6581d6055a6b1c0cf1ac300fc6334d5f87460f941ec4d5d81be05f40ab4d5b858e0f146894d5982ae056c07683d883d308240d3829104ca07a22eec42f0bb9355e10d8d4e88cf119c2944d55886214a26a9c0d30331354605581989a9f143411e4d4d81a6066405582349a970b4c16885288b2b099406c80c50b2a042a6a4c61505dd351e1b4830a9a8b0e6c1d84cc989ba1572301c0ab0c0515e60d185791992072a6a1c0d7047135061ba83109a7f032465e4d3d80b6062c0584d3b880e067a69cc3ed0ac1343e0bf8d0e9a6f063408e4d3589ca1572699c00f010d34c600980669a5f10842214d2d89a212e2695c21b046933ee02d8cfa9a5302bc1c64d27831e0aba692c219031e33ca638c18f18e1348e21384ba9a43134c05845c9843208d22d6c5c90b59347e06e81249a3b012c1774d0b8316016c6854d1b8c2a0bca68cc2770a51345e102845109fa132a638c22718e1345621084ba9a270dd41844d11807601b2687c13d033133fe01482f099eb06b40e44cc186ee317a63ec03d00cd3146158862d855e089c2ae462985860c02313c4070339189606e811c8c3b1054628434f81960d3c0444615859a0b2c29446138302) (ReplayFast.packedGroup 6 0xaa086c2c718b1042623088a081e706c464540bb819a01ba05ac37107aa1002052c28d0a95025e21683350969016e27680af09dd00be0d181cb038615a42d2402d808a021a00dc06f00da027400b8308803314b420a8e030a81003e02e805b005e006400780f3005a0c5c18d831d160a2c4c58c8b1d197e386452e8b09016a025c4d98b1f08aa006c58180830b02239a04bc05b001e006401780f300b20c6c58c80f1012e2c6c203814915f604bc31c409787c2102c05280970332016c02e80f3160a0c7458e83171626006c58181a307c2376c18d8b191c322c2410281270b7202ec2ba40f380b601644fb40c18afe16840e040bb9996073417d8664816f0964224405f8aaa31242a2404f875a14a2007c02f01b20064078805d00b60164007802d063604ac0278ba100be052453b80f3179d017e007802f025618e2027c02f001e04ac078805b00b2017c0a4804f0c923694323404f805e003c095801900b203c402d805f029218dc18e831700ba013c17c80b7173a384c5ac8d69017605c453440b780320be417d802f001e04ac02c80f100b6017c0a48637063a029c02e804f197e02dc53d8b6f168202d46a18b450b7208142ba8ccb0b0604240e740b79c4e02a60b4816114d9017e017866b080e0064007812b01b2017c00c831d063600bc01680a700ba2e8c0798bd0801f00bc00c80f100b60164086800f029202a417c86491a9e191a054c10d00b200bc078805b001e052431b8a0700ba284400c80b704c6099451580c10152291c18a8a35197e05a44f240c180b200bc078805b0292104432540a982e2017402c8a1101b202a405280971ace285c10280bf0b260eec1de8d2301820e444d9840309f215444ec40c1814e029404b805902c20adc65989fc816f18dc0b8805901b2029c04b804f0342162406080b7017e29044f28a17197e28d418a8239148d068602e8059142208141088a1714922a64619823a801f043400c802f00b2068411d8a4106260d6451a83e30aee16642c680d900b2013c2c4807100ee279451f834d001d166602c80c31c16285a2c6c05902ee389c4fe457780b2017450880a7014a098c13282af14550f8e02e80591422029c1028211142e319452441a1812e00bc00c810d0342036402c8407148a017e0bd8361077a017c2cc85e707c5043602c802f024e04a47128a0680bf05ec1de810c8033006402f8a77179600bc2bb893c801f025c00780888aef38a406c812b005a3844079c5b90aee16340794e2980be016c58a4cbf801e0d3a611c22f0581307e60f8321064630b260fcc1f064a308a53bc0a7192929a62dc8205197d006601780a500be006453b8a689c4f029400c81569c4b029404b81989c47110c710c523076d38761728e1c9c33143c70c4a33863228ca70fc3831c11020e0fe80829c3b107c2214e158c3e151a699c1a3039530ce2858e1897fb078c61f4ac3898a115a555c4c5054a37ba017c05b17fa00bc12d8aaa805f00bc61983bd07c22b0a619cbfd00be096c5754bfd80be00bc1f08ddb00b62fbc58683bd0cc92bbe18d8bf88477018c11d464d98420c8c6174605862e0c74614423b80be01640a08a4680c70c6c18e8c34805f2bbc3358e1518660c6c3268605063a029c04b805f17fa00bc11c8d32805f029c04b805d00b609746a18b8916de2e9458e802f017604b40318575199608ec2868c3b08aa239a709c0a71a8630a2302c25b17f1069e0d386048c9b2bbc326825b17812ff6203825b17f919365778a770c9a097c12d8a9503fa2dfa619caef00be384a5e8cbd11865386e31585429c2b016470a8a209c33029c04b823c9c2f12cc0f74e1584b62bba709c25b17dd384602f805d173d2bc66158325185d2bbe02f8aeb0cd6384418d8af115de016c02c840715562b340a4812d0c71384602c89ee94670c545194e0f883e1112706c5230795382e053809704693826250849f1c0f107c2244d83882a10d2699cbef063a2ffa653c31717cd006e220801a951711040e44a77812e34ca534c15713f727ec595816714ed27ee0b4816114d127a60968aaa93cf14ac2aa49dd866e12d249ec05900be28ea195c1a31279024e049832a93b70a7c65349d980ba0164508804f1492360c1088a8a80cb01944f489d902c6279a032c06513ba059c4fd406582d205844ed400b97ca2872001c00b000601925f2c31b06422f926c1c05f00b2292422a8a3a9a9f017c02d8d3d87360f2a5e8cc391a862f42691c05914892b0e02d805f079a19924fac12913e92aa6561812d025e2aa2561cac302562be2559c5d50c692ac602f805d09ae11d254cc0a7012e353a4dbc41f08e5006e007801b039126ce0548097156526c600a81d693130164633806f00220654058493d840a1812002c0050399239e0d182110399229601f806c803b005c00e802300520ed662083b491430ddc18544bd884e12f215cc223057117ee164833e8b8b06cc0eb40db82ee036c088458b85ae14a2265c58b099514766c2854684ef239c13b892111b909de4738d3905360fb4296852f0a62147428d8921131e37140a982950b8a170c2fd85cd114a228413b8d83057d09de4738a4b07460fb46e286111abe0dcc69c8187044e09dc1e78d2300be0b3c27080b1070a0d0213bc8e70c220dcc69c822704ee34f41c28529095f0dcc25782d70681))) (q (ReplayFast.packedGroup 6 0x1fc7604a8195022eac54681fb16f52a0654081f703fa2a1a540ca8103f22dd23ffc2a5053e1ffa76fce8f1db13b7604a80a104693b6e10a81f09db30e8c2944ecb815e3b2a76bc215043612da76ac421165e133c6f384b69da708540f64ed1851e2f7a725c0991c952dfe5bf8a9503fa2f020c2c185023d3b3e0258442949b123c5264ecd9d2e1722695ce911a553b2e04e82349d9306ac0f94ec7830a039408e4ec5871a145a761c2d507593b06164802a9d7f365c2108e9513df00540148b3893d33afc56689e913dd3afe75f89f7025e2bea75fc1290256281a75ec2d5067d3aee140827d0316047a75ccea51c930be47244e678132399a75bc4bf096d3ad608b8ca904fe3ace11181d89d63089c27b4eaf86ea0c2a756cb6f148e2f4c58e800117492406480829d11513aae05782b49d530a7c15f4ea78842365c25d81ab1d293a9612185289d470c5451d4ea19a8e228428a48af915e2b8a435ce8f0a51216e42d886a9d3f3a4c2944e9d853e21322fac5f50951197e3b08777053a1e3a2c7c65f0b1e1d225e2c1f31d2a365a5c0cbc5170207dc5d94e9b85023a6607485289d2f026c04c82b4943b0c641928a1c9d2b12ec26a81ec9d270914123802a9d1f0924747434f808a0d3a748c09b013a13da61ccc3b1832154c61c4e8f849600aa746c36b0719197e15282a90ec5003e007865e9d1708940ec4c4b8a56312a45dcbb718320a4459e405f8a56017a435c8bb055221aa744c3a7049614a2318c3e10c613a1e293827c8c5f0a7c3178296915f22bc5884e8597be3a0e5e082bb16993a0614f82928e130a7438448af825628aa2bcc2050af1218645782a910c1216e152829f10b539fe121861481c3038407185289cfb060415a414182821e8273dc0e7079539e614f88e69cef0fbc4f3c11b079d26d629689b48c6318c44f34e7587520d02196c3530b0a0cb463a4e73879634dc1e34e71858e0c32253c417094d39be24584870f4139b615282bc9cd70fb47004e699566155a733c09d080939961c2837d0161398e29481a188520682730ce030055397e02582f11cbb00a40e4462b8a5618aa2f8c5f1086d396e0258cf48adb121c117856c9c2b135c70085131a4a14422f8c5f11c29313e2a08c4f14a939661948d7099630a246584e57882e12a272ac22f0a0e174415e4e5386f21582728c3730b160d1a727c029075939366a583108b8b08942e24c4b989615122e8c56f0ba1392e056838c9c930e9462b4e4781d20482722c4bf1569390e11787809c830e942944e29898638a271fc22f0a0938f61b883409c77107c2234e39802a00a41774e37883e14a23ddc7bb090a1e4a2d4c5a907912b6e03c807f012a028c56d4e35870e0d4a719c52b0a6214b44514e31883613042544e2f813a0ffa536ca6d06a938b610a81ee9c570b241a0454f8922153a714cddd0a85389e26284810a05389623984711c330ddc1844e1385ae110a708c2fb0c99382e24e85189c0710ac2944dff8192021a6c9c5231b25376e24587789b27074c23b4d7b873a0ec46d882c900920bc26b4c41f091e110a6b3c41b19dd35761ce804b008e0eda2b6c56d0a81353e6f18db886870d9c1a14d2380960bca67ec4c70a6615521a1c38306852b0e6658ac29973005465c4cef85f612142a2861f0bf2115a676c1911af5333e225844505d2364a665cced0a3132fe677851899670e0c2064cb18926152a647c3830811322e1c1851097472e8c1a04c6586f612fc28b4c53808602322c5c2d50b152e8e057809d174530ce20d84c7094d2fde2888513042e2f4606b8234974708d458d4b3985de1122599c47d1bfd2cbe20f848f08892c6e1b383730a2d2c161b3834096070b3c1b7834095e330546068313180d2b0e1b984f69533089c28b4a7786ce0e42537c4850fc51c8e0c9872294db0d1c1b3835694d701fc1d883b3059233f2534cd5d0815255e14e895694c30a944ab4a5d9c12112a522c187056928fe0c882be946714dc152855693fb0b5c1a349d9883e11da49ec373044224f24d9c2d70592110a49ec1ef00520d1a318c93d0c61268e2408dfe82bf06140af499d934613144ce49598986131c4ac499f8986131c4cf49a198de14a217cc3a70a51018e03182f893130e9c08c83ce8aff15fc0a7495f89822682315c62b0a89257618484768807100c4af40a7814e00aa4abcd85188524f630d854291cf13146f7417d82fa02c2335c053199d12ae6ba84aa8ccb0884289462f8c5e155a2acc5370ab1006623e80188c9b14cc561464b819a2622324ca6f14c116560bc859489df0dec27740838062020a323c31d14651816302864c816b062405a42b983160ae231cc2a519410c060c183008bd7014c2f54637843e32120acc18902b1179e2588c8e8b73087462945a185e20ec22ccc2210161164e0d481d68b1b037400980271b4a0bca2c1c1a903b5160629382808aff048c68f8150800b032c0454003800600122bbc3f51b8915d65fb8c03094a2ec22a8ca6b167102a60548b33165d14d629c852f0a6a274211cc489047113be18d8c1e89db100c4ae84c112c5100e26284c312ad0f8e20f846e82831e8c240879c80c7018c0a042f9948e018e0318af0856f0f14140423b8f3608e624687e684230efc65841cf835607220e5c39d07b5070e0c48d9c838314a430a81a18856) (q (ReplayFast.packedGroup 6 0x228a400c89f126e0a7447d47ff8ffe219c15488b48fff0a9414f88568e2321a41528ad28e131c24400880b05522092384c7ff10120a7440c46f98de61c2438846f38de61be242dc85b1201219643282a91165295e52b81fb03ee296a52bca5703f22c027c2ce8f04fd3e0e08d83c89f03005c1854f2b87e2332278ec4cf1e393a760ca840a8de71bcc37a4dcf9b9e1b6242ac29f054a21526e7c1930f05326629985da8b2b04ac2ca48e191c21e9210bc217046924760ec82848b6303442d848e1854a3a72444c88911c20a7448e4c1f9dae13542894ad3853e216251bc31b062628da55ec31f185529ce59182ec94a3096c1d949e393c617d620f84d70bea11ba4f1c41f09ae38044f1846e94270a1c6d046b78a463caa356c22f0ae5194e35686528d6b310c64c8c3e815302a455e46ad8d6e166c3568a5f0d691ade3578a5f0d6d19861728ef28ca7194c339848d0cc1283607f8da493f713c42ae49e3883e11c404f8095195a35a45978513199a356c035819d029d19760fd81f915a517d6051802309ae184418444bd80fe01f425e45b38a4a11ba0ffc1ff03c617d42d9465788f20c7460f46538cee284c32b89e30ca61974050809f053a0abc4fd8a0d04ba29ca506c09f012a373a4fdc0a1013e0abc32e8653053a025411a86490c9d278e23c854a93c327ec52849df93c228344ef81f713c528360fc81fb1419192603c807d0c913dfe03f807d0975284e23c8cb69417028404f82ae93c3278450581fd14253d762138f5c9efb028404f82b49ef736f46a383529c430b947108d9e9ef3122c2978d4e9eef009c1d489f387be27cc1ec432f865e0f9c1ec4e6980fa01fc68a45db853e39a475445d98bb617627bac5311b093dce1fd8cc89ee30e247b84deb9bd614427b8c19708213dbe25084709edb109c25b4265972a2c3c1328be29ed7109c7b4c4e1096d3d9e0c783fe9cf739ec7394f65855a047a7b1c2d507a20d1a7b0c27d0502062c74d8dbf023d3d7e1ce83b303870f7c0e183d89c8b391415e42758a5211dc0d982749ebb13842374cff802a33fa13ac22304ea075a7adc04101193d661908bc89eaf0b941d84eeb9dd600aa781c4d7091e3c0c2884deb86f237aa7aac4e10ab93d4e1fe856091cf13842384821817a3d4a40fc825103e239c4104f53817e030c5024f4b808636ea5bdcda5166301241d84b25855209041494a6386f23d2a2b4c42716f506fe5988b2514c5038e2d28569037d037e06f80e307b53d461c183509e9f133c6b54b3182d2298a49dcbdb08a62e3a45bc07500e62cc2434c93b116e0aa44344e53835209ec6e94b2980b6394c2784ab386d20c3a2b9cc3f053a15ca53acab3164129c620480d50815299e533816702c229d2533ca6702d22ca2528ca7114a12af65298abd02c62b3255ccab702c62b1a538cac902c62ae2531ca7102c2298a592c16716493d367a687e70ff211ec3f74f4d9e9a1f9424087e29e9b11f424387ec818300c40fe80c101053d2e11384f29e9328840968b0c9e8f06cc0ec4f4580460bc27a1cdf503d93d061b885fa9e7f37d4646400388a6000a79ec0e9024938ae1b38e2a9e770ca41ec4aa780263cea14ac241052927ce0c4815693d706340914231954e27cc4f541a5834a07dc1184f3b804e0bc22dbc075040607dc2db4f39996a1042698c0d100dd087620f8491088906c60d8821d03ad164e2c9803d0136019a08ecf1b03ba03a4055811c830b03940c2436f8246048404c8d30859f0dbc16783108e4f24cc0c98726888f3c941ef83db088e0b2471e4f37866e0f7a79ac3e907b53cce06e81209e6308940ee4f2f8316048a796c117029d1876296861c9e57135c2374f29883e3ae45974f2788520c142394ec1850e090c7608eb48aab14b426385549e4b148c1ed83df05ae38f2791c55d07ea3c861b8833e9e3f13142408a7e9e3b109c2384b1b9636134c25a4eb5850e3ad2593c45508a22fc229bc537164e328278dc1b303b50d762328c5e85ff033420842c586ba0b1417f41b983e207b40dc84b4954f04bc0968aa69e33108425b4f1789a2144a78ac4d1096d3c4e5c9826517bd3c46142829b0c55309e18b8c26825304ac0948a089e1f090414e82669e1b388422443438686161249ec46d1d1502e6259893c810702e40414de580523792552c0771549162602985889e17157411385609e1313ac2af4f078a1e127a782c2fb17dd3c0e70084d7195a123c69285129e0301241774eff8ab6103266fc0d519bd3bf60c0862c9b9f0a340cc4d878aba15841138dce9b0b36142a044dd89ba361a6f5c21b1bd53bee1f4840c997f32fc2884ef995be28840958b0c9def026c04e84f29deb12dc2dc84769de701e403f83549de301ec03f83de9d47181451a8ea3148d3bbe08c83cb1d5e0f22776c11905013bae74782f89dd3044c1404ee78a4e09fa772c42305c6110a771c44b088a108c17740a78142029a4f9c12f025227ca770c3e108151bce14f86f296eb10845918b7493df063c15a493f9cfa051a480c901127d26d621289ee8a6b14d44da4ec1835232a26e2c2430b5d2aa626a8ed70a2d07fe0f181fe93eb0f946e249ed955228044fa89ec9d7f0bec4dd4eb783ee0af200ec2e300392dee26784b696eb3a9c75f4b7383023a5c0cf4a8583c23ada324c64917522a140fe8b72950f) (ReplayFast.packedGroup 6 0xfa42b045e99b7611da2f1cf570a46367a193c47f05f614e42f685f30bd2178c7d58c65064d2efe24f8d78827b04f40cd45c18312056a2bec29d0b823592119c2c7177e0c2a041c0830afa08ca4f3c2c70761057e0668cd281d70574076802701d6056c0af80ad0312279c0c38e9b06153d160088f449dfb0a7c6734c9f87da158477e8c9e9f070fbc7c14a99856a086454c42b386d20aca673c2bf19ce150a077c11901dd376e6ed87849f7f3abc7064fbd881604f40bf8fa089c7138c6b54fbb9dce088c2c04afb940e04fc57d4fa194e206642054f8d88ba317a770c1911dc1359614e829495fb0e8c7d04acf959e04a457e4c919aca32440ab4f778072229469883569d370b141424939870614622bbc3a307ea24e42bb4e49858a0a026ecc561030e18b269dc1871ac9200621084451646324a3ffc7ff10012efe1fd8dd881d703ac0ae48918a6214ac44840fd81ee03f401546f981aa1be24e0c48313810c0e1b0830293c7123c4f145f5891e17d251bc319146d0cce1998f7694df060c69d48db94de32b213dc27b177d033e06788da9c2b01fc7c64d5781ae355a531c55b14c5239e21388e68a6b14fc29a4b7b87362dea6f2c0231bc933be1218e489947092c74d4ab18a5e33ba537cab11c2914d62958534849309247014599891629ba1bbc4b509760ddc2cc4047808e328a51dc04505920d34178468d8d1a28ec610400b80162fb25fcca211a1a2fe27dcc22303b93ede7548ce71b213ed614e8fb08263041c09843f787ee33227d9c1d303753ec6120853c9a3f3cf468f83b29bbb37742a04faf9b82227c6c546f986da1be2622c193188a339c7544fad85ca35a27d5c41508fe115a53aca750c7128ee51d8c2a93af0e746ae8cf493ab29c41c7840893a7104465a8148939f0bb4179804506a527364e689cf098e274a4e6c4c3098a27324e8c9d113ae13044ea40e3834607f401880e282e705d40b98e1a9f5335641ee4fa789c235aa7b2c27d1eca0a027d2c427085607ba6f5c33703860eac081804900822de252cc4bb096a088427a4a579bd61462040c08114ae29627d1c39d1f430f9449c89f48b5316a42054e73879603747394f4784fe0a041118f469d73090c75c45ab848216aa7cfc3f507463652099cbad0a463cda028c05300a204ca7cecbd10a213ca62ee84ba9cc3118c7984dd587e22bfe274855c8d230dc434840818102295c57f81fd160d36ee6a583089b6f005401281029b33088c6934d5181363542690c025005238e466782f299db012468d408b818e022a66fc0451a3518b63168560977f062c6ea4bbd853a0aa44854a8f812a027c0ce4a8988f211147a64a83848637147304a15808236ea044c0c7008202223f1cd4b06191c9e1d583a918ad1226393819b169911ee244847b09061e6a244c79d09121f8a4e0c47f0fc926fe01481ed03e6088404b49af866e34b24d6c4871899247e50a8bbf06422ef2471c0250026072244ac4951b6e012c697485389a2157a41ec29d03263dd226ac4d51a4120e629181c705d611223e7c2e7076d1f16121828701f6098228ec243050e366213bc2770f9514160c9851c84ef14bc28282770c221f12098c547026215c431046bb88520c1423746b9808e00f40a646a384860a1c654427784ee1412350c26d03a60be448c429197c62ec41488b368c1f090c794460984b63692282c52b0fa909de3e789c1135a135c13b860f137e12fc28d86a10a0a18242fe84a911d6078c41e46a1907a08bc492469386ae0d4c348c2c9068d183e27484eb0a5e14c430786bb0d7226bc44a83ed1a720ab4349460f89d213ac298860f0d22218c69c83ed055a1a8c350869394e202c2348c60f0a5e247a307c4eb0a5e183c3488d3911c51a4629788e30ab6102429888530d221a4c1568cdf193d183e25f852f0a362a0c1bd85030c12183c2fe85d50952078c544883919da327a544cd3910712a0e25f840907da14bc28d85470c3217f425481e3107126b629689bd0a5a14bc4d649c18a5e14b44e0827709ae26f44d6c9ad124226324e0c48d0f2d1f3e270852d0f9d09de13b89c083f707ec5478a8303ee2a227c9ce8b096d28ee346832114753dc67958f710161017602e8f92834f08240d34f499e922d327cdc39b1ead3e6625f8f18888f35e42234ded83c62c925d6c33709752df61a88b778c1a0d5237dc52504f907fe260841b03fd1be61138dec8de71bcc37c82a505521bea0fdcb77175a07ec5be4b7783fa07e45bb4f9780b613d41b984ba9f2b026c0eb4f93835224627c8c1e30ec93e3e12789189f03085411a4dcb98ce372c7c04f8d86e6086c569462986b20c4c3144f8b8842112270bc2211c2d3e2607580ed058932061ed8346858b11ac2944111822232041624f8788d214a26c9c2491b26380a7b1c24b1d3109d60ac82749c5711940ec410f9902043a181c3bd06050c461bb8310951706a45454dcd80ba09e4294861501d231041d64cb981ce3a62580c4651b960c2a569c059019e02c252dcd4b18b1246630a8dcc9203063408f48fd813a319a46dccb918cd22ce1b88f629147045413f41a780ea069a44fc3491c5516b62d681cc89bb02c426e8cc906d6145a346c68d146a0c6c612468d86260c5c52041bf837e1a32434c2bb1685219e3e1829f0ed1215e48c829f11b5206643488fd053a)))) (q (q (ReplayFast.packedGroup 6 0x9144298c8d1e29290e1c18c8f08220cb40638d070be628f600b8c74946f109c77a496589a21572497c8c5090e232243cc0451a0d1e7643c848710f515ae2b5821f03721a0479f456b9a5a15ac78a447d88fa1e72483c00f09a2144478b8a910aba349442948fd88f2236a469c0251c9d1f9e7ae8c631f4d1a0675e8afb1a6918a61f6861d0c2118962af8df50bd7139c0f645e1811a2bd402083b68bbf023457a80431f1517766d383d88bb30cdc6be83dc8ba3127c22245c5893e2c8a2d9c00f0bb9167e00783e9149618742c44593832e3bea2c4c3e90ab915d661185d11c7d15ae2168f208a0707847cc450183a611c227dc0d7198913be06e811e899b32e408f44819b4e0f3a1b7c48106dd11fe29383b6877b0a7475b8c3e86df14b42608ddc86b33c4c58643038982140a16ec42709c211da161c9dd0a46365215dc0ff1b6109d63d187e708fe1fba103c2071486309c616423b8a4a149c23985c50b6508e625a84bb04423d0a109c8bd0916234a106c48b0edd081e2778a371479080e1728e2283f303346b083b882fb1444289817d17a1077e07083af008d05f604d80af071a332a0bcc425035211120bbc2ad1ea5050e0a1816702c62b2a0a1ca5302c229e2087c4fb0a022f5207bc07b02f9033e54b8169169d01860308e6f04761f92030c7f904721e8a02ccb01006600fc163805918ce01b404e81430616043c1844059858e00fc02c806102ee033c0e98c6700da0254089802a819f00cc580803f058e01840bb810b019e0dbc1848137015a3cf41d940cf819e01840bb82c7007e2c040198059060e03dc0878067013218920bbc03f058e39c418583c3015e027403381170366077a030c03f058e2c04019805900c205dc7388eaf0616028c05781df1a420e6c1e44177914a0184067803f160200cc02c88fd01ef0b1c085846d06120e6c08780f7036600ac543807d00f2194c25e81fb0aea1a02087cda50217383c1794061807e319c163803f00b2025404e8e8f06160c240e9846b0b0d00ce02c803d0352319c7ca8095013602746f98033160211ac08582c71d1e161c1844033835200f47ca8c67013637cc019846308d201840874171862a2af2087c03d18ce016404a82431b8a336c00485291882034404e85671d2e3d7408586931a91042e01e8056816730a461783131869018602c803d0352319c01980951f2a026c6f984690486161c6e284631b9a015e22181c880a709e408b8dc51b9900ce66d80570066050c5f7403380ae159c54e806100ae081c101803d18ce026c6f98cdb03523e547e6845f024e098c059815f00e200cc5648b6301b20d6c2c4817702f205ec5958b5104ea2d7a019c06100ae081c029803d00d6319c04d8df31f9a2a2c10180b302e205a45768ae715b20d6c019856b03f216e456b406180ae00f463380d11855015e01e81a91f2a336c143803d18ce026c6f98fcd0ace03445458057152600f4633809b1be6336c0d48f951f9a057c05980d104c6117c1018a8b040e015c030812700e2042c5658b6b01b20d8c2c4817702f62d4c596827516cd042e0388cdb024e06a401e8f9504c6319c06880b302160d8c61b410b82e2162406c8adc80c301840a18bf880af081c101803d18ce026c6f98cdb03523e547e6844d024e098c059806b02be159c02b820d04260c4c314810f0bbe178463f859f0216050c54a410b88f2113409382630392294c2488d6901b217ac0858a7d02f213fc2668e1b12c9084e1068567153508360d4803d1f2a336c0af8c670166026c6f9844d0406081c038820d06b2049c1318b5902e2162406c8ae902862fa2106c213086633e202bcbd5168a2a345e4817100e20c4c02b4207807a319c04d8df31f9a01ac10682071611084e0198313058618a42ec82dc840f00f4633809b1be63f34103820d007a319c04d8df301a2057c66d8061163e2c6427f821302862c32109c1a90392052c2208d69199a0aec5898313120d083601e8c67013637cc22f81a91f2a336c068809d01320254035815f00c20164729859304f2045c74281c91b8a11046b48fcf178230042078bf909fe24ba103cb1519b6057c2b3813715d62a740b48b5c8407081c2dc806b0426080a103c03d0352336c7ca806b020a002410381a91919081e101820d040e2eaa101cbd504062ee2109c06b042608341038b071ca62ea2087c17b077a043c1814b5382e205e45a94afb87a20dc475e44cd86b6081c27f84cc82230ef408848918a5e224202bc2c300ad161e7208eea85770aec57d405780ae0d8c2c34fd39d663f46745855e8013090c0044dc58a520eae1d583a900550b5616a8dc49f9f157c20242bb85762c427e6c3e319f13f2e3fc8743045e1e322c9c13f04e6164a7e4cfbd07913f1e20881830811138e21084e314b12cce1d78c6e8c3b158420586f90811069629684c11666268c30e8ddd0c3e06942b780c30a053f16056833e9f870e2428b4e3185f627826e5c5b9198609f2580cb0108ca00a46e5809b03b1226e6368470911b21d444d82fb111935d604c80ad072131266218c491465268e4d18d751c613efe7df8c6c9f2b3e546334fc18a2e15740688e8c9f573d3424bc49717fd2c9e6018b271729197632e8a5293a330dc27e8bce939b27344e84e9b870614641a980c90be531960c985da8be70d4c01683508bdb) (q (ReplayFast.packedGroup 6 0x14a007c04b083e194c23c800f135b3b94485c90b1c49003e025841f0ca611e471c82ef1b4e0b1c4db80331c6e31ac007826d0299147630782131ad22cbc025841f0ca611e417282e11c4a2c1c0e98033179238dc6e689ad033614724f3c09d015a06724d6c2131ad22cbc02582e10ca611e420f860f1c4a074c0158b07006603845e48dcd050e0532307c2130ca6183a4aac2ad15fd2546645838315863a6a109c21308f9253e014801703911e6e1cd83ce86e3072c1b881c28b3337ec21784b688fb166423e85990f3525360dc84b88077052c0a7803b18b9070e1ce81c292971364183846e9217074c42b490584b60a02481c3af0a51233626785108d7710ac35d487d873a14a242bcad710d504fe13e813f05091c862b485b91e39154e47183ac8a3b31bc280c9e90e410f3600b8aec8427154c1e6887104260f8428e865308f214040e9885706ea2332109c2130aa621f41ce81cb1b1609244608a6a919b1aec237485783a6194c23c86bb151611ba35dc523085221bc1d94553920621c425f84d71192376c625829f10ad140623c85528427084c1f088710a3a240a109cddb10e238044648501097e14ac45e840b0322176c10945018d7621c41e684790a0121be080886e8a03322c466850092070f3443884790aa611e45fb450188de14041cf89e6919b148c21488c10b4121f64a987d789161f5a43bc35119be0d4a2a9c47508e210a4280cc590a210f3643883cd09ae232425f8ddb18960a7c106c20d0ec90f362808871079a0f8428e88710ca611e42a988db1191154e23c83cd10e22fdc121847910fa11d228ec4bf09ae017c46444698a460efc23743cd8d7621c43298e010486154c26d887703a611b42348587079a045c143851d01f61f1401e893e879b0f34139889b833621ee6e78b4c90ef21c425f82431c02232423c8c4b05360a1443d88768aa711e44388bf708f221c470088c90d761a8c44d819b1b9e2dc45b68553169a09c45aa48c98f4a122c3f448c79272032419648c588da0f3235dc871117a1e9a280c4790d76194c5bd8da501f20684280802a9187354c20848ab96f622aa460cb31076522f63298479117922fe64a8410917b0e0c6478a571b35215e42b848b117d22ae1788d4490fb0f841e28f1090f7148c1e1847290ef119c1e34047808e0eda43accf90c5521c629f806090df03e4015485d8a4611c2426c24b1dd11c660e984728e270a7c62546f787562a0a315cca31d75172e58385868b53239c2acc5b91ed50d961d28bb8852b05ec53489691196255437b894e84cf0e6c2d48da482f705ec13385590b960d946c888c30c2e0a544a943658ab229a45de8d910c56185c1f08713052a0d9448247139156362453045cb94d21e922acca6910fa213442e88750ab23aa40c88d9b10dd15662e58c4713b60f84647886e84cf21c41338d910c32170c45f8ce31206059453043658ab23b847db417b94d20d940bd89691196255437bc87b12121c4c0c982bb0e310a561548c4719ae32841f086f705291c4e53a857d07c21bde0a981ca82f7018437b817b06ca29a45de8877177a22f407f85431c3618641f085c3052a054c0e58905107a1c4a45ecbbd1b62150c30c85c3120a1e763ce829490ef21dc30c8cd090ef170c14a890b0f3b05947ba46f786ca29a443b879d177a217445e80ff0dee064c66748bd9b6221ca0bdc36514d22314464817b119a2ef44d68e1b1182130c1f088bd073a36544634949836211c21b2c94f00c2251445f82670a56150c30c86170b86311c438894d05522c9478f8dc303c225244a58427175a2502133ca6912a1069e15482410a56312462189570c32185c311855902ea170c2dd85d506ca2c941338ce9017e069a668c5410a8614c443e4ccf90fa21ec673885c977b238442e88e1177a22aa54dca9b1ad533366fa81f294d329a43cc4cc587fe18b265cc3751b7531fe1f98e9c8ad7214c2b5855c96532ca42af4c7587362ee2638cad7076529a63c98797073a36c479a83e914d1315e0c98c22988303fc5094c37873a3cd2617c4e1012e0c247ae406980d20982616c46308b63d82615c4e10ac9309e04e80ad03312bfe1f9856087f70fec57f4c0185563c225fcc61d0ab924be62a8cc30ac917a62708c5482f724bc4654111899a0a1206cc5230a4e17a2029c17b01b20442007c00f00a5077e00781de876b003c1da40f7801e03da5e4c00f1b890eae00783aa8c3b003c30e4587801e161a023c00f008d03f600780fc86ef003c1bb46f9801e1be252bc00f14ad2f060078f288c1f003c3074727801e1c9a350c00f0d41068600781a09773003c7314ba9801e3a7a541c00f15052dae0078f7089ab003c26a4b67801e334248cc00f12312d8e0078f8e96bf003c7c244dd801e1372435c00f10d52d4e0078d8c96a3003c7814a87801e2a1a595c00f19dd2c7e0078ede962b003c75c4b13801e3a4a584c00f1cc92c1e0078e8e9603003c6674a6b801e29aa0e0c00f03812bb60078de495d7003c6b64ae9801e35ca573c00f18e12b760078cf295b3003c62b40b1801e02c2015c00f00552b5e0078c408c53003c3144acb87d23cd473a83dc935f134419b89af03722af610f8852953731dc23b4a9389a21622546c2711e5d0afe6b2829d02ca0afa30dc61b0a8d2a2e1218dba94fb3b742894a798a4a) (ReplayFast.packedGroup 6 0x91443787cf1625058659e8af302c22dba107c3e91b0e3bea0e6cd6502ca255a087c10f13a100362dd81070a7a09ac0d1820f039a1694006841d072e1482451c4c31891223e1cf8ad890d30e841d9485d8e6a08bc3be481d844a05e40eb48198e6a308c3be47f3801e1d723ebcd391b0218423ddc96f090e25d2279c36d09e51e7e1fe855c8e233be43798bde8caf1c4440c42038a5a080a26dccb50895069e23a8b03034d08362938e7a834f21741ec405389b611d2023c1a70b0a014c3c881a708f2011c4a88c8b09be24e41c18c95046a32cc77d88c6808f014c1068047128d014e24281a700a61eb2101c52f0a62223a023c47905ca080c22580f9008d014e45e81a700a5083623e81a788f2069c106800f0a7e0a5470e879082f714fc0bd447187d234ec2b0420d88e20832133c3ef04cd191e32b864714620c7c51c479b943a287c18e8bec88e3069c329847908e235a45978ee505d607144378c708e83369445583051ce5172e40e893503c622d2238c4710fad155e40e89351bda22d2238c48b117a1eaa0d3c793034e0836007848d0f161d043ae87f307c61dca0d3c20d0ca62d44226800f0efa1f0c3a781a70ed1103e2c7855687c7078c35a420d8a7e0184106865311f9084e0d08470841b23242268ddb001e14fc0bd848b041a069c3ab400f87c6003c109865308f23b9412181c5038e21bc56b8529087e0ed21f1c4790426003c2228523160203e41d943cb931a25545b5417d984e103a0bbc2e10885017615688a2801f05f42c28177001e11e42e5805d001e084c23c81770796090c71b86530e4e375454583e31ca211e46ea8a8b136e0f8c1218e370ca61c9c0e381c51802107c4aa84431b4e3734584835304b22bac77f827e80bb05f402e85848d433c6468a868989ca0cfa02ec177001e11e402e85cb9f4e31dc7ae423381c2040a02ec213048638dc23c841f02fa05dc3298443079e383c02e80f301d208cc13785ca84671a8411b80090f3e066c11945cb8f3e2eba2d1c1d304f90f3e20f89b7058e3892119cbb310d22eaa0bec2130ca6003c5a887ba82ef084c1e7860f0b0a084c00783cf0c1e0e6c490865308f205dc7b9898d1dca08cc0d685cb0886168c4d6830b02fa04644c4855b14d5172e175843f0b9508ce23c860f1242112c2228b0105ca08cc292842502321e6c57689ef0509183e1cd841f1d490fd65948b1f0abd0f3e109865307ea1a241fa83cf0ca6084c5b6847904da110a1fac3f5001e0f3c109865308f2112c222860f023209c45a980491b41183e23c8445089608cc70643f5879e084c32983f50c1e2db621f8b148c1f1614109865308f2110c2118a6b02322b621fac00f079e16142b083f51a72157c4c6821308f2112c2228525084610945b68e8b050a183c7718f01008a03ac09e80a8963f08941424b0d874e3bba307c479088a183c2918eee93df156c0be45a38ca611e402f85190b460d5a4c6c2ab09be157a13cc2e304f1242e1728442801f003c2c2800f12162634109841f0ca611e477284431c4a074c13c40fd95ae03f24c6c2130ca60e6c5bd85850762107c171886a929730cc1f08f3a9217242c00785848f3f252c24687311f221e7a4a5ccd50e81242e1098479083e11140e282430ca6071c5e4890b091a2512485c21308f2107c22281c50486194c0e38bc9001e1f42466cf3902a11a863bc848d0f151a2608c89ac8b0b161429f81408b0b123424287ec89030a1c4268ad8879f084c20f865308f22c5470743cb883e1a2213cc41f05d6215a07ec0fd0765003e007847904f2332c45f851884f3003c1c1821304f20f2c2408790808f11e477286530886148c02343cb87020e2423c8ee50ca635a4597841f00962cc4058890b074b0e6c7c1427984260f2c0078279074a0f3a240c4850f590f3e4a0848512e10f2e45e800e874b194c6b48b2f00960e9401382cb15050e966b48b2f0096107c32984791c4a2c3458381d3191624e474d8bc9099e13642d1834284f3084c007865308f222f41e7821308f2003c1e58279117a0e942888519161a108469543a58426003c23c865307060e941e7c01708462c5477143a588f2084c00783cb04f20e0c5868421160a357c4a08485131909e623c841f0b0a3c9c1d282790a510f2e109800f0ca611e41e783cb0a3214443508cc1090235e45d689ac89030f2c65f895107d61202350cd2f1a550f2e1c183ca879f194c23c8d69165e107c59885851e4e0c141d286a1079e090c4f7827e8b0b2cbc23c8bf50a32168c4668d690096107c4a58653161a2c7c2c28e9a97eb11e420f8b311296194c1c183891b4e2c3405883051ced2eb62108e8896e337ec7c944d389a617ea5b6c42503b21bea598c4db03aa11c21e5cda704da0f2c22182c7161b110c68e8444801f003c02987989603194c23c844b088a0bac5a94aff8ca611e45a9891908852bb67458bf695bf3d24561c25b13d129ae2928425050a3a2c6fc8512935b2b642118b148c1f194c23c851d88960b84580414b829a057c0a544899dca0b941018443084a03f2136c4231f7d017e1c3837f0161014e24287d8801f084c32984791ad22cbc20f804b0c1e26b430782131ad22cbc28e800f0096107c131847914e60bbc6d38c8700da0b1c08189b707c638dc25f826d04f212245f78bf514422b7c586805f063a))) (q (q (ReplayFast.packedGroup 6 0xbec3f743bd877a129c192831f1435129e511832117d5105e3cd84a68017002c20b8ca7143d130604a80a30721043e0878c3b17a613fc61a44a794462fec18d8bf088ff371c6f4855c88fb041c3e4445993d615821f1c3e317d111364ac89668873078c41a441797ca0c4c50d440386ea0c2419983fe87c7288418b8bee877b2fec50f832317cd0e56201896286df2d4c5838dbe86bf3884172801d14da010c043809d01960d1c6444329991e0e0c7a88fc719b10b066cd838305823f1c303430392aa297c4c68b6a85fb25541f485891f520dcc1a08acb004e055a16dc9551baa3004584859301610b061c1832d191d0afe2d781a110d500de2978d66801b00dc006875a854f021c0098156801b003401b874e801b0a9c01b800d02ee0aec44042a7801a00dc3a782bb141a03fc1dc82d9112621cc7bc888a8543338404383850821041623f8260806f00340828037054205dc3de42a1820a00344b982bb12fd00de082800d006e266c15d89c6806f041429882a1008e150431185d50c32170c2f7800d054e1ef407f83b905b200dc21c42a790660aec42042a1820a1e2214cc29d0f390a4e0f189a282ef03fc6d14105820a05dc39a83e30ed109a620f8bc8820b05dc298800d008e03fc14c82bb07720b646a7810505ca290c1494105808e03fc1dc82bb119e14c42a086170b76090414e895704d2064408289d28533003407f82991b4605dc02385310a82188c2ea86190b860afc4684299801a03fc0bb8047053223cc1f18842853314c42a08619082e353c16c8dad076e23ac1ca85aa852714c42a08db11392228c4e58397107d05de0bb877d001a0aec07f83b905ca2442061c3b9018607e446641778efa003407f83b9057614c416c80471a9e249a061c3b302a205341d081950249024e0bb8ad90a390036006875b001a1b7c0068093001a1e22049c047107a1dc201bc3bd0ee1003600686c9001a011c04980370126003429f828f01861d543a7874d054e0b941c189d119121d446b4803918ee1d2c3ac82fb0015030e02385470c46175430c85fd0bde1cac3aa87570326105c2f88db905821d3416c81f7070639641a84093801a1d2201bc5470c46175430f856f0eba1cac1178e3f1c520af425f8ab50ec1003604982a1001a011c01b400d801a1df43bd82e50bc60a643c04051820e1cda006c00d00a2011c36d8785018614c42a086230baa064c611873c818720f447c400d801a024e04986cc801b0034023805101860a4c29885410c4617540c9881881871df4006c047001a1b3429885410c46175430c85c3057e1b2a006c0470542003401bc5310a82188c2ea883d0326308c396400d8a62150430c85ef1b720b646a285310a8218642f78db914aa00dc2fe8d77082e185c32c877f0ec6030c00642a1808e01443c58293907a1dca028c04700a20a4c049883d0ed21d9c3b585e305ca0a6612f8dac8527011c29885410f0618642e1872f0efa1d8c1208ded03c60a643c78153186e1e02116c2e31625024e36583e30d8d0146298804700a2150430c85c3012608b4150883d0edd08b645a85cb0aae09041498937053617b4493409380a20e9449689570edd014629880470126310c6a786190c460b642fe85d500a208b43d389d107063d4419484a7097e145c1158603019217244558d53010e0bf42b1422d86062362028c0470a7e0a3c2988d4f05b20d7c6a2817b05b6011c2988093189e310c30c85c31a9e0b641af8d45039a188c2ea86210ae217f427c8051089a1bf4116880c86bf024c02385311a9e0b641818dc111d50c0e6e789568127011c049877c85fb3bec51e42db93a20e0c7a8803918ee002c1898317143d024e29885410c3217bc6dc82d90f0635142fe85c30f0236b40e180f102020ca425384bf012627441c18dff0a2d024e386809311590a9e7cd8fa311010a8e1cd8740834b16c418b8a228263354457540c38a82187c2fc841b0982116402a856f06060dbc06189a30262185c2dd8c4f034a16dc1538fb08263106c26482fd08ad024e120881b121e078c3e7813080a305ec02382030a82186431085710c4617541af85c300a2024c150c6eb17fa1c0a049c41b008e20f40c9850514c20a6c47d88e508fa23b2028c0470406150430c86210ae2188c2ea835f0bfa170c2f78a551b720b6c16c81cd00a21c0437e86ff073a0cbc6d6838313a20bec187803904b6002a028cd770836064c28282c100a20a8c150809305362044384881308fb2ac41f48aae86bf170c1af884717fa23da1afc4f90bfa170c2f78a55039a2054382822d832614141608a6100a20a8c150822d03ee35c45528e56812708b40fb8d711cae0d7c04943a58e4624b2135c52704d509b620f826c84eb11f413a4267874a099a4e8c38306ad0b2e1658b329313278c5a845f58bea2d424bac0d514dd05de211817692df148c5954003863a000a20cc2431d690b6e16d8419086925465f58bf106262fea4a3c4051f4124d66078a2d062e30221ccc52507322c4a1b8c1c3068202b46ce837088e3149c2388f3491fb0e3c03148c98a5218541d78f00918f0a945f148bd873636945bd80f9177122ae16082bd03261bca3e7c165053116960958b1c8a4310a47204399860a11da006c2410b560e64006441d873a0fa46ec8f34872f188c2ea861f0ade08bc7228e3e84d7) (ReplayFast.packedGroup 6 0x139c0f482af031e2fe20f4c4a303d116260808c7485b7292c2c482db09c20bf2168c42709c2346423b82d10759221e1ce8db10b36380c437451580be1452356cb0906a510e646f8887123620d44d484390d59272e75f89689393255c224495196120cb20d2cbf117d606944a849c78a4a2c4c1748448937f267c55e86ea93572a4421785ea934f0054043494b929633f24c0cf0b09e120de41b84088dd713444c088528d130dc42c581c28d0f09fc480856089cb08e425b810509ca17ea321c6eb0d1212ea320c6410d0e190a4d2c31f14d1268e5338ab914a502260448a150821264e69b8992933f3154661855e864f0c9c6c1499d855e2ca23ebc7d71a720fb40568c50932f07b464680ab015e139c4cb499b83da32342f380ab015e265e7e78564932733742b04459951a11624c2c15b030e06242b04819991a087c15780291f890e661cc881886730ce427284b49303349c2ae423184622b044ff812b15ed25fe2918ef116a520364a48e67101a21ca4b3c38f0015258e1168dbe92bf082c1048b9892b3197456849578c2a013a4a6c52704720b24238833f1e8202b4316494993aa02b47d049378b3e290a49ac087019224b21a8ca5f070626344aa8f2b1a360d44058858b032e3bec1a349339d4629a233fca810cfd24c67be86fa9223135425b48dd853e244246cc02305e63bca19ac5b3066a00aa19ec02b067a2f0246bc4d107060dfc4298f670ab922161ff8d009087210c4374859848603d442c8260910725541f68fa090b3044c4268033029917ae2d9802b0b1612d42f584ba906f399c43942df85be162c5be43979302244441583970a8d203e2cd88588e271c4c30b8c470c3e15bc4074713935605c438988dc901f05c471f880f106239e441b48658a8e24544178397131d17b62f6895507d216241558d6f1f511eee00687bb0bb2235c44189151886255c30c85c310c9151600685451f3e262a2a2c203039b151430c85c3039904ce6b28133187d073646c8917039a2212489c98510fe244a486c91110ff20ac4c088cf10fe22022b5c4d10ad5227629f848b052921fe14e856c8f7724343dd887f0a8e18642e181cd0ecd21960b28d648bb30fa42ec856090ab227442a8864826707840a98132925b3a447e148598b6621f2386c42103761c32262c22f1c7e33a473684c510b124ae4c088cf105622043568910924f36f466084b486f30de42024081810204ac4ef490f94b63a8a44cc52301b211dc1ba8c2706d21032154c2a9125623c414e88988553243c15282a91161243e67888628d6b233c35a89108f7b0e3c43941298f7a04a44f8412f945a2d5c0978ae486432d645b28321140d1d6e3ad89e4862b0c5449a48ed9b7a222c01488ec915b24641304315862a289418e8c04862b0c8c18a8a268fff005c30346578cae216c3ff8d831c66378a439cfc70332104242fc873180d08b6175822c909f213c15482a51159213e427829f10bd23ee1ab83551aea03445b348f994ee0d5247bc125028d23d66a58c791c99228e50088a316910d667a4835888df3074608831d145d10e64d2843911bd05c60b8899f133910a6214846e872b2ef41ca8c1a91e710b419ac9bf0669227647a8933053a227227ac09b013a13d2476c42d0de923960688ea282e326ac4af89a6816702cc0b88c2506323082444ca2d182e0c6c607486191122146430829f054a2142110c4bb044212d2468cf8b150e08e2466c193126112966098bb3094a306a45acc0714560c8c60c48ab982a28ac18d8c0c91470c5c5a548a19af6070a420cb13137e2102445c30b114236f4057894c8deb3a5425a43599d0a0d6437a487394560c5c606484788c612da421c33d03852106292833516251c060f68700907f3dfc2c3469f8ca622ec61c869e866b0cd425d481b9326313c4cb412d94462d3c0968b0e83d32e945db8b1d167a07a460c4819958a1e7240ac4410939050624f814117fd2046182823a8eb71d6c54f45f18be2285a406c36b071d169657985a5148d164e6188593176d16c602585b08f9f2da418d8b608f7b2b3c097812d15590dde21083768f3b109c1b2406593c2019418b8a6714a61e740b18ab686cb0be41b2802a8f3b2b1c18b8ac8840f0d446de82068f37009c17947899632375c4fb4659942e2f3c18d8bca863f19643c4831f0642291a3c4ca41064630d2094c12913f11dfe26789490ad11dc62678a3688fb1b8c23e875e8ed71094224405195422f4c5c48b1d03fa01422b8cc291d4615c4523475b86362a723a8cc771bd2365a3a7c1b11cc23c623a0c04b05e111360508df2872b11341ca47239b8216ac4a9445385be2b6c437444f889e11442298bf2889f2e442278b968e1b3e2c5438d148e0b15a478c849c8e072fbc5778a208e033e5c25b46ff98ee11846cb4221844207b237ec06305291bae25b84b900fe16ca028c72b00a21b1a364cb6f148e04b458e4659985230941928a348c8f01241194621941e2e1c18d8b848c0f012417945f19eb22f3a2e5ca11173a0c845d045b794222e7c18d8ba08b63397417945ab9852291c7518321156630d22c9c4a51875005e0138017020515c61908c591869155e0238bfe89830e2c260809289ff0c2434644ed815e3f3a264cd4b18f236ea226c4ed0899081e3238206894f1b8c3e4875f094e041c58b44a78f92)) (q (ReplayFast.packedGroup 6 0x2d4c43e40c3818612647a687df01fe066c0e1800d066e3d6c54b816d169d030e2cd80f9018600344c3833315b2178a061c59b108607145df40b780a2030c0a580b70296030c02880b9009e063c446842109a20f742b88f8b1e2a0d24554851703da180c64a8d630afe36da0c7c4390185052e0618051009e052c12f85e310f5052e2b58141801a261a061c051131602e47d5804f0172014407c80ff1a22127c0a084c100c61d4428340518b3e052c027805101fe030c24e818f19163a6c2688e50831f241c00689768297013c02880ff115a013c061805101fe25ac14a849901f6346c0a585670c1a081a0a5c04f00a203ec07f80c312d623cc1868d1b052a12641ab838518ce3a8a028c04f04be030c0278051002e1ffc13a849d1a22063a028c0c3009e052c24e80511272322c74d8ecb1a7e13441a14051846e013c080814b0542013c061849d04ea3ccc028414b81861bf40278f5b020203e405c80c3046e12647a68507041e141c7a68499052a34440a582cf00c6316c0d2420f885e266c2d9820383f6193a0a5c2951e9a126425d84b509ce37a40f68cff0349030e061800d009e052c2cf80ff1321030e02780c30296097c07a80fb1cd235e419a874f093e1c341c184d103d622fc28b414b809e030c12f85e31b6e052c2cf82c11159052e2108f8b1af208841a4849f08223f1c43984d11aa63f0a061c0c30b3e141a061c04f0842030c54983dd1e2a20646808f4104be3e2a061c04f04be2efa05cc25b009d02de417888c809f013c05b8261018602e40a5896d0a8a26620a5c8e30296080c24e887b073a36b44f983490a32332c301806b192a23da101c5950871052e47181bd0296080c1ce89f3066e0d32101c8050fa5052e2ca8149930e080c48940b9818602dc13080b90292052c446415b8ace341c0a8414b89a210842b889dd0675052605c80b704c2071c0e280c309be2a442108f15076a07b42208c1e8173030c05b8261009e02e40bb8149037a07fc2c187d2829300342c1898a817302e405b8261009e127c0a4880102960f4c1c68f250b8905266d880b9816e09840de849f069a324c400801d0171030e05b8261009e056c061832f0706083c0a48a42865f013c05b826102b6030c4a7832f07d22a4c5d18d7e865f013c05b826102b61bf4061c1bd065e030c2ec834c8187030c2c2c7bb13210cbe2cf8c531e9a126411b86a1001a3b2455f874282b702dc130804f02b6030c2c2838314be235c1f487271df60f6c19781971a1203dc1ab84411995235e46b88eb801a1f0246bc42111ad161621c8a9307f300343d9415b816e09840de815b069b00340ffc1ff0ff1056e02780b7018609842108c9302b617642e2415b816e0984649804f07f2127c697834d0fa6127c2c28ae1152e033c0b3819502b62cda1fcc0b704c2324c210804f018617121eec9bf1a590e361e983df07ba0fe479e433b89a2108478c8d97039a0cec1c6488d801a26621c6c09b071a2aa20e6cc85136a07b205bc0b70b3e1f7c1018db10399221612c8bbe90f7141c417c49d01af134478b85111d96180c06b85c9110910e62b58506816f10e405b86fd8292141e00687d28293127448340b7816e013c21c81490c6d137e00687de829313442b884211f163c646cb8c5b1552145c64a81ed0c06358c0128125029102de21c80b714860e0c26884210a0d02de0278439016e1acc4c883b30a4620e456b825918fe26fc5b581bb09be088c2af40b7801a134421080b70706141e5548517192a366a05bc4d11b2e3c6421088191a023d0405b44398a0e270c28384390932013c4c8862d87660e7c1dc8c7f0c5a347c6a089d3028a0c0437e45078872141c402cf4d04062494006891311e6150430c85c3093208dc445880511d60a6444b48058406150430c85c311d60a64402822f111a2f32283c203009e003421c8f4d093221ec4ea898f122a150431185d50c3e15bc4178c230a0e06441bd841093ab23cc1dc8c7f052a222c3168d1f13a60514180806290f7003421c86a192d60ecc2918681077212ec67f899683ff1fd43f787430eea3f2c0ff443984b210e231bc00d138510e65df800d087206fe1d985230ba1013e14781bf009e167c44d45959cbe36b22c1c3371925129e5d88ae1161e2e54511859517c506fe03d8079012a027c0cc828f037d013e02784a68ae310844ea44a783360a3c43d43599a1a0d5a05cc6a11e4218dc05c8562867300744a7404f851e09840278027129e057400e8339115a0b046298dfc8673013c1478261129e009c09084230b0623cc19c8c930bf634bc24f8f150c6e32146f38cdb1aa20d62027c28f04c2013c2b888ad094e00341478261038e336c1868a4305de0f8c4a148ad801a10e22b8c04f051e09842b884a791c60484006829504ea127418684a68ae30a3c13081c5038e31c2027c28f04c2013c210842f039200f402580430ae227442b545719e9a12640c7c5710529013e0c7828f04c222b4471804e915b0a3c13089d5038e22b24eac56b11af235c78a8aa9190922b6649828f115a246e24f8d2e85ff0bfc43948ad859e316c220806d00c605020c7c28f04c2063c2918421085e0edc0f4c8e31159063e1478261031e07a40e488df80960ee20f4c28f04c2071c56b8528831f0a3c1308583004a06ac0e2812102ba3c5425b8f4d0932) (ReplayFast.packedGroup 6 0xe7427044e589ca139c4b644ff81ae1372273c035107202341ce83a102ba0bd4272c357035a17d46ea8035073e0e842728ad9012a1ef2272c08b0b3e06b42fa84e181ae137e11b8a81105506b60d6896d07722bd401a839d074205740d682f4887306ec56b438d9be60cee12c862a85eb066c05441ad806a148c02782430b3e0e347958e4d06760bd40d6849d04ea29a421c8d310b5510e6176849d07d302cc534433b85ea0ee402789551f42090c1c6898d006a148c266833b069a156c1428cff03b10bd602780350a46255426682f5071a013c4aa8fa10116263406b833b031d0efe4a78552871b0d5c02780350a46255426680d704860e847d08afb09760fd41c680d701160efc7a68499046e07ec39943bf806a0e5e027852312aa133424f82f508890e3630583be86bf194c1cb86b285eb071412c8523048618ac7dd81d8835b0bd44ab4035809e00d40d682431c060d7c0e4804b04b20fa21afc04f048606b41af83b3006a035c1c6819b087226347008cad09ae0ab41ee83f71de202c402f88770a2e0f5426f4439846e1372218ca810e690e360278243035a14a4213835f0766035c2cf8a43071a08dc3e9804708710e36027859f048614a40d6842706be290c01a84a0835b0d7c01a804f048614a427081ad129e0724218803d0086012c27284bd071913964e882ce89c3013c01a835f076612e406b8471097a26340cd84dd0c0608d464884df819202a226ec19b1b9e07de39a8b3f168607dc5a244bd935e20ba25cc04f01ae167c4aa8fa108e22634521833b03c511c624c8f4d046e10e65c48bb717a607dc39a441d82ae02a21f4c2431c06072401e88e31eca0fa413d868687fb13fc53443e9848614a412c82811c92117c499435f87660d7c4b643dd85820ffc11a80a309b90efe12c8eba871b3d3412b438583360cba1afc3b306af167c4b5434d893a144a19ac04b19f10b0604c8e2e8413013c6d0826f0abd038e7c38e8a806b013c12185291c6e10947e9804f048614a41d98e37006a10f421f8cdb0fc63a8c3c9403581c6013c21980d704c6066c6e78acd167e2d0401a8b428387066c0e18dcf008e2dba071c04f048614a42128e3707663f4c027859f0486038c21e843f19b61f8c751894481c7013c4aa859f0842035c7d080e3131a0b040458209066a0cee76e8d5315ba104219ac5191502193c5744209831e350c461408b81160014208418f95021cca071c04f0b3e108421980d704c6127c3e98047174a2e245db8af3006b082401a802e81af267c2dc804f04860c1429180d70356321464680ab0221035e0278305031e035c2cf819b01c606e4197cf4d09320c466e78b6e83733d541e88fa681c726344d7896509a22bec0dc40d7860a148c2dc831101c6035c2688c8b0ad5038e2dc804f060a148c4cb8029004a0eb41dc831111ce00541318f4d046e01b45348e7100c62f4c5d28b890c1a081469980e31541063e18285230b721114197859f073a02dc24f84e1031e2762197c523088a013c1218997004a27246cf856b0d023e9c24f4311893a138454d43059e7e1892167c49f04d729a47518d471349095e24c8220847f03d407d802a84330b3c10c422194d20c341108d0d016508862d58a6884330c4425c420f8da614143be4207835a35520e1c2370fea1d0c3ba8fcb03850526021823e81871e1c00c8784809f013c2bb804f0186052470083fd195a0abc10f85690a0d0526103814911d5081e06186eb10a6134410c821f1e32078e24e8f168293013c0618921137e078c006814883c71bac42984d104321c142894141801a1dd2061c0c30282013c006842709c2156423b8f6f1e32365c0f18207043e1e7c1574207860a138425e842718560efc2948ba9038e271a0f1c30509c23c8a0a4c5771385050602781410fae137a061c0c30fbd050602785770f6e030c0278a0d02820a3c0cd8dcf04ea12745a74141884239a44b1891a8187327c027c149009e030c4df8569001a266470089bf0ad200341f487d2818705240a080c31119070e0f18baa831f1bfc25041418292013c0a088ea8293063c0a487de834b166c20f822d10f9063e0a4841d0fa5052e25085a88293003402780c3137e15a2061c04f09c216a406184a082833d541f984e10abe0abc10f8f6c8187365c63b8a36809f013c0a080c30292149c31b83331de209ac4464149809e11c428380c38282013c122852511e6088403f833704d6262c027824502821494110833711e601fc13580c314f216120a0c14b0282052c0278527048e05244f9807f12da09144218db08293052c0278a79018605220a5c04f08e2141c0a5804f08e225aa0a5c14b0186013c53c8f4d093208dc1228471132e149c292818f04ae3d6c0fd882a831f0edc27283390e81052e061804f14f212642388251051e18b44b540c3809e030c129814a82db36a41af414b848e09142928527088a112417482e1150e2c4c63c849f00f6027c52f83df1989030e02782530186013c0a5888d001a149422486b30459052e53c8bbe8187030c129804e8187013c06184710a0d030e292894d1f1502e624f844a80a339a41168f8a809f013c0288999009e01442a2896c816f26bc19d404f80a202e402780ff1e6602dc0cd8dcf08fa2be205bc04f0172014405b81c30186052c00689af1af5052e2cd810101f2))))) (q (q (q (ReplayFast.packedGroup 6 0x28c04a8c6711fa1aa20e1c43f12ad05b673485ea80cf005c0278a130486019c43e89d7087e36b2033c04f002e284c46f8067009e005c1438243142609f4155805d109a055c0b681c1038615741608087033a02a20e1c04f002e0a1c121805d04fa0aac509806702da0704426815709e202744f38087015107060e480210772397c5fc815b12a105b600b804f1426019c0e481af09320a1c121833904fa0aac642805d109a055c25d8643043229a41dc815b0692018c0fc80a880cf013c00b82870486284c19c884d090207140e38177012a028c47a838f093e1aa46338062805306640544017809e005c2bb8067002e2484014825b11350586540864e81af194c06b414b8876191a049ce350f51019e441898a806b3e7428940299b4a005e01a825f009e024c4c68035048600a400b8db700ce076465682ad0172117c2328529046634445348c6f0022167c4b6864700be1a3205cc4d714fa236a033c161006a00a46db804f048602e4027803504861374301814a8053013c049898d006a090c07c81010052178c12d82df1eca1a1c2dc82ad04f6019c0b68e01110e0f720b6c04f0486040416f825b131a3d1c0ec84bd073a0ebc01083dd14da017c664856707f9019e027824305be297c01581b510fa3c545214029806a040407c804f0126090c0148cad079a2cbc0b681d304de21bc63c809500ce0bc45348dbb07c500a601a804f012626340b681d9004200a40d983af0f5226344aa8f2b1a223e8457483fc82db013c121803501f2096c75d40ed887214a2049c0930f72167c01a804f01da090c049816d035a005c2138deb134105860278161006906b63e9804710c902e60f68c8d017105b601a825f006a024c6db8fd3009e08dc01a80931b6e05b40f9816109b905b6076804f006a024c6db8017048637ac4cb8c6f0a5210842384161848625540a5c4ef120902e605c8284825b167c4b640ed81261e9a05cc0ab09dd024e01a8101009e090c04980b901da04b40b685230296097443a414b809e090c01a80ed079a024c0968887029605840b683af0a463ecc779886e829702e40a580ec82db013c12183b11c06114a0b0cc5503e2330c49780ab09d904b604987a881db02e404983848173013c049819b006a03e412180ed01720f3420f812d04ba2b64315809f0066047c7a48644825b00d407c804f048603b405c8e37075e381a076cf570bc6198444740b9806a040407c804f048602e44078688817300d407c804f048602e4294839f01da097456c844d0c5503b601a804f048602e429482cb089102e60498035020203e43588b528127013c11b8035020203e4121859f12aa3e8408f83f11a22024c05c80ed054236ec0308a69094230bc7518063133e0b2c0e0840719ea04b2076c0b9009e090c01a8093079a344407c8955023e167c11b8f5b02c2148c0b687e7133e096c12f8fb310de0254329819901d905b605c84a082c304042d0412d84b603b60fd812d0c7d02e60278243006a024c1e6859f020203e471b82cb02c202e41508a6c817300d47ad804f01f2090c04983cd0b3e38dc1658161133e097c26f4093806a3444027895501f2047c2cf80b90932024c165839f04d5024e049804e817302e41cb8f56817300d40278955048603e408f859f020203b429182cb073e05841fa80b904ba182c31541619cd22b647c540ed809e090c294835f16a5035e03c82028127090c12d8f46806b06b401a852301ae013c1218093131a3c5449b80ed1c0232b426b854511660ab40e9820907ba100c43e83330d6e123c0e48d2300860d52076c1ad0126013c12180ed02c21f8c53488a500de0e1c0594161809e00d42918093035a058411a8da102da035c78a89370336070a11ac98d0a46090c1c640ed81da12720b0c0ed006a148c06b80931e2a06b449b819b073a261424e827502c103b602780350a46024c4c68243071a03b20b6c4cd031a09c42b040ed806a148c06b80931e2a06b4027893702da066c4c682431b42111422482e9114a03b413981c393d21c72076c5230376137476e82350a160eac160855c812700d429180d705ce024c7b481c30942035c01a8523035a024c7b482e7046e05b427f80ed01260b9c06b80350a4606b47b4816d1315024e173819b065e0b9c0d680350a46174404980ed95b61c9a049c0350a4606b42e881c705ce0d5c19d809301da0bd4043809b013a0b044fd409389c2127c049433b806a148c2e881c5009e090c5b8833a86af013c173819b035a00d4121839d07420ee40ae82e5114a12743f18a6901520d3c03142e7835a00d429180d7009e167c4aa8fa107e20b9c7b48c011166139401a81ad009e167c4aa8fa107e2035c29182e71ed2300445984e7130a090c1dc88a514d212846dd835689cf05b4272c4b909c3007c01183ac89732c243568aeb08210b9e2cf803505ce0e5c1df84b903590b9e0278955035a3e841f882431c9a00d42cf898507720e5c173849d14d201b41abc063069e101c05441ad806a06b4291804f048613941ab8e0109ae056427384e1033615141048c530151151626b8e01197211da270c0350b3e0efc27044e7809e06b41ab8cad055a38044c68035073a0f740d6835709ca0ee472f84e189ae00d4104889886af1ea41ab87a9006a1394291804f04860ee42708259009621d2270c08b006a) (q (ReplayFast.packedGroup 6 0x206a049c04f002e015c02f80370166238c1218287131a024c0f1825f007a32540a840b3809e090c02b805f07ee393401b898d002e0a1c02e80b71c0a02cc24e81b4816f013c00b82870486015c02f8a1307ee393401b8281026e02da049c4d11356259425a83d10a51017e01b8057009e005c121805f11c6253c0968093075a20bc1034093802e015c01b805f025a013c1218287131a321402e80ff0766148c78a83dd07721574664804b1ca2072401080b1012632d45698e0a812705446848092825b253c471804f131a090c143805d060615ac10383ad01af0f2c07f80110381017e01b804f00ae26341218017050e017450981b3050204dc02f83dd1992393405bc0b3093a24ca059c04f0486005c01b8089942603fc676405f81fe013c4c68243050e01745b5849d19da008c1354037809e005c02b898d050e090c02f8df304fa213401b808904be013c00b8243038e07141048a8f1dba01fc02b828700ba055c0598ef31f5205442ad8fc081670714027824304062462044c037009e090c02b805f038a071c00b8287131a37cc426816d050201741ee855d1ca202240e1825f02ae02cc6398567015102ce0a88d09025902260e281c7050e03fc1d98ad7012a2a3c6698150806f017c12f804f0486015c02f81c5038e005c143898d1be6213457f88f500ba00dc5b5859f0606025427081c30a5210f466986a90c0a291a01bc04f002e017c02b83cb02ee0ecc76e86b30d52148c1dc84410a2612fc3378671006e199a02fc057009e005c4c68243050e017450980ff011202cc6fd81d9036600844da876b02f20fdc05b805f06ba05842b38ad31502145c25f80d71089058600b804f142603fc02b8dfb050e058413d81350abe142c742891682c3005c0278a1301fe015c4c68287029e338464a8a810a2e12fc06b884910763c1441440d7906620c44138037105902ce0278a1301ea03fc3e282870486035c05b8dcb01662d4c0dd8bc881af013c12189c916a610944cd80b380f23b740b04089809e005c143824300ba284c02b898d16d60c0c044807d1dba063a02bc01700ae02cc02786a3022e074c14380d703421ae40e441a1809e090c02b801701661a8c14381170342074c2908a130f8a08fc04a8a8f18ce053a06bc04f0486015c00b80b30d46045c0d082871c6e035c019896f151e3cb20d0c61107da231206bc41f0d46074c1218521141a284c3e28445047e118c224861115b63522059c0b3009e005c02b80d702b60b6c3dc415b81fe275c0d28dac81af02cc12f81ad0166035c0198057009e005c12181a11f0e11b40dc83bf01ae015c0278243002e02cc01981a11f0e0a1c0d6846d037221640ad41b987420e7c0dc88df19f106e656c81c702ee07e20d6c0b301ae00cc0278057002e118c12f81a1850e157c13d814c81af035c12f80b281af035c3db415b883e070c22140d781ae02cc02b815b004200440e4841f079e110a0adc04f002e0a1c12180b30672015c06b884d1c4a148c2158919076d035e0598057009e090c06b815b004200442708e370391056e2508057009e090c00b828704fa213406b80b315b2071c0e182d51a962764071815b025b0d544b640e38ab6187206bc04f002e0a1c12180b301ae008400880950146072422081771b761aa4633896681af013c00b80b30672120425040b380ae013c00b8a130f8a03d411b80b301c6074c2dc812d01ae1bda096c04f002e0a1c12180570f8a284c07f80f5025a1282071c04f002e0a1c50980f50f8a090c13e80e3034206a603c81608343090c0d08a8303760eaa071ccc303720c12059c04f0486005c14380570f8a284c07f80f500ba06a40e981d5016606b407181a1047e255c6a5842909d202c40dac93301a20fa2071c0a309c20ffc071855c835b005c0278a1301fe06a42dc805708be3da40d640b3809e005c14381a90b72090c02b87c5142603fc07a812d046e128406b801700ae013c50980ff050e090c3e280f5025a06a42508dd503aa01740d080b112ae29a46dd88e5016506a60278243002e0a1c02b87c5142603fc07a812d04fa0a0409a82d113160aac0f882370816156c25080d7042504b671b841f139211240dc8d4905b6372c56d8fb304d1015e0278017050e015c35184191d8206d45448497093e05e202bc057025a182c0d48fd0825b088402b804f0486005c50980ff0366167c096833303a233b4167856711f504b600b804f142603fc02b812d0367284c07f823504f6157c74588d3036508d6143824300123d1c4698eb28443015c0278243002e0a1c02e82210c1607146f981c700123a2c05080af0226159456c8b531f9e0ea42944221809e005c02b8a130f8a03d403385d083a302840e8823e80cf06d45a980a103b1015e00b805700ce097c7a68499009e090c1438281026e049c131823717122f4c5d28a47017a15e20ffc07d01ad019e0278243002e0a1c02b80fb109a019c0de81c5093e05b42ab81fe80cf019c00b805701f6013c143884d093e25fc2224067802e015c07f87b680af013c00b8a1300ce015c24c8f4d129e0884025825684430bcc1104057809e005c1438243142601744268157038a071c0b680570bda080c104cb531791080e03c8a8f0151015e0278243002e0a1c4268a13038a071c47a80670386127c50981c7038a015c5a98ef303f3) (ReplayFast.packedGroup 6 0x41621084bb09a63c62080c0af195d03ee0e9828481eb0e6c1718eef05d60b8c1b740f39ebe36c46e082c906e103b666180f303e607c462a8ccd036e02bc6c982850786036206bc195032e1352060c50f1dae22fa028c33713ba296427a836d0be500fe0d180c0803b14fc00b801d0486014420f8b2f046e00fc1438a13089238dc30a8093047e3df4004813500f201f45408e850cf9024e0e98fb305023a1c08a8d8e807f024c01f853f002e03ea042cecb0a2d019e69882fe80a3007429f801701ae1124028842508460a1c50987c501ea08fc033893080a300fc049853f002e035c7c5805102021e9c3dc838313a224d4042887281af035c049803f00a214fc00b87a70f720e0c20483e11c36219c3be40d781ae024c076803f020314fc00b85430e261df2076c53f002e1d143bb87f70fe20a4c3fd40d78a7e35e424f8d7901ae03b404987b90f6e0cdc1a985f3018e366a07dc77d10ce083a076c3490a12365a06bc7a70127024c70380930a7e0074786810101f2310400b84491a8a035a049c093003a0694597841f1882178c121853f002e36fc40687a88127024c01f85430c2e311c07682e30bc604143d687af0aaa131c6f78ba307c2362c07d4105812600fc2a18617188e18642fe85e30a7e005c11b849f00b61eb43d7841b098e37bc2548b8d19ee2f5a076c53f1af2127c00e85e31af23104049803f01da1dec14f876681f7237446740ed8a8618642e18c4d1c3612fc1f08f1903c203b40e58153052e1d8c28286ca81db365c05b85171d9617ea06bc24316a6019c04f8f7d1171030e76e81fe8127178c04940b78a12316c6cb40938a7e005c3da401d8a7e00f400e800d0842178c01f80930a86186430b85c3188e14ac006840f097e12dc4ee81e10ed22c943a940938a7e00f400e85e300a314fc00b87c2807b39a4006401d803a00f43d387ab141a351416c801905461eb201fc4791af2011a01ec03d003a01440068d7908f2213c6268e1b097e0f8478c8f8b136a073402b8c8701560e8c01f4051802e0ac400e8a0d051e213c5ef403d802e25e400e8a0d001a024c6bc401d807a25dc01e801d048e149c00b8c9b10b60ac4090828f08fa2c2a01ec7a7007a00742938c9a807f055c1ed403d8f4e003401f801d00a2095412285250dea0a3c00b82b1048e048408288a518ee1dc40ed849d007a09d42534051801a00fc00b8891003a09140288843121a25f2028c28f002e0ac429285270472041416c8061094231dc5f1823b0cad00fe00e8247024209142928527002e0ac4006828f1f1635e402888d1029600fc388401d803a1e9a02ec86110bd00de1478260803b007407c8868803b1e9c00e803700ba228407f8017165e02dc158828f046e030c7e5885b1775030e07f828f002e0ac4049858f17bd02de6bc8e3b05c60dc2049c01708f21b943c78761107a1dda02ec01d006e017407f80170fa6003414780930ad2078435a888081270ac403084a105522f8a02ec05d006f00dc3d3405f890e1fea02bcf191b2e07b405785fa806f00746d88983002e2244006803712fa24343b88c631e9d00de0068b2f1c1e3c343a782eb0e1a0784495401d806e00743d3810110fa16cc3444037802e0074130803700ae0074130803707f2005c13085df084214a444289b50dea0f5c15888610aa100de15d828e803b1edc00e803700be024c059c00d1305024e07f81010b6614a41658275093a3444391405f8f6e005c1588037003a057407f8101051e017c04985290b6602cc0a08275093a0a42049c0ff1a22005c1658837052a1274487405f81fe005c4064037803a00dc02ec10116a6240c2244057856209d424e8861183100f624e8cff183e07b200ec97b04c2007401e80570a0e005c158828f02ba01742168219052a09d424e82ed10c20c5459d8567028a293a02ec5291d8612ea02bc01d007a017c130828f07660ee4291805d024a274c0cb89110a0d00f600e803d00ae00de01b850680af0ecc2918839088a03b473087050a0d007600e805f0126015c0598529075a234c2c586f48167024c21784b11da60d3202bc261051e0ecc1dc852300ad024e62a8edb0699015e02e812513a6065c02b84d5042a0d3202fc96b002e0ee416c87b30186224443f897c803b007401b89b503e50076130828f007a00741d98f0d0a4620e4015850700ba07ac02b405d832a3a740c689d280af04944e98c95032e2c6c058403d837e22b401bc4211391005e027801700ae00dc01e86a303a6090c29089891cd63dcc08b8287141a017435c8cf880bb135c4c48a130f8a024c11f403d809e005c1438037141a106412181171e8e00841d18629131500de02b803709ae005c4c4804f131a090c143805d00be253c05983f702b629a469183091b26072400880fb007a02c40a880d50d1902ce02b8017006e3804027898d04860a1c02e83dd00ae00dc00b898900be253c027898d190a15a4121828700ba238c05983ad19ea00445b540b3931a090c143805d01ad017e02b803709ae005c4c4804f0486284c3e280ff01ea017c1fb82db1b76364c37b8093812a3b7446c8ec480bf013c00b82870486015c01b80b900be372c4c4805d142603fc3e28e01131a0f741a8808d16d63b7433f405f884e1dc42328544806f00dc13a80b3006e024c02f859f13ae06f44cc89950a5a))) (q (ReplayFast.packedGroup 6 0x4c412d805d007201bc00d806d114a026406880cd0026055c0a1405d80ba1ee2045c6030a1637442af405d84b604c401f802f049a01746cd8383191e309c6a88d4d0306086428b8aeb031e13442cf832c80bb05c4176808b00ba1a342cf8215130a02a20b8cdc7061e2acc0be4131826200bc534803f02e20bb43cc818f9b360e0c6478c271aa221e46a683531f8e145c0c7833709ed05c612d813114d20ac45de8db107660e840ae8953106e0d3c2a8413194d200fc12d83b90f3225041948c8f1b3627440c183e702610476009879a80a3270423d87ec807f00bc24d8549051d00be14786bd04b200fc210820f005e047415880510336373c4308b5480a30934210852902e206b40288a5918b63f1c0c7840882e307844a48afb02890476452822d05ca232411a403f84b2083c01788a51ce2096c11c823703e2091444f834f00b610cc08e817117162e9c5ea803f1545047615881b1023a07745408d510e1227a425286ec848b0ac411dc861115508e645282e5046b36c41d9880d0742066c113c1210a01088604d8d28841f0964107405d8562017210cc7e30d19083e12d802f051e3e2c22583b9092a0ac41078d31156601740f8420f851e112c24a823705623e2c12684490fc6148c66681f10d1a2bc401c81fd95021c220f8c05b05620e52017c25b005d00c636386cd1caa1b82017c02f051e116412c803081c3395437340318a9212547c58031011a01bc04d8099133902360cd89e90db100c62cf83b90062026c6a8806f13d21c6a017c28f0a9210ec220802f04a2012446480e10bc6040a017c28f08b2152424a820f011a11044528479041a11fc2198411032235447e38879055e00bc2af403183e22672017c4bf046e00bc3d087790aea1cc2017c5b70cb218843ad88ab040a07f4018802f04271cbc14e872c811b152421d847f0f72066c452822d05d60b9443e808d130a084a10ac97517f1083e107834f0b3e2614452847f17f225d4109c9e90d9e1b5471886dc841f152422084950716178c3dc420d9f723cc42af41f1815a0fcc0f84209816233ec0c08ee6840f1cf411787e484070dd420641ff8dc21b1c11786cc83f32ddc1c541c385ee090c0e141f1930215720a1c9a313c20c4c0a18b2d02861a5455d40fd81fa2b5c17183b083d7180c765840481df092c07741e1884207847c5418f9cce063a09acc550962385c5e240f59b8204d407a41e3884e16e442341e19c721c020d2c69d002e1b143538f7d053e069434141d181f216220e6c4d50a21070e13088e303833aec3058df304fe02ac08f41bf91c609820ddc8f9071506de529865d03fa2b520d9c24b1dd906b604e833106fa17ca0d1c40514e202c20c7ccd90be503be1d380ee82f7159c1ac41759efa117c37d416b815602b427b4165815e089c4ae4133884e1dfa04bc3d30299013e0b2853f001a013c04b8133090e1e2c3e8853f08663d34213805f090e1fcc0d18772826714fc027817502d606dc099416b8a7e013c0ba87d4826714fc02780970a82187c2b786190b860594006816b084e277425f817502f604cc3c7417b914e21b471f880882eb05d4295800d02d6109c29f804f012e05ec0d682a9102622c42b688ee82f705d4295809710c633c444b856d0e5505d6006816b084e05944ee81b3097e0e744288c4c82d714fc027816b1c66150430c85c3001a05943c7876102ea0a6447841758a8218642e1813382661dda0b5c16b0a7e013c04b81650f96003402885231b2a0f8442a8e1a82d7025c219817b037614fc0278e330a82188c2ea8617188e12640b2800d056223cc445818f054a39b431c8a33118e3dd46078361097e05d405f81c317360734336832b170605ac12e8ae4831f06ec0df853f009e025c71985410c46175430f856f112e13140c78806837706fc29f804f012e38cc21984990e9208dc2a08617188e003415882a903762f1c7218928837f059400680970a7e013c02885231b2a0f8470d8daf1e6e372478d8413046e38cc2a08617188e18642f78433093206fc31c843505b20e4c5bc83010ace3ab20dfc29b001a05946d780970a7e013c02885231e6e372478d843309321d24132828f0576218204bc0970866227204bc1bf001a059404b84270efe1f2c21384cf0706030428b4097837e070404b853f009e271204bc1bf03821d5429f804f1c6615043c186230baa185c6238433093a00340b282a5146639b425f822b012e3a840e189bd0a7e013c15881cd981e11545cd41c38b32076a0e0c4330a7e12740b2800d0706322c49c8e9b02f623b43018e1500c506fe0068165066e10cc29f8f4f093a3a6c3ec833700320b641c98b790c1a005400986f50a4627ca0d1c13313ba171c25f81a283772094405881f0373109c0d641b78a621d820dac39d036727746ca84bf0c6106b62a186190b8629fc5428b24832f00740cb87aa834b3b7432441a38c6a28ca0d0c4d10c21065e29f80170f6a1e9c0b28c41001e1dec3b38efd03261b420b2c16509161e420b2c74d0a621dec2a086230baa18642e1853f009e1ed4590816519c61d9a0c7c5430c3e15bc2fc84150032389c189864c82f31054708416d9cd20dda0b0c2430419056e0138b0c829736cc00b4145815e138a0a0c53f002d017e02f87e8826b166c1ce8dc1049209e2096c59b073a21aa092c85d0f7d) (q (ReplayFast.packedGroup 6 0x101c7e18199030205fc2b18383003a035c0e6828e81af007406b824304fd035e42d8bde81832cbc00b8057806e24b40b58198806f39a4210805707062aa40608191020a24e458d8a4d0a2e1a3c24a864b097e035c0eb82e505d20b84493887908820d4c19b84b3191e341400e87ef02c239f40b8803704b631a43818b5f177a2f7a01bc0371d4a0f0454081e3115d05c6394853302e1075e0608057084211240d0cd0913a10416060805708420e0c5548c94819b0d8c22a84ca8183366c02bc057038e015c44a8154816f07744f0405780ae319c0668c5d0821015e3c880b7149a030424a805708422c6c18781050882055600e87b2820b1084224825907c503066bc80f7192502de05b8421018102de07b84210976365c2858de71af1015e02b80b71a1a057c20840b7834207bc02b84211cd22c544768ea7056203dc22080ab10be1e4202bc05708421124222815515fa02da02bc4210892090c76c8dbf020a26d402b4155884207bc35e801d0fde11140d08155082203040c881d70a2d07be76a8a4c82c72cdc5a78163152d078e40b884b053e208a0f0c44f164d07763f787c905f61e8a0d5c1ab03b707bc7168664807f222401f8c0b063a28a20ebc4bf0ffa1e342ed8774839b32943d9405f8a8e364402f41cb87823cf20dbc7ef10b624ec5f141ad90b62d1a0d4c34b0009069e1b4860083471574693855e831f2b6400e4183960e09f20bec44105d9055629d815482e31c1c39485db0e1d055629988a8810302040db895881a70554069415796ba281c18d8b6482ab055418e8319140905565ad83251405051e011881106c9041e083853d0a6e16fc1f085cf147e102a037cc670f8a01ba0a2c259003904e61448122814b32c424980a482470a3401740fb808e38a2052c0a5005e152a072c2070f09037e29380fa80ff03346b0406b80fe04e44d9806b068a0cfc04e80ad039901ae09c806b0a3102d654a8b4d02c62cd2035c9b301ee048c03f8145016a0f5c0ab806b1ad2107c025886b19563b541a08373034d01ae03589b316ea3b2c1a040d38f9e2822035c157028a03dc09180b5027201fc2888ccb06e612bc27b8443198201ac6658de71aba071419e80df02aa0394058825901a6051c4f684170e29055e09c8445095e14420a2c157088a01fc0a2872707b5055e4d98523084238f41ed414587aa2bec223813900fe144425784430592012c5d440f7827214442578373088617ec591851106e6332c28c807f0822034c52b80f70395000e5f08a1917b62eec5c78be306c2000a09cc13902872c1444f8e1282730d9c69785fb084229cc6d8825f1af104d63c68775053e1ff2091c853024504c6686806b0a2d048e09182c905ae110c24a801682470d0471e83730ac5031e4ad8969098e258201cc039002e02e4146802f0aee1b5a05cc54d002d00e600b80b901c604c42bb80390246153201cc98514d2049c01c8d3100de229406380cd0abe11840a14131802e049c095c02f0a9902e624980b8824709340938017043a038c0178a691b4a327c1fd8577033627a409c8993004a004c08e82f90f3a11744fe81f90d19038e2a4801681c30a246d04057826a015a06ccd15028a3212063c09b01320aba05ec4611bd1000e05e8205000502ae2c7865e80db36ec52d82028063243c18f402f84b20a3c2a4824d005e0a3c12d8c97006206c4730845f03c614a405580d91c8e031c037806d013626c2063c237033627a415886f31702306c37886ef09861bb2055c28f005e00c422f852904b6078c2328e610362325c11b849108f205f403380ab0772031c06cc55f1b321572063cdb1056220dc1a780c70de62e0437440c7856207f445740ab8156167c2af88d31ba502ae15880c706f6036407086f310be047468d834f002a075c0558d5102ae2992070c2b110c222ba06cc2b1177a22bc07040c785621024459887705da1a345de88af0d9d00c6147802f04b600c40cd80c7007201bc036809900261072063c491192e023476389eb0242048c07483db002635d463d83b312a6346c346403184b60a3c0178479192e05f40338183025636c41d98523006237546dd80d905ba13ac72885e90262031c50580e2818f37542b083f312ea031c25c89e90da104c611b840908223f1c5318aeb11562a04109872a806336c4158883714b611dc25f80310de61c244f481910b1e1e3c2ba87fa82570a3c12d802f08f212440be8067030604c4095859f1baa2fe46dd82dd02e208544f486d682e305c430a8691139d04ae64b82b1031e2184018c37b15c62c44515812b0061063e158818302e218544e78c770475060e53482b1177a1e4c6d883b9076620dc1a783a102ba1542070c0e10e1505f64f58fbc81c3038438b41718d1a32e420440c78142025403e8c97047a06a2017c02f013e0284157801f02420044036802103b602540cc825b018d04c604a809f03320284157801f0242004408180c793d21902017c259005d01765ac8b5d062e281a01fc3250632289a017c05d005e344445283b8805f00bc0cd805d04b636c41d983a1044d00be02e8131051e00fc01780c707020e0c002817105b233fc12d8549076636c423c850f0a463af437a81f315021cdc39f83270e7905c612d83b8818f00fc02e8fc710e6104404d809d018e034c12d8db1034626fc540873880bb) (ReplayFast.packedGroup 6 0x9bc60c88bb0416079412e8b88818b01ec59e80db0b2e331c03e8bb7018a2e92083c07b167a01e40b38aa081f7003c2a040c78da6031c36d863d016603ec29f848b009e005c12186e50a86187c2fc8107016e1b5c36c839d1f461b540bc86dd049216bc4378db0820f031c36d80b301f6122c29f80170dca150c30b8c470d9a1b6436589db1dfa0f840c88cb30da103ee37180e78a9a030409c40c781ce1b8c36c8003016e02cc24680c70daa14bc00e8017037a1b1c0ff86e50d9a019407d86de81cf031c067c1390a99031e3698f9b0da10296093819b1eee030409c80a5018e27b409080e7037d031e093819b1e663d22060c6090a99029614580a50512070a05bc7dd016e030437080cf0fa102de05b87fb0296031c3398629025502de063875d0f1602dc6d986e0820b398440e40fb894603ea07bc42b0e3103ce33084888127149c04940d780f61a7a063c7d1018e1b84067c2bb0f7d031e65280c18f7e005c3fd87f901821fe400e81c5038e19cc3d882e504be0ed2060c7e5009e003c3c581931dfa1dca05bc1930fba02dc3e840bd9d5232747da40b7816e1f1c1528b210b9e16fc7d88772816f27d40a9857d0ee502ce3cc80b3016e29a43d2877901821e5405e874b11c2041c120876481831e4c05981270ef2064c53487a504ce3e841f08a75194a1d2a05ecca5016502de6d986ce81671e8c3bc8799002e1e943cb87931f460aec3b28795188a1b3a04bc00f0a8501b6247813280cb150430c861f0b6a15bc61e85031c7d015e117878e806f04a4138812e804f2bcc550816916dd008e60181e10fd5000e0138495002e008c00180bd006e009c24a8057012e25da01bc057012e009c24a8943006e008c04b8027092a123c3f7816100ca0bec4e589b9098e0aec491871f18ca23a2032c097004e12543fe8037012e009c24a87f5004e123c04b84950fde058420d8479098e115c2fc86330bee17f4011894b00460e8c013848f012e1254293800300da148c1d4839d00ae019459c8449008a012405b81590815019612f80270882149c0018023074601b404b8495081610440ac8d0d00ca1c9a013c02300ae02cc06380c1004e27ca060c023018e357c02b80b307b203dc1c480d707ce0c2404b80cf01e6030475140f38a921e8a06bccd309b5033e02b8023006e03ca063c9b3018d030664389f281670e746d340978006102c02b80370046003417e80c11ad2025c059804707c20f9429a85410c2e311c4bc855512e1031e02b8003006e38f4582840c8183015c00e843f0882025c0118c871b4e2c8c4f94097806e011c02b801d00460e7412f85e11b5a110404b40b3806e015c05980f3004502f61f2840a8167015c01b8972812f000c12c825f019e2b82032c07900ca1aaa03fcecf0889008e01180030815008e03f84950046030203fc0570f6614fc00b803700ae007403f80470046000c0f585190e8e3d2c0c4825902c501fe0118037091e05040f5809700fe145a04bc0570282008c733801d19a6025a03fc16b06f1008e07b80570046142405e80570d7a075a011c38900ae008c35e83ed006e031c1f580b3084610941858aed00fe144c75880d719a6358422540d78846055421f8259038e3a8c0c1800d0f4501fe35e805700460fbc574821b00fe260a059c38900461af41f683ef15d200dc06383eb088a110c0d58c6101ae144c03f85c909f6096405940d7888a08947588b1504b200340db40c79ad2107c597848f00ae031c6d28ee503bd031e025841f05de369c71c8ea5028d008e01b8057020a1af41f68edd0046035c2898517018e19da011c023002235a435982ef0c1e0032082c0a3013e101407ec6bd002d03de00184108167015c1f685c1016608441e2826d088a094c29440b388ea1fbc22780b280ff007401b853f1d960034301807f087a005c58a840480ff00dc00680f70c060074288807f0e8e056c4d640f7891e107c5988f9c818f007405ec131012d01fe1f9898d15d1015e6cd800380fe000c22081a100ae000c03f815f012f110421e848f04b2094c12f83b912820f8c5598e411a8d015e35e801700fe000c04b848f0a2e015c01b80d7038a071c07e89410006145c03f815f08820964129800b017a3784084409788121af400b8097000601fc0af848f1d96180c21e84051a9a0964129825f1d8205340e58528812f031c03f815f1dba3534393825904be025c1ef40c7800601fc01b844102be05247658b030686353415d868d1281000e001840714ae3b7428c4003806e323c20480c7000603dc35786f881ef000c53885c90a2502ce14888d4800701fc20480b3000604140ca8037191e031c68480f70d7a097c6ac810d001e2a5c5708167166d0436647898281671af401b8c8f0812031c059400380fe10245388c7d020a1af40cc809f02fe005c0e281c704a6097c77c8d4d0a26015c20f8d6906ca043413f881d0de6000a082c25900fd031e7d7810480ff1af403f40c18a9632dc091407f839a2cbc00e87ef002e03040ca8191006e050c2048a99018e01fc1ba817080ff2bc403f88aa828703040ca80370706101c0a18fa90706075e00e8982818f031c4b489091932232a0e6c01d002e04d20b8ceaf18be0b4c22441618a6614e44dd4143960a227c2118448820b050c2ee40c19a9a030206bc0a1014613da060c0c10a2e)))) (q (q (ReplayFast.packedGroup 6 0x841638243006200ec613830b117a0c2201dc2c71c72090c00b88790a5235447bd8e7d01bd00c656f801b8036005c0808009018d006e163830b0612074c35180c6800300041218d4a800b120c13a8003016d000601d8005009a042400d827104de098c0188099015a060402383090b960eec12d801700023b342f8403180760014026801b04e2090c01880851bee0f22042c03100760014026801700363df414483a7010a128456c8a5c810b0014042801a8003001c1028789064227a441080010cd629041ad8a48810b005c54c40318036005c7558308803700ec1438243010a0c24186801b015a00c4232845d02210216002803b05120a1c026808500e2028c183849d093e056c0018c2706422b6400e80b8810b011c04e807180e20c2a026c289050e0c7c66d80bb1eee1044021c197130d00161218c591a8e00140218071009a075414283c31d4a119c2138ccd045101c61218c7b08ca0f0c142404d808600140268d4718b20da412180710722022c0588513023611b41424071807631646a3804d002e0da403980050512090c0458afd016203ac08d83ef050a31b423685b9190612dc0384043800a00ec1b48d4718b201341218bd1046e3e043018d5703aa143c3908285078a0f4c7de8df1008501c645a807100e9010e0398289050e005c0cf804300eb164c61c88bb11fd010e00780b916b20c8c5034005802e3b3401d804d050e01cc309800504ba010a002c04d002e3df401d8005050e184c6a3807318b20a24121804303a236dc063829b191a2a04035800f0e8501ae54087430a0a1cba021c271050e01aa002c005030e0a9a020c365083e0722002ccbd050e0a2403980171a8e31641388041134e3df4077802b008600140d48d6b1a0601d4289844b00c201de309808280eb38245218b7300d5010600b8f7d0df2021c020806b93d2031a026cc590486005c035804d02323a5c142404d812a351c62c8243002e013401582bf07863a5c06f404d807609640264071801e04d2026c0cb00e6013401d406b819602540398d4718b200ec12181d308d60d9412c804d84b6013201dc01700e231646a3806b1d2e005c6a38c5900d63df4052824300760a0403a83c31506010c0208da08077351c62c807300d6005c7be83690486075416282b9041200ec7a480c680eb351c62c806b002e3df41218281056e32a4685818b078633ac0d385130332102c0dd407381a2011a038c01700e2011c04e830b06123a5c035c24304fe01ac13e40718486005c1de807100e631ec22e84651d0e16040c583c302ca0ad2039c109010a0c2a038cca5077a090c00b849f0942107c71b846519463a1c11b8f7d123e063c7e5406982be01a2037c0d51a1d01ae1e182c4808f334c037400781e201ac30c8007012e04a2003c12900d6186407886550a8611e4003807300ea196c078852b0c5e12fc03585cd19d208ac27e85130d15001e03980750cb603c4295862f00d618642de80470946001c048808f1e1e15cc083854280d7005c32a85c30cb601cc03a8dab0cf1011e03580f1008e01dc0388d7680ef01cc03a80170d82196c0788077001901ae078865b001a01ac0398075002e1b0403bc0970c32170c086406b81e2011c03580718c3617fa035c01701e2196c006807700e201d40358123095a146c07d86190b6a0804342406b81e2196c0068017025619b40398075025a048403586bf012e18642e18dab0d2d01ae078800d083e2cbc2478b3101e2011c03b807503ea2ed445b8a4500d50486078800d002e0482096c0f1001a005c09681218d86025c30c85c3024104b6078800d002e04ac336812d0a36147c07d86190b8604bc7d680030f7104be32d80750d7e3a0434b412d80ee01d4256412b80ee01d420d84ac824703c403b80750956025a078c65b01e2064c31d8db30ce903c60398071024605bc07886691b62198a091c59d0ba6048c3288b210253005c33c4123994a19d2090c07300ea1a6c6d586a4821b36ac34c41079a2e11442d640fd987e079c78740e3809e038c0de800f0f72005c62087e11b9e1e0c77e876c81c710cc071804f001e005c0cb80fd0c3217bc52a843708261ee400787cb0fc206d43ed40fd802e150c3f040e3809e003c3dc894f01c615044eb827681c718642f7843708261ee43e58d5d0259031615881ac8047016c01140b9919a1c92052c3a704960b140d9408b8ca6031203dc65300f201f403d8291157e19ea01cc4411bbd005e045801701720a2464f8038811702e409c80168073005c6d98038810704a40634039802e15340cd8ca5018e373c53480830116096c01c408b802e15242488ca50a9a00bc12e824f19b627a44c983a70b1a31ec02e4083802e153404185490936329401787a91f361ee2041c01709f202e41468289020e038c249802f14d208347b9810d0336373c04580a5167e2d145a0820501fa159c0418a7a81fb055c62f8320814b005c05c828d01c60a24017810d0336373c04580c701fa041c284855f0346088410f80a503ed04361f686110a121022045c01701c602e4144808a820f096405c40db9b9e228a062c07b00f22cf455080c502ce2bca062cbff0776031458e807d176e09cc138895f00f622ec03c8aa104c609745d28b890b4e0792062c079154201f45db807b167a2ffc13180db0b2215ec0838af3018a) (q (ReplayFast.packedGroup 6 0xa242508001000a09cc00484770a16133c26c82430a52185400a8a3b068e0e7462a8430802b09640258243007230b46c981c8801f0024000824301ee003c5ff8653005600c40f4400f80120004002827308ea11cc00788a500c6143412c85e7069e00a4176838315021cea007c009196e000407b88a5000a090c00b806117fe09cc2398475084e3bdc03184f3014200c42918017046e396c2f380c7004e00b40fd85e480130024007849b196e0024007849b00a2229400282d90002005c00a801f018e02dc00c802784e200fc03780368033179409a805f0c461754013801918ae1e1a013c0e50fd21e14674876e803f00240078faa8037090c139833504c10056004800f04b63eaa007c009114a003c0028cb7002a09c4000801b002e10fc210801d00b6273409a846e803700240078db5002b090c00a8261038a10fc0258009114a00040078417000a32dc00b86150a5203a426081c10086004441f8022802b00244528001001e105c0028cb701ba13040088bfe801f329424f40098012003c00a8441092a000c00e819b0172096c5a6400f801222940028001002e32dc0078275114a005c0008005001e090c031801b07063d1467f80308037066c188400f81ba0124001810300c60ebc1728e4b023e0f1c1b58e8d0802025407a4009914a00140008009196e006c001801f038a10fc65b80030336090c02680b9001e3d8c48c8079004d01360e2843f0096000c0cd82431ec62bfc5b7401f8336090c00b8261003a09c41e980b901a60d3c09a8a648037002465b88a5000a000413a801b003e0bb4026838300c5013609e802516dd007e002801b001200046d28185114a018c037834f0151006e0048cb7003500260048015994a1272004c0050486005c220801d092a000c130813d017209c409a8b54800b002445280150512001400f849d093e000c063819b158500c630a8030807710ac166803190de33b200fc01504b6001400a8289001222940008243002e007c6a68ecd1d963b743018237050a13ec24781570822009602680b8803f00ec0188005002a0a2400488a50002005c0128e970c26014c06382311f961dc4076801e80a7005c74b86131efa00740cb84a1011a32cc5738ce4809b038c1d24025807600c41218005002a0a2400488a5050a16e4231804d0a2e00940cb83830119013601880050b72074c01d80150512002445284a1003a031c33b808104f220d201dc0310486001400a828900122294000801700f2011443c802d069e026404e8e9701920a140e9846308be145c2c38bc90942251c00e80b902ad001601880150512002445280010486005c00280f7009a1854029803b050a16e4038806b10f2020a038c009114a00c40268243000a000407b861500a6005c01d828503aa2f44031406b802e07ec06387430e5e17942824053914a0124085886f00fa01e404a809f1dba06640fd86c90c7d0136329800500620054144804d00a6383c030405380920014018800904862cbc3ff80f9075e0afa026c0150512002400780c70002001407b8031114a383c030872103b60134031834f17a2007a026c1d500a500ee74b8076800b00c400a828900122294000824300760134035801d018e1fbc12d80170b4a27a40028b7280d7229413a80c719da1692026c0591a7a013202cc52314a1013600b88a510fa14a416584451d2e09d403b403b802a096c00488a5006200ec1218445018e10944f482851aa2076201dc009114a005414482750075010e05381d880771694063403184b20052015c61504c2012443782330056107c08e40158486005413f401b84ea2ffa00ac009114a005c74b80c70c263d22009c287093a127c40a801d00062dfc4224011801e00143f7400980120a1c12182810446005c74b8e7d008e053a000c243002e00041638031002a0044009828700120a047be8223047e24fa009c011002a000401882c70486005c009801b05363df474b89190056011402480e10c263234766803b08f201ac063403b8106003c012c0c7003f02043a1401b80020b1c00b8243002a004400d80250616004c142827f00e211ac49e81d5058a0a2476c8dbf08d2007c5b1807d01ad007e163830b002e042c022815d00fe07b417684b719061a4c5e8851300c201d200dc013058e090c3138c771a263164264804b008a01240708c27081a0d4c0214013858e090c00b801f0026006c3138e7118ee38646898c59015e02740568101050a09fc2358e2b1f120a2442b82f305de042c0b68ec9042e01d428a810f001e26a200dc243002e006c012c0af02020c1c48e401b858e3a2400f82430616107c45e811c8023005400082430022006c74c804d07863a9200dc2430035004600a80010486004400dc1170226132402587c48023000416380110c4e39c463b8c59009a027420f85f3154d004600080150232046c00d8f8d058e0c2c213841f0486148c6ad803b05e6377c17680250022011404d83d31f4a32041a985d7086100ee20f85231cb600a606186ba804b0bcc303804507a600a200dc523058e31e415988c10f71005600082c7002a0084012801b08562d4c6de830b1a8e33fc04e85f2803700940188243003600ec02683c30a51013631380ad023d00ee1218017050e045c3138e710202168a018c243002e229402380591d2e04fa00dc01b024e) (ReplayFast.packedGroup 5 0x40278009001a224a004c01b0012004405b80170faa14ac0598001091a007c4498863003a06f40328802803f02cc24680170faa14ac006801d037a1e0403287388037000c3e5400d84c6013c3c28263009e003400b87e8801b098c006801b08f214fc438827504c604ca00dc2a504c6013c0068c4d1c360f8425f87ab05861f3200cc1b11ed900565ed80b302fa2f64189831717ba343450c4013832602f2008c0010019003e0008133002e004c3c780130022003c2108c1f006a12fc0008017016600543c340138022003c2108c1f006a12fc0008013002e02cc6248759002b12140558c4c8027005c00187e080231af400187de801f000400686bd0006003c3e086bd0002003400180f3130d003e000801703360a3c05c80c4801300040274007800e0332002c7fb00ae1d12000c0b3001e002414380670012096c000800500120a241dc8011032e25da008c2590011000600280011d461a3400780090512096470f400f801209640048289050e066c0078005000201745ac8b5d00e60c4c5b2400f817200740124009800a00041f18017008e0024019824300d2159c74b80150505002612180171b4200240238d11026e3a5c13f4009800a00041f14005848600240078089001e0024121804b000a03fc68d4005801200140078019009607242d88e5f039e06bc004828b00420a1c002800f00360454000801702a21c0c1d9887901aa0d247438d0b033a12ec6758d9300220e0c0098022803304541438017008e04dc019809b056a16c474383b2801f00140048287001e159c09d801587a602d2007ce7f000a00241438015022600040078a13188200747808ca50e0606941a7851d1e0e004a00ac2870226090c00b841f1c6e18542a7800f1426007404981a5047d003e00b8441002a2b62004c00f0012000400288a5003209cc4db8441003a107c1218e37091e0a2411b8fcb003e06347de8d750cb1007e00f84cd07823e8405c8b44803f04f40bf84cd07823ef200cc41f048638dc30a80e9003209842208ad907a601e404a809f0ca606640b14019875e191a00acf7d1dba01ea007c009000a00041218017001e005400c8da10092037467683af0a5205d415f4019800a002400782430512128400c845b003e028c056803b1d96145c1bf8aa705da369408f401f8002002400782890942090c30a801908b6109c452801f0682227c28b8d4d1b3600940ab401f8002002400780150512128412186150032109c291801f05e6273c022850f199a10c200fc0590033090c0048001000a09cc30a800f051212844528f6308ee142400c89cf1b7e047c480840902fe373c0ab4019801e))) (q (q (ReplayFast.packedGroup 4 0x317478c8019051e066c06d401982ee08840f6400b838e07141da80b304ba03fc688800a802b003400380050022005400b84210f1e1dec0da8008802b00340088007000a003c05b8017003a11040de801500ca351444840158022001c007853f093e005c395874503721cb2007c007000a00340088421007a34bc007890b045a005c00e803d038e071401081bd016e00543bd80b70042150430b85bb188e18642e181bd0946008c0328aab01fa1cb200ac74900ca1caa003c011001a02cc23c848d001e02da002c007000a003400e80110a7e006400a849e8033108400b8b2301b1005600680110032009400e81c5038e00f40598441004e005462e83e2802b0034008803d003a071c0e28019004e11040028007046e1df401280170166002c0af8c6719763a0c00a40278dfe11841cc4007804e00160128029004a08dc00281251785001629f800d002200f4012801d038e21043be8017038a0084251874f093e2e4c02086ff00aa150431185d5056221845ed8d85057a02fc002885d040a312c0b9800680530034008801d016614fc036800f102a23b40bd83e2804f003400187a8804b05140064023816e01943a240219c660104448400d809e00343ab4019820a006200fc001005d002600487d301ce1eda00dc001002e0ac40558bde8013) (ReplayFast.packedGroup 2 0xe00280170002000c0638011001e00340058013000d001600282bb0011000e00280031f460022001c0030fbd0056001885a8023000c3fe400f80061dd2006c0030f91002e001878c800f000c3af40058f82000e0008007001a00740e281c7002200f429f80b3000a003c220801500da000c476800b0a12)) (q (ReplayFast.packedGroup 1 0x12003c01f0035000e6d98002800b1ee400280cf00050016001854d000a001c7e44001802e0304000801505622834768400787ca0022002c3a30011) (ReplayFast.packedGroup 0 0x180070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22852 : (runProg 6 (evenMask 217) (s22852,get4 s22852 0) p22852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h44 h46 h64 h84 h90 h94 h100 h108 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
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
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have good : Claims4 f s22852 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5209 u86 86) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6783 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2451,(R (R (R Z7765 u28 28) u44 44) u108 108),Z2451,Z2451⟩,Z3806⟩,⟨⟨Z247,(R (R Z5456 u38 38) u45 45),Z247,Z247⟩,⟨(R Z1391 u123 123),(R (R Z6955 u44 44) u108 108),(R Z1391 u123 123),(R Z1391 u123 123)⟩,Z2671,(R Z4240 u86 86)⟩,⟨⟨(R u90 Z486 90),(R Z5586 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1788,Z7204,Z1788,Z1788⟩,Z2897,(R (R Z4818 u45 45) u93 93)⟩,⟨⟨(R u71 Z739 71),(R (R Z5729 u38 38) u45 45),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2064,(R (R Z7535 u44 44) u108 108),Z2064,Z2064⟩,Z3378,(R (R (R (R Z5119 u20 20) u45 45) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5244 u86 86) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2538 121),(R (R Z7799 u44 44) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3863⟩,⟨⟨(R u71 Z325 71),Z5500,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1558,(R (R Z7032 u44 44) u108 108),Z1558,Z1558⟩,(R (R Z2718 u84 84) u100 100),(R (R Z4438 u45 45) u96 96)⟩,⟨⟨Z543,(R Z5622 u96 96),Z543,Z543⟩,⟨Z1831,Z7294,Z1831,Z1831⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4876 u45 45) u48 48)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5782 u42 42),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u121 Z2119 121),(R (R Z7623 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3491,(R (R (R Z5135 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5288 u45 45) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1248 57),(R (R Z6874 u44 44) u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2602,Z3992⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5524 u45 45) u93 93) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7071,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2826,Z4719⟩,⟨⟨Z583,(R (R (R Z5653 u38 38) u42 42) u100 100),Z583,Z583⟩,⟨Z1920,(R (R Z7419 u44 44) u108 108),Z1920,Z1920⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z5070 u20 20) u84 84) u86 86)⟩,⟨⟨(R Z887 u20 20),(R (R Z5820 u45 45) u48 48),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2228,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2228,Z2228⟩,Z3589,(R (R (R Z5155 u20 20) u42 42) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5433 u42 42) u96 96),Z141,Z141⟩,⟨(R (R u90 Z1338 90) u122 122),Z6920,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,Z2645,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨(R u65 Z421 65),(R (R Z5550 u42 42) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1744,(R Z7135 u28 28),Z1744,Z1744⟩,Z2862,(R (R Z4765 u20 20) u84 84)⟩,⟨⟨(R u14 Z653 14),(R Z5703 u100 100),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u7 Z1995 7),Z7472,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z5101 u20 20) u84 84)⟩,⟨⟨Z1023,Z6719,Z1023,Z1023⟩,⟨Z2401,(R Z7738 u28 28),Z2401,Z2401⟩,Z3649,(R (R (R Z5177 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5221 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1141 7),Z6791,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7774,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3827⟩,⟨⟨(R Z295 u78 78),(R Z5472 u42 42),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1424 90),Z6980,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2678,(R Z4340 u45 45)⟩,⟨⟨Z512,(R (R Z5596 u96 96) u100 100),Z512,Z512⟩,⟨(R Z1813 u100 100),(R (R Z7244 u44 44) u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2910,(R Z4825 u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z5758 u42 42),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2076,(R (R Z7562 u44 44) u108 108),Z2076,Z2076⟩,Z3386,(R (R (R Z5123 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5256 u86 86) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1177,Z6851,Z1177,Z1177⟩,⟨(R u121 Z2547 121),(R (R Z7813 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3875⟩,⟨⟨(R u71 Z329 71),Z5508,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1566,(R Z7043 u28 28),Z1566,Z1566⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4472 u38 38) u100 100)⟩,⟨⟨Z547,(R (R Z5629 u45 45) u96 96),Z547,Z547⟩,⟨Z1871,Z7299,Z1871,Z1871⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z4903⟩,⟨⟨(R u65 Z840 65),(R Z5786 u42 42),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2126 121),Z7634,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3503,(R (R (R (R Z5141 u20 20) u38 38) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5305 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1276 121),(R (R Z6880 u44 44) u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2611 u118 118) u122 122),Z4014⟩,⟨⟨(R u71 Z363 71),(R (R Z5529 u93 93) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1692 65),Z7075,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2837,(R (R Z4753 u20 20) u84 84)⟩,⟨⟨(R Z594 u108 108),(R (R Z5667 u42 42) u100 100),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1951,(R Z7445 u28 28),Z1951,Z1951⟩,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R Z5089 u20 20) u84 84) u96 96)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5825 u45 45),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z2238 u108 108) u123 123),(R (R Z7708 u44 44) u108 108),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3613,(R (R Z5163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5438 u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1364 u28 28),Z6925,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2652,(R (R (R Z4159 u20 20) u45 45) u84 84)⟩,⟨⟨(R u65 Z428 65),(R Z5557 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1757,(R (R Z7148 u44 44) u108 108),Z1757,Z1757⟩,Z2868,(R (R Z4776 u45 45) u86 86)⟩,⟨⟨(R u14 Z663 14),(R Z5707 u100 100),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u71 Z2010 71),Z7481,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3319,(R (R (R (R Z5105 u20 20) u42 42) u84 84) u93 93)⟩,⟨⟨Z1049,Z6733,Z1049,Z1049⟩,⟨Z2430,(R (R (R Z7744 u28 28) u44 44) u108 108),Z2430,Z2430⟩,Z3757,(R (R Z5182 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5226 u86 86) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1148 7),(R (R Z6814 u44 44) u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z7781,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3833⟩,⟨⟨(R u7 Z310 7),Z5480,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1461,(R Z6992 u28 28),Z1461,Z1461⟩,Z2694,(R (R Z4390 u45 45) u93 93)⟩,⟨⟨Z519,(R (R (R Z5600 u38 38) u45 45) u96 96),Z519,Z519⟩,⟨Z1817,(R (R Z7261 u44 44) u108 108),Z1817,Z1817⟩,(R (R Z2925 u118 118) u128 128),(R Z4837 u96 96)⟩,⟨⟨Z758,(R (R Z5766 u42 42) u45 45),Z758,Z758⟩,⟨(R Z2081 u100 100),(R Z7590 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3424,(R (R (R (R Z5127 u20 20) u38 38) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5272 u42 42) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1203 u20 20),Z6856,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2556,(R (R Z7838 u44 44) u108 108),Z2556,Z2556⟩,Z3883⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5513 u45 45) u93 93) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1601 u93 93) u96 96),Z7056,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,Z2758,(R (R Z4528 u38 38) u48 48)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5636 u48 48) u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1900,Z7341,Z1900,Z1900⟩,(R u57 Z3022 57),(R (R (R (R Z5061 u20 20) u84 84) u86 86) u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z5793 u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7650 u28 28),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3521,(R (R (R Z5145 u20 20) u38 38) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5421 u42 42) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z1317 90),Z6894,(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2620,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5535 u38 38) u48 48) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1700 65),Z7083,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2853,(R (R (R Z4757 u20 20) u38 38) u84 84)⟩,⟨⟨(R Z598 u108 108),(R (R Z5671 u42 42) u100 100),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7454,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3211,(R (R Z5093 u20 20) u84 84)⟩,⟨⟨Z954,Z5868,Z954,Z954⟩,⟨Z2332,(R (R Z7727 u44 44) u108 108),Z2332,Z2332⟩,Z3617,(R (R (R Z5169 u20 20) u45 45) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5444 u42 42) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1373,(R Z6936 u28 28),Z1373,Z1373⟩,(R Z2661 u123 123),(R (R Z4176 u20 20) u84 84)⟩,⟨⟨Z440,(R (R Z5565 u45 45) u93 93),Z440,Z440⟩,⟨(R Z1761 u100 100),(R (R Z7167 u44 44) u108 108),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2874,(R Z4783 u86 86)⟩,⟨⟨(R u7 Z710 7),(R (R Z5712 u38 38) u42 42),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2018 71),(R (R Z7485 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3337,(R (R (R Z5111 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),Z6746,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2435,(R Z7752 u28 28),Z2435,Z2435⟩,Z3780,(R (R Z5186 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5234 u86 86) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1163 71),(R Z6839 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2515 57),(R (R Z7792 u44 44) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3859⟩,⟨⟨(R u71 Z320 71),(R Z5487 u45 45),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7005 u44 44) u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2714 u84 84),(R Z4407 u93 93)⟩,⟨⟨Z535,(R (R Z5611 u42 42) u96 96),Z535,Z535⟩,⟨Z1824,(R (R Z7283 u44 44) u108 108),Z1824,Z1824⟩,(R (R Z2930 u118 118) u128 128),(R Z4847 u100 100)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5772 u42 42) u48 48),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u57 Z2099 57),(R (R Z7601 u44 44) u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3430,(R (R (R (R Z5131 u20 20) u48 48) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5277 u45 45) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1231 u84 84) u86 86),Z6864,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7849 u44 44) u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R u7 Z337 7),(R (R Z5518 u93 93) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1605 u93 93),Z7061,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R Z2769 u118 118) u125 125),(R Z4634 u45 45)⟩,⟨⟨Z575,(R Z5644 u96 96),Z575,Z575⟩,⟨Z1909,(R (R Z7366 u44 44) u108 108),Z1909,Z1909⟩,(R u57 Z3032 57),(R (R (R (R Z5065 u20 20) u45 45) u84 84) u86 86)⟩,⟨⟨(R u65 Z856 65),Z5812,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z7684 u44 44) u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3546,(R (R (R (R Z5150 u20 20) u42 42) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5426 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z6905,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,Z2635,(R (R (R Z4137 u20 20) u84 84) u96 96)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5544 u42 42) u48 48) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1712,Z7121,Z1712,Z1712⟩,Z2857,(R (R (R Z4761 u20 20) u48 48) u84 84)⟩,⟨⟨(R Z647 u78 78),(R Z5699 u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u7 Z1984 7),(R (R Z7464 u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R Z966 u84 84),Z6713,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7733 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3632,(R (R (R Z5173 u20 20) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5451 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1381,Z6941,Z1381,Z1381⟩,Z2666,(R (R Z4187 u20 20) u84 84)⟩,⟨⟨(R u90 Z476 90),(R Z5574 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1770,(R Z7192 u28 28),Z1770,Z1770⟩,Z2878,Z4812⟩,⟨⟨(R u7 Z722 7),(R (R Z5716 u38 38) u42 42),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2023 71),Z7513,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3357,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100)⟩,⟨⟨Z1079,Z6762,Z1079,Z1079⟩,⟨Z2443,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2443,Z2443⟩,Z3789,(R (R Z5190 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5214 u45 45) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1132 7),Z6786,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2452,(R Z7768 u28 28),Z2452,Z2452⟩,Z3823⟩,⟨⟨(R Z270 u38 38),(R (R Z5465 u42 42) u45 45),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1392 u123 123),Z6957,(R Z1392 u123 123),(R Z1392 u123 123)⟩,Z2672,(R Z4248 u86 86)⟩,⟨⟨(R Z488 u78 78),(R (R (R Z5588 u42 42) u96 96) u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1790,(R (R Z7211 u44 44) u108 108),Z1790,Z1790⟩,(R (R Z2899 u54 54) u64 64),(R Z4820 u93 93)⟩,⟨⟨(R u71 Z740 71),(R (R Z5730 u38 38) u45 45),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2070,Z7537,Z2070,Z2070⟩,Z3382,(R (R (R (R Z5120 u20 20) u48 48) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5245 u86 86) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),(R Z6846 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2541 121),Z7801,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3864⟩,⟨⟨(R u71 Z326 71),Z5502,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1559,(R (R Z7033 u44 44) u108 108),Z1559,Z1559⟩,Z2719,(R (R Z4440 u45 45) u96 96)⟩,⟨⟨Z544,(R Z5623 u96 96),Z544,Z544⟩,⟨Z1834,Z7295,Z1834,Z1834⟩,(R u121 Z2961 121),(R Z4883 u48 48)⟩,⟨⟨(R u1 Z814 1),(R Z5783 u42 42),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2121 121),(R (R Z7627 u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3498,(R (R (R Z5136 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5292 u48 48) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6876,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R (R Z2607 u118 118) u122 122),(R Z3996 u93 93)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5525 u48 48) u93 93) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1663 1),(R Z7072 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2827,Z4727⟩,⟨⟨Z586,(R (R Z5661 u38 38) u100 100),Z586,Z586⟩,⟨Z1921,(R (R Z7430 u44 44) u108 108),Z1921,Z1921⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z5071 u20 20) u84 84) u86 86)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5821 u45 45) u48 48),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2230,(R Z7695 u28 28),Z2230,Z2230⟩,Z3591,(R (R (R Z5156 u20 20) u42 42) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5435 u45 45) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1341,(R Z6922 u28 28),Z1341,Z1341⟩,Z2646,(R (R (R Z4151 u20 20) u42 42) u84 84)⟩,⟨⟨(R u65 Z422 65),(R (R Z5551 u45 45) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1746,(R (R Z7141 u44 44) u108 108),Z1746,Z1746⟩,Z2864,(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R u14 Z654 14),(R Z5704 u100 100),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u7 Z1996 7),Z7473,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3261 u125 125) u128 128),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96)⟩,⟨⟨Z1032,Z6720,Z1032,Z1032⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z7739 u28 28),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3658,(R (R Z5178 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1143 7),Z6794,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7777,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3829⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5473 u45 45),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1430,Z6983,Z1430,Z1430⟩,Z2680,Z4359⟩,⟨⟨Z514,(R (R Z5597 u96 96) u100 100),Z514,Z514⟩,⟨(R Z1814 u100 100),(R Z7248 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2911,(R (R Z4826 u96 96) u100 100)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5761 u42 42) u45 45) u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2077 u100 100),(R (R Z7563 u44 44) u108 108),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3388,(R (R (R Z5124 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5260 u38 38) u45 45) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R (R Z6852 u44 44) u108 108),Z1182,Z1182⟩,⟨(R u121 Z2548 121),(R (R Z7823 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3880⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1597,(R (R Z7049 u44 44) u108 108),Z1597,Z1597⟩,(R (R Z2743 u54 54) u61 61),(R Z4508 u100 100)⟩,⟨⟨Z548,(R (R Z5631 u45 45) u96 96),Z548,Z548⟩,⟨(R (R Z1893 u38 38) u45 45),Z7300,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R u57 Z3019 57),(R (R (R Z5058 u20 20) u84 84) u86 86)⟩,⟨⟨(R u65 Z843 65),(R Z5787 u42 42),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2128 121),(R (R Z7639 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3505,(R (R (R Z5142 u20 20) u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5312 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1277 121),Z6889,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2612 u118 118) u122 122),(R Z4022 u48 48)⟩,⟨⟨(R u71 Z364 71),(R (R Z5530 u93 93) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1694 65),Z7077,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2848,(R (R (R Z4754 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z595 u108 108),(R (R Z5668 u42 42) u100 100),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1954,(R Z7446 u28 28),Z1954,Z1954⟩,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z5090 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z938 u20 20),(R Z5827 u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2239 u108 108) u123 123),(R (R Z7714 u44 44) u108 108),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3614,(R (R (R (R Z5165 u20 20) u45 45) u48 48) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5441 u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1365 u28 28),Z6927,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2655,(R (R (R Z4162 u20 20) u48 48) u84 84)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1758,(R (R Z7154 u44 44) u108 108),Z1758,Z1758⟩,Z2869,(R Z4778 u86 86)⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R (R Z5709 u38 38) u42 42) u45 45),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u71 Z2012 71),Z7482,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3326,(R (R (R (R Z5107 u20 20) u45 45) u84 84) u93 93)⟩,⟨⟨Z1062,Z6737,Z1062,Z1062⟩,⟨Z2432,(R Z7746 u28 28),Z2432,Z2432⟩,Z3763,(R (R Z5183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5227 u45 45) u86 86) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),Z6818,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2507,(R (R Z7783 u44 44) u108 108),Z2507,Z2507⟩,Z3835⟩,⟨⟨(R u7 Z317 7),(R Z5482 u45 45),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6996 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2697,(R (R Z4392 u45 45) u93 93)⟩,⟨⟨Z522,(R (R (R Z5601 u38 38) u48 48) u96 96),Z522,Z522⟩,⟨Z1819,(R (R Z7268 u44 44) u108 108),Z1819,Z1819⟩,(R (R Z2926 u118 118) u128 128),(R (R Z4841 u45 45) u100 100)⟩,⟨⟨(R u14 Z770 14),(R (R Z5768 u42 42) u48 48),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R Z2082 u100 100),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3425,(R (R (R (R Z5128 u20 20) u42 42) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5273 u42 42) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1205 u20 20),Z6858,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2560,(R (R Z7843 u44 44) u108 108),Z2560,Z2560⟩,Z3884⟩,⟨⟨Z334,(R (R (R Z5514 u48 48) u93 93) u96 96),Z334,Z334⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z7058 u28 28),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,Z2761,(R Z4548 u38 38)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5637 u48 48) u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1902,(R Z7353 u28 28),Z1902,Z1902⟩,(R u57 Z3029 57),(R (R (R (R Z5062 u20 20) u38 38) u84 84) u86 86)⟩,⟨⟨(R u65 Z851 65),Z5808,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z7656 u44 44) u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3527,(R (R (R Z5146 u20 20) u38 38) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5423 u45 45) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z6897 u44 44) u108 108),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,Z2623,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R u71 Z368 71),(R (R Z5536 u38 38) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1701 65),Z7084,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2854,(R (R (R Z4758 u20 20) u42 42) u84 84)⟩,⟨⟨Z599,(R (R (R Z5680 u45 45) u48 48) u100 100),Z599,Z599⟩,⟨(R (R Z1974 u110 110) u118 118),Z7456,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3231,(R (R (R Z5094 u20 20) u45 45) u84 84)⟩,⟨⟨Z958,Z5869,Z958,Z958⟩,⟨Z2334,(R (R Z7728 u44 44) u108 108),Z2334,Z2334⟩,Z3618,(R (R (R Z5170 u20 20) u45 45) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5446 u45 45) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1375,Z6937,Z1375,Z1375⟩,(R Z2663 u123 123),(R (R Z4180 u20 20) u84 84)⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z5566 u48 48) u93 93),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R Z1762 u100 100),(R (R Z7168 u44 44) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2875,(R Z4799 u93 93)⟩,⟨⟨(R u7 Z713 7),(R (R Z5713 u38 38) u42 42),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2019 71),Z7503,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3341,(R (R (R Z5112 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),Z6753,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2437,(R Z7753 u28 28),Z2437,Z2437⟩,Z3782,(R (R Z5187 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5236 u38 38) u86 86) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1165 71),(R Z6840 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2518 57),(R (R Z7793 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3860⟩,⟨⟨(R u71 Z321 71),(R Z5489 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1553,(R (R Z7012 u44 44) u108 108),Z1553,Z1553⟩,(R (R Z2715 u84 84) u100 100),(R Z4411 u93 93)⟩,⟨⟨Z538,(R (R Z5615 u42 42) u96 96),Z538,Z538⟩,⟨Z1825,(R (R Z7287 u44 44) u108 108),Z1825,Z1825⟩,(R u57 Z2939 57),(R (R Z4860 u42 42) u45 45)⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5775 u42 42),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u121 Z2112 121),Z7603,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3437,(R (R (R Z5132 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5283 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z6865 u44 44) u108 108),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2589,(R (R Z7851 u44 44) u108 108),Z2589,Z2589⟩,(R (R Z3979 u20 20) u84 84)⟩,⟨⟨(R u7 Z339 7),(R (R Z5519 u93 93) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1614,Z7063,Z1614,Z1614⟩,(R (R Z2770 u118 118) u125 125),(R Z4636 u45 45)⟩,⟨⟨Z577,(R Z5646 u96 96),Z577,Z577⟩,⟨Z1911,Z7368,Z1911,Z1911⟩,(R u57 Z3033 57),(R (R (R (R Z5066 u20 20) u48 48) u84 84) u86 86)⟩,⟨⟨Z859,Z5816,Z859,Z859⟩,⟨Z2189,(R Z7688 u28 28),Z2189,Z2189⟩,Z3572,(R (R (R Z5152 u20 20) u42 42) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5429 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6906,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,Z2640,(R (R (R Z4139 u20 20) u84 84) u96 96)⟩,⟨⟨(R u1 Z398 1),(R (R Z5545 u42 42) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1715,(R Z7128 u28 28),Z1715,Z1715⟩,Z2858,(R (R Z4762 u20 20) u84 84)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5700 u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u7 Z1987 7),Z7469,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3257,(R (R Z5098 u20 20) u84 84)⟩,⟨⟨(R Z967 u84 84),Z6715,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7734 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3642,(R (R (R Z5174 u20 20) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5452 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1384,(R (R Z6942 u44 44) u108 108),Z1384,Z1384⟩,Z2667,(R (R Z4200 u86 86) u93 93)⟩,⟨⟨(R u90 Z480 90),(R Z5576 u93 93),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1773,(R (R Z7198 u44 44) u108 108),Z1773,Z1773⟩,Z2884,(R (R Z4813 u93 93) u96 96)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5725 u38 38) u45 45) u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2030,(R (R Z7518 u44 44) u108 108),Z2030,Z2030⟩,Z3372,(R (R (R (R Z5116 u20 20) u38 38) u84 84) u96 96)⟩,⟨⟨Z1082,Z6764,Z1082,Z1082⟩,⟨Z2444,(R Z7761 u28 28),Z2444,Z2444⟩,Z3801,(R (R Z5191 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5215 u48 48) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1135 7),Z6788,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2453,Z7769,Z2453,Z2453⟩,Z3824⟩,⟨⟨Z286,(R (R Z5466 u42 42) u48 48),Z286,Z286⟩,⟨(R Z1393 u123 123),Z6973,(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2674,(R Z4251 u86 86)⟩,⟨⟨Z493,(R (R (R Z5590 u45 45) u96 96) u100 100),Z493,Z493⟩,⟨Z1805,(R (R Z7223 u44 44) u108 108),Z1805,Z1805⟩,(R (R Z2900 u54 54) u64 64),(R Z4821 u93 93)⟩,⟨⟨(R u71 Z742 71),(R (R Z5732 u38 38) u48 48),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2071,(R (R Z7548 u44 44) u108 108),Z2071,Z2071⟩,Z3384,(R (R (R Z5121 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5246 u86 86) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),Z6848,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2542 121),(R (R Z7808 u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3866⟩,⟨⟨(R u71 Z327 71),Z5503,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1560,Z7037,Z1560,Z1560⟩,Z2735,(R Z4459 u96 96)⟩,⟨⟨Z545,(R (R (R Z5625 u45 45) u48 48) u96 96),Z545,Z545⟩,⟨Z1837,(R Z7297 u28 28),Z1837,Z1837⟩,(R u121 Z2962 121),(R Z4887 u48 48)⟩,⟨⟨(R u1 Z817 1),(R Z5784 u42 42),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2123 121),(R (R Z7628 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3500,(R (R (R Z5137 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5296 u48 48) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z6878 u44 44) u108 108),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R (R Z2608 u118 118) u122 122),(R Z4008 u38 38)⟩,⟨⟨(R u71 Z361 71),(R (R Z5526 u93 93) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1672 1),Z7073,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2830,Z4732⟩,⟨⟨Z589,(R (R (R Z5664 u42 42) u45 45) u100 100),Z589,Z589⟩,⟨Z1922,(R (R Z7440 u44 44) u108 108),Z1922,Z1922⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z5072 u20 20) u84 84) u86 86)⟩,⟨⟨(R u90 Z899 90),(R (R Z5822 u45 45) u48 48),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2233,(R (R Z7701 u44 44) u108 108),Z2233,Z2233⟩,Z3594,(R (R (R Z5157 u20 20) u45 45) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5436 u48 48) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1358,Z6923,Z1358,Z1358⟩,Z2649,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z5553 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1755,Z7143,Z1755,Z1755⟩,Z2865,(R (R Z4767 u20 20) u84 84)⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z5705 u100 100),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u7 Z1997 7),(R (R Z7479 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3263 u123 123) u125 125),(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100)⟩,⟨⟨Z1044,(R (R Z6727 u44 44) u108 108),Z1044,Z1044⟩,⟨Z2428,(R Z7741 u28 28),Z2428,Z2428⟩,Z3663,(R (R Z5180 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5224 u38 38) u86 86) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1145 7),Z6795,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7778 u44 44) u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3830⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5474 u48 48),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u90 Z1436 90),(R (R Z6988 u44 44) u108 108),(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2683,Z4364⟩,⟨⟨Z515,(R (R (R Z5598 u38 38) u42 42) u96 96),Z515,Z515⟩,⟨(R Z1815 u100 100),(R (R (R Z7253 u28 28) u44 44) u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2914,(R (R Z4827 u38 38) u96 96)⟩,⟨⟨(R u71 Z749 71),(R (R Z5763 u42 42) u45 45),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z2078 u100 100),Z7566,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3413,(R (R (R Z5125 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5268 u42 42) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1196,Z6854,Z1196,Z1196⟩,⟨(R u121 Z2550 121),Z7825,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3881⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5510 u38 38) u93 93) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1598,Z7051,Z1598,Z1598⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4516 u38 38) u42 42)⟩,⟨⟨Z551,(R (R Z5632 u48 48) u96 96),Z551,Z551⟩,⟨Z1898,Z7302,Z1898,Z1898⟩,(R u57 Z3020 57),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z5791 u45 45),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2131,Z7641,Z2131,Z2131⟩,Z3506,(R (R (R Z5143 u20 20) u38 38) u84 84)⟩⟩,⟨⟨⟨Z87,(R (R Z5419 u93 93) u100 100),Z87,Z87⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z6891 u28 28),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,Z2613,(R (R (R Z4122 u20 20) u84 84) u86 86)⟩,⟨⟨(R u71 Z365 71),(R (R Z5531 u93 93) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1695 65),(R (R Z7078 u44 44) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2850,(R (R (R Z4755 u20 20) u84 84) u96 96)⟩,⟨⟨(R Z596 u108 108),(R (R Z5669 u42 42) u100 100),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1957,(R (R (R Z7449 u28 28) u44 44) u108 108),Z1957,Z1957⟩,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R Z5091 u20 20) u38 38) u84 84)⟩,⟨⟨(R Z940 u20 20),Z5864,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2240 u108 108) u123 123),Z7716,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3615,(R (R (R Z5166 u20 20) u45 45) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z5442 u96 96),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1369,(R (R Z6928 u44 44) u108 108),Z1369,Z1369⟩,Z2658,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u65 Z431 65),(R (R Z5560 u45 45) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1759 u100 100),Z7157,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2872,(R Z4780 u86 86)⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R (R Z5710 u38 38) u42 42) u48 48),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u71 Z2013 71),(R (R Z7483 u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3333,(R (R (R (R Z5108 u20 20) u48 48) u84 84) u93 93)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R Z6738 u28 28),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2433,(R Z7749 u28 28),Z2433,Z2433⟩,Z3775,(R (R Z5184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5230 u86 86) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1158 71),(R Z6829 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2509 57),(R (R Z7787 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3854⟩,⟨⟨(R u71 Z318 71),(R Z5484 u45 45),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2703,(R (R Z4396 u48 48) u93 93)⟩,⟨⟨Z525,(R (R (R Z5609 u42 42) u45 45) u96 96),Z525,Z525⟩,⟨Z1821,(R (R Z7274 u44 44) u108 108),Z1821,Z1821⟩,(R Z2927 u118 118),(R (R Z4842 u48 48) u100 100)⟩,⟨⟨Z791,(R (R Z5769 u42 42) u48 48),Z791,Z791⟩,⟨Z2083,(R Z7595 u28 28),Z2083,Z2083⟩,Z3427,(R (R (R Z5129 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5275 u42 42) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z6859 u44 44) u108 108),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7844 u44 44) u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3886⟩,⟨⟨(R u7 Z335 7),(R (R Z5515 u93 93) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1603 u93 93) u96 96),Z7059,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4564 u42 42) u48 48)⟩,⟨⟨Z573,(R Z5639 u96 96),Z573,Z573⟩,⟨Z1903,(R (R (R Z7358 u28 28) u44 44) u108 108),Z1903,Z1903⟩,(R u57 Z3030 57),(R (R (R (R Z5063 u20 20) u42 42) u84 84) u86 86)⟩,⟨⟨(R u65 Z853 65),Z5810,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7676,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3528,(R (R (R Z5147 u20 20) u38 38) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5424 u48 48) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6901,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,Z2632,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z369 71),(R (R Z5540 u38 38) u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1703 65),Z7107,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2855,(R (R Z4759 u20 20) u84 84)⟩,⟨⟨Z638,(R (R Z5685 u45 45) u100 100),Z638,Z638⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z7457 u44 44) u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z5095 u20 20) u48 48) u84 84)⟩,⟨⟨Z961,Z5871,Z961,Z961⟩,⟨Z2336,(R (R Z7729 u44 44) u108 108),Z2336,Z2336⟩,Z3619,(R (R (R Z5171 u20 20) u45 45) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5447 u48 48) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1378,Z6938,Z1378,Z1378⟩,(R Z2664 u123 123),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u90 Z469 90),(R (R Z5571 u48 48) u93 93),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1763,Z7173,Z1763,Z1763⟩,Z2876,(R Z4800 u96 96)⟩,⟨⟨(R u7 Z714 7),(R (R Z5714 u38 38) u42 42),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2021 71),(R (R Z7508 u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3351,(R (R (R Z5113 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z1075 u93 93),(R Z6754 u28 28),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2439,(R (R (R Z7755 u28 28) u44 44) u108 108),Z2439,Z2439⟩,Z3784,(R (R Z5188 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5241 u86 86) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),(R Z6841 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2524 57),Z7796,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3861⟩,⟨⟨(R u71 Z322 71),(R Z5493 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1554,(R (R Z7018 u44 44) u108 108),Z1554,Z1554⟩,(R (R Z2716 u84 84) u100 100),(R Z4416 u93 93)⟩,⟨⟨Z540,(R (R Z5616 u42 42) u96 96),Z540,Z540⟩,⟨Z1828,(R (R Z7288 u44 44) u108 108),Z1828,Z1828⟩,(R u57 Z2941 57),(R (R Z4861 u42 42) u48 48)⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5779 u42 42),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u121 Z2115 121),(R (R Z7608 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3456,(R (R (R Z5133 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5285 u45 45) u48 48) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6867,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2590,(R (R Z3980 u20 20) u84 84)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5521 u38 38) u93 93) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7064 u44 44) u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2771 u125 125),(R Z4644 u45 45)⟩,⟨⟨Z578,(R Z5647 u96 96),Z578,Z578⟩,⟨Z1914,(R (R Z7393 u44 44) u108 108),Z1914,Z1914⟩,(R u57 Z3034 57),(R (R (R Z5067 u20 20) u84 84) u86 86)⟩,⟨⟨Z864,(R (R Z5818 u45 45) u48 48),Z864,Z864⟩,⟨Z2207,(R Z7689 u28 28),Z2207,Z2207⟩,Z3574,(R (R (R Z5153 u20 20) u42 42) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5431 u96 96) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u90 Z1328 90),(R (R Z6913 u44 44) u108 108),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2642,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩,⟨⟨(R u65 Z415 65),(R (R Z5548 u42 42) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1735 u38 38),(R Z7132 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2859,(R (R Z4763 u20 20) u84 84)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5701 u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u7 Z1990 7),(R (R Z7470 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z5099 u20 20) u84 84)⟩,⟨⟨(R Z968 u84 84),Z6716,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7736 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3645,(R (R (R Z5175 u20 20) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5453 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1389 u123 123),Z6945,(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z2668,(R (R Z4204 u86 86) u96 96)⟩,⟨⟨Z481,(R Z5580 u93 93),Z481,Z481⟩,⟨Z1782,Z7200,Z1782,Z1782⟩,Z2885,(R (R Z4815 u38 38) u93 93)⟩,⟨⟨(R u71 Z733 71),(R (R Z5726 u38 38) u45 45),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z2058,Z7520,Z2058,Z2058⟩,Z3373,(R (R (R (R Z5117 u20 20) u42 42) u84 84) u96 96)⟩,⟨⟨Z1088,(R (R Z6775 u44 44) u108 108),Z1088,Z1088⟩,⟨Z2446,(R (R (R Z7763 u28 28) u44 44) u108 108),Z2446,Z2446⟩,Z3803,(R (R Z5192 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5217 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1139 7),(R (R Z6789 u44 44) u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2489,(R (R Z7772 u44 44) u108 108),Z2489,Z2489⟩,Z3825⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5471 u42 42),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u90 Z1423 90),(R (R Z6978 u44 44) u108 108),(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2677,(R Z4316 u93 93)⟩,⟨⟨Z503,(R (R Z5595 u96 96) u100 100),Z503,Z503⟩,⟨Z1808,Z7227,Z1808,Z1808⟩,(R (R Z2904 u54 54) u64 64),(R Z4824 u93 93)⟩,⟨⟨(R u71 Z745 71),(R (R Z5736 u38 38) u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2072,(R (R Z7557 u44 44) u108 108),Z2072,Z2072⟩,Z3385,(R (R (R Z5122 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5248 u42 42) u86 86) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),Z6849,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2544 121),Z7810,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3868⟩,⟨⟨(R u71 Z328 71),Z5507,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1565,Z7042,Z1565,Z1565⟩,(R (R Z2740 u54 54) u61 61),(R Z4464 u96 96)⟩,⟨⟨Z546,(R (R Z5626 u45 45) u96 96),Z546,Z546⟩,⟨(R Z1839 u44 44),Z7298,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u121 Z2963 121),(R Z4888 u48 48)⟩,⟨⟨(R u1 Z823 1),(R Z5785 u42 42),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2125 121),(R (R Z7629 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3501,(R (R (R (R Z5138 u20 20) u38 38) u42 42) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5298 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z6879 u44 44) u108 108),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R Z2610 u122 122),(R Z4010 u42 42)⟩,⟨⟨(R u71 Z362 71),(R (R Z5528 u93 93) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1689 65),Z7074,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2836,(R (R (R Z4751 u20 20) u84 84) u86 86)⟩,⟨⟨Z593,(R (R (R Z5665 u42 42) u48 48) u100 100),Z593,Z593⟩,⟨Z1923,(R Z7444 u28 28),Z1923,Z1923⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z5088 u20 20) u84 84) u93 93)⟩,⟨⟨(R u90 Z910 90),(R Z5824 u45 45),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z2236 u108 108) u123 123),Z7703,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3596,(R (R Z5162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5437 u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1363 u28 28),Z6924,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2651,(R (R Z4156 u20 20) u84 84)⟩,⟨⟨(R u65 Z427 65),(R Z5556 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1756,Z7145,Z1756,Z1756⟩,Z2866,(R (R Z4772 u86 86) u100 100)⟩,⟨⟨(R u14 Z657 14),(R Z5706 u100 100),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u71 Z2007 71),Z7480,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3318,(R (R (R (R Z5104 u20 20) u38 38) u84 84) u93 93)⟩,⟨⟨Z1046,Z6732,Z1046,Z1046⟩,⟨Z2429,(R Z7743 u28 28),Z2429,Z2429⟩,Z3756,(R (R Z5181 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5225 u42 42) u86 86) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1146 7),(R (R Z6802 u44 44) u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7780,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3832⟩,⟨⟨(R u7 Z309 7),Z5476,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6990,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2693,(R (R Z4372 u93 93) u96 96)⟩,⟨⟨Z518,(R (R Z5599 u38 38) u96 96),Z518,Z518⟩,⟨(R Z1816 u100 100),(R Z7255 u28 28),(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2923,(R Z4836 u96 96)⟩,⟨⟨(R u71 Z751 71),(R (R Z5765 u42 42) u45 45),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2079 u100 100),(R Z7588 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3422,(R (R (R Z5126 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5269 u42 42) u45 45) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1197,Z6855,Z1197,Z1197⟩,⟨(R u121 Z2551 121),(R (R Z7828 u44 44) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3882⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5511 u42 42) u93 93) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1600 u93 93) u96 96),Z7055,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,Z2757,(R (R Z4524 u38 38) u45 45)⟩,⟨⟨Z557,(R (R Z5635 u48 48) u96 96),Z557,Z557⟩,⟨Z1899,(R (R Z7303 u44 44) u108 108),Z1899,Z1899⟩,(R u57 Z3021 57),(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96)⟩,⟨⟨(R u65 Z847 65),(R Z5792 u45 45),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2171,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2171,Z2171⟩,Z3519,(R (R (R Z5144 u20 20) u38 38) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5420 u38 38) u93 93),Z88,Z88⟩,⟨(R u90 Z1316 90),Z6892,(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2619,(R (R (R Z4124 u20 20) u84 84) u86 86)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5534 u38 38) u45 45) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1698 65),Z7080,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2852,(R (R (R Z4756 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z597 u108 108),(R (R Z5670 u42 42) u100 100),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1963,(R Z7451 u28 28),Z1963,Z1963⟩,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z5092 u20 20) u42 42) u84 84)⟩,⟨⟨(R Z942 u20 20),Z5866,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2241 u123 123),(R (R Z7723 u44 44) u108 108),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3616,(R (R (R Z5167 u20 20) u45 45) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5443 u38 38) u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1372,Z6934,Z1372,Z1372⟩,(R Z2660 u123 123),(R (R Z4172 u20 20) u84 84)⟩,⟨⟨Z436,(R (R Z5563 u45 45) u93 93),Z436,Z436⟩,⟨(R Z1760 u100 100),(R (R Z7163 u44 44) u108 108),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2873,(R Z4781 u86 86)⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R (R Z5711 u38 38) u42 42),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R u71 Z2016 71),(R (R Z7484 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3335,(R (R (R Z5109 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z1072 u86 86),(R (R Z6744 u44 44) u108 108),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2434,(R (R (R Z7750 u28 28) u44 44) u108 108),Z2434,Z2434⟩,Z3776,(R (R Z5185 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5233 u86 86) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1161 71),(R (R Z6835 u44 44) u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2512 57),Z7789,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3858⟩,⟨⟨(R u71 Z319 71),(R Z5485 u45 45),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6999 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R Z2713 u100 100),(R Z4399 u93 93)⟩,⟨⟨Z529,(R (R (R Z5610 u42 42) u48 48) u96 96),Z529,Z529⟩,⟨Z1822,Z7276,Z1822,Z1822⟩,(R (R Z2928 u118 118) u128 128),(R Z4846 u100 100)⟩,⟨⟨Z802,(R (R Z5770 u42 42) u48 48),Z802,Z802⟩,⟨(R u57 Z2097 57),(R Z7596 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3428,(R (R (R (R Z5130 u20 20) u45 45) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5276 u42 42) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z6861,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7845 u44 44) u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3895⟩,⟨⟨(R u7 Z336 7),(R (R Z5516 u93 93) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1604 u96 96),Z7060,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4624 u45 45) u48 48)⟩,⟨⟨Z574,(R Z5642 u96 96),Z574,Z574⟩,⟨Z1905,(R Z7360 u28 28),Z1905,Z1905⟩,(R u57 Z3031 57),(R (R (R Z5064 u20 20) u84 84) u86 86)⟩,⟨⟨(R u65 Z854 65),Z5811,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7683 u44 44) u108 108),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3545,(R (R (R (R Z5149 u20 20) u42 42) u45 45) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5425 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 Z1322 90),Z6903,(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2634,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5543 u42 42) u45 45) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1704 65),Z7111,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2856,(R (R (R Z4760 u20 20) u45 45) u84 84)⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5698 u100 100),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7459,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R Z964 u84 84),Z5872,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2339,Z7732,Z2339,Z2339⟩,Z3620,(R (R (R Z5172 u20 20) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5448 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1379,Z6939,Z1379,Z1379⟩,(R Z2665 u123 123),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z470,(R Z5572 u93 93),Z470,Z470⟩,⟨(R Z1764 u100 100),Z7191,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2877,(R Z4801 u100 100)⟩,⟨⟨(R u7 Z716 7),(R (R Z5715 u38 38) u42 42),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2022 71),Z7510,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3352,(R (R (R Z5114 u20 20) u84 84) u93 93)⟩,⟨⟨Z1077,(R (R Z6760 u44 44) u108 108),Z1077,Z1077⟩,⟨Z2441,(R Z7757 u28 28),Z2441,Z2441⟩,Z3786,(R (R Z5189 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5242 u86 86) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R Z6843 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2535 121),Z7798,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3862⟩,⟨⟨(R u71 Z324 71),Z5498,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1557,(R (R Z7027 u44 44) u108 108),Z1557,Z1557⟩,(R (R Z2717 u84 84) u100 100),(R Z4420 u93 93)⟩,⟨⟨Z541,(R (R Z5617 u45 45) u96 96),Z541,Z541⟩,⟨Z1830,(R (R Z7289 u44 44) u108 108),Z1830,Z1830⟩,(R u57 Z2946 57),Z4874⟩,⟨⟨(R Z809 u96 96),(R Z5780 u42 42),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u121 Z2117 121),(R (R Z7614 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3489,(R (R (R Z5134 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5286 u45 45) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z6870 u44 44) u108 108),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,Z2596,(R Z3984 u86 86)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5522 u42 42) u93 93) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7070,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2825,Z4691⟩,⟨⟨Z580,(R Z5652 u96 96),Z580,Z580⟩,⟨Z1919,(R (R Z7407 u44 44) u108 108),Z1919,Z1919⟩,Z3071,(R (R (R Z5068 u20 20) u84 84) u86 86)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5819 u45 45) u48 48),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2226,(R Z7692 u28 28),Z2226,Z2226⟩,Z3575,(R (R (R Z5154 u20 20) u42 42) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5432 u38 38) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z6919,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,Z2643,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨(R u65 Z418 65),(R (R Z5549 u42 42) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1743,(R (R (R Z7133 u28 28) u44 44) u108 108),Z1743,Z1743⟩,Z2860,(R (R Z4764 u20 20) u84 84)⟩,⟨⟨(R Z651 u93 93),(R Z5702 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u7 Z1993 7),Z7471,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨Z969,Z6717,Z969,Z969⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z7737 u28 28) u44 44) u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3647,(R (R (R Z5176 u20 20) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5454 u38 38) u42 42),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1390 u123 123),Z6950,(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z2669,(R (R Z4216 u42 42) u86 86)⟩,⟨⟨(R u90 Z482 90),(R Z5583 u93 93),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1787,Z7203,Z1787,Z1787⟩,Z2888,(R Z4817 u93 93)⟩,⟨⟨(R u71 Z736 71),(R (R Z5728 u38 38) u45 45),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z2059,(R (R (R Z7527 u28 28) u44 44) u108 108),Z2059,Z2059⟩,Z3375,(R (R (R Z5118 u20 20) u84 84) u96 96)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6782,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2449,(R (R (R Z7764 u28 28) u44 44) u108 108),Z2449,Z2449⟩,Z3805,(R (R Z5208 u86 86) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22852 ok22852)
