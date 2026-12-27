import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s41035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 5682227753418909384712) (lf 57349)) (node (lf 1318945) (lf 1026919680147488820) (lf 1318945) (lf 1318945)) (node (lf 35738356211759) (lf 9150404801462079504412) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457315920) (lf 1008906378532274230) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1188963496839159814) (lf 3408183) (lf 8781343810401557757964) (lf 1188963496839159814)) (node (lf 99517413499013) (lf 116554004594699) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035941177349128326) (lf 7822230229749414133804) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 8634112159970596012096) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731940489) (lf 3342697) (lf 8560081966206000955414) (lf 9731940489)) (node (lf 24741897609229) (lf 864776894657298456) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771728) (lf 9150566939844758159404) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 69826438324271) (lf 8634058127770183745620) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18143619768341) (lf 819740897712504843) (lf 999907981276201030) (lf 18143619768341)) (node (lf 12282405043) (lf 1026937269984591896) (lf 12282405043) (lf 12282405043)) (node (lf 136904298930389) (lf 9371900851529957670964) (lf 136904298930389) (lf 136904298930389)) (node (lf 2040053) (lf 9371999957110039068772) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1204357) (lf 3195157) (lf 6272631650169745866760) (lf 1204357)) (node (lf 123708011454623) (lf 954863185621057590) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115221553312) (lf 123155772080156) (lf 106115221553312) (lf 106115221553312)) (node (lf 1013430876934635680) (lf 8855491097756464660534) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 9887652997286160605194) (lf 3211591) (lf 8781695091172493295628) (lf 9887652997286160605194)) (node (lf 15503581351) (lf 123154362794070) (lf 15503581351) (lf 15503581351)) (node (lf 14027415749) (lf 8412535047308448284716) (lf 14027415749) (lf 14027415749)) (node (lf 136905372803303) (lf 139652204838996) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3422740499) (lf 3359091) (lf 7453250302382673575962) (lf 3422740499)) (node (lf 1433647) (lf 1008900880973791256) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 9371981911925203976236) (lf 6107586579) (lf 6107586579)) (node (lf 131407411994799) (lf 9371981933915436531796) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85232590831888008332066826) (lf 1080949681536499740) (lf 8781695123058330501190) (lf 85232590831888008332066826)) (node (lf 1098979476296319140) (lf 1144034160575987736) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610379350171) (lf 8486511179185817124916) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712130791) (lf 1103478674856214536) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1409359877) (lf 3277083) (lf 8191327221019652587528) (lf 1409359877)) (node (lf 3422871587) (lf 981890277923356679) (lf 3422871587) (lf 3422871587)) (node (lf 15235342531) (lf 981870486714236956) (lf 15235342531) (lf 15235342531)) (node (lf 55531981545509) (lf 8043735284817523802176) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 385035) (lf 3391829) (lf 7969759133148945661972) (lf 385035)) (node (lf 15637815461) (lf 1053962168632688730) (lf 15637815461) (lf 15637815461)) (node (lf 1062970472298791108) (lf 116559775957036) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 131407546245291) (lf 125359358771296) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 828753601907441700) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 1144013269854748696) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237781) (lf 8855256909476329340980) (lf 121510599237781) (lf 121510599237781)) (node (lf 1657386792662138928) (lf 1144039658134208598) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 18143888187405) (lf 11543863340) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802102669479) (lf 7084324429206577840156) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 9371999930721760002100) (lf 15101304989) (lf 15101304989)) (node (lf 1121531563521802424) (lf 1103469879568367636) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 13221666949) (lf 3260711) (lf 7969660049559096819724) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 15033491552) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369543813) (lf 9150593952646429409308) (lf 15369543813) (lf 15369543813)) (node (lf 56631493189671) (lf 8412697187890150195264) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695879) (lf 3277151) (lf 7305631311597431685142) (lf 1695879)) (node (lf 10994466657705893576714) (lf 1053967664244621323) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 8855392013067104190508) (lf 7449862223) (lf 7449862223)) (node (lf 1974509) (lf 136355146301546) (lf 1974509) (lf 1974509))) (node (node (lf 1237015) (lf 119855827861528) (lf 1071957877524906022) (lf 1237015)) (node (lf 11879686289) (lf 1053947873035026456) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 119858847760436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974899) (lf 9371981937213971415130) (lf 974899) (lf 974899))) (node (node (lf 2214846487) (lf 819754091852234763) (lf 2214846487) (lf 2214846487)) (node (lf 16711622837) (lf 810733700605444124) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 125356540198966) (lf 123710025195679) (lf 123710025195679)) (node (lf 17114710238) (lf 1103500666968145956) (lf 17114710238) (lf 17114710238))))) (node (node (node (node (lf 548869) (lf 3178765) (lf 5903624711100845686792) (lf 548869)) (node (lf 35736342732825) (lf 1080962874132037639) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823216672815) (lf 864776896133988380) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401054597152) (lf 1116992771199778870) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 106507) (lf 3162431) (lf 7453232280287582666764) (lf 106507)) (node (lf 8412526040113556504708) (lf 1008922873824018516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175256455500754599946) (lf 8412526040109193527340) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8781695141208057757862) (lf 9371999937318829768768) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10805715081) (lf 3457387) (lf 999900282413105174) (lf 10805715081)) (node (lf 97318390292621) (lf 1008892084880637976) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 8634085127377715462188) (lf 15101206673) (lf 15101206673)) (node (lf 110621361574202983892762670) (lf 8412724220483030745172) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 48930482233367) (lf 10470121500) (lf 999917876880851032) (lf 48930482233367)) (node (lf 1499315) (lf 1117009263874179096) (lf 1499315) (lf 1499315)) (node (lf 16644776148) (lf 1053941275965440052) (lf 16644776148) (lf 16644776148)) (node (lf 2023543) (lf 9150639029324633423974) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204359) (lf 3162391) (lf 8191102041038283653128) (lf 1204359)) (node (lf 123708011454609) (lf 1008906378532012043) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115221553312) (lf 131951865233436) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181492323) (lf 9372026953419035902006) (lf 7181492323) (lf 7181492323))) (node (node (lf 10537279629) (lf 3342663) (lf 8191029990041315360788) (lf 10537279629)) (node (lf 11879637157) (lf 128649974693899) (lf 11879637157) (lf 11879637157)) (node (lf 14832722117) (lf 9371765739143089799212) (lf 14832722117) (lf 14832722117)) (node (lf 16712016101) (lf 15435874390) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161191059) (lf 3252619) (lf 7969741125347505913888) (lf 14161191059)) (node (lf 7449485359) (lf 1116987273641295896) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 9150666019036560490540) (lf 14698569923) (lf 14698569923)) (node (lf 9372026984762366017742) (lf 9150666041026793046100) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10537361555) (lf 1144000075715018759) (lf 10537361555) (lf 10537361555)) (node (lf 1499191) (lf 1080987063388209176) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 9371954894725486215220) (lf 122610245001371) (lf 122610245001371)) (node (lf 16577781943) (lf 1103496267042521096) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483134469) (lf 3211553) (lf 5682263784414951669772) (lf 2483134469)) (node (lf 12013838499) (lf 1053947873035026443) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1080949679992782876) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 8634031095177303195712) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647215) (lf 3539285) (lf 972878684514615316) (lf 647215)) (node (lf 12416589961) (lf 1117012562409111563) (lf 12416589961) (lf 12416589961)) (node (lf 1062970471896088716) (lf 125355869110316) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 131407411765419) (lf 136354475212896) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117108525670547) (lf 3506559) (lf 972878685588357156) (lf 117108525670547)) (node (lf 62126769446929) (lf 1008906378532012056) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002018649834406036) (lf 7822284277342989189172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 1144046255204073558) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88521223397517) (lf 94563771711495) (lf 88521223397517) (lf 88521223397517)) (node (lf 1107986675685277846) (lf 8043555121041219354652) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1826911) (lf 105565330604086) (lf 1826911) (lf 1826911)) (node (lf 2007261) (lf 1103489670777962516) (lf 2007261) (lf 2007261)))) (node (node (node (lf 188423) (lf 3195179) (lf 6051207673089068548108) (lf 188423)) (node (lf 10773348927599370608644) (lf 15301959780) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 56630687883331) (lf 9371972895929856196636) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777123) (lf 9371927879724791709760) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7600842271574581133446) (lf 3440993) (lf 8560009908611962896406) (lf 7600842271574581133446)) (node (lf 129204361732267) (lf 1117019160485757030) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 1008900880974135340) (lf 16040730831) (lf 16040730831)) (node (lf 1941677) (lf 139654620758136) (lf 1941677) (lf 1941677))) (node (node (lf 47830836387863) (lf 125353386082328) (lf 7969786166841337839658) (lf 47830836387863)) (node (lf 132503030833297) (lf 704536) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 128654940913716) (lf 53332287348821) (lf 53332287348821)) (node (lf 1666396739890462770) (lf 9150666044325327929434) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 4228112411) (lf 12080701492) (lf 4228112411) (lf 4228112411)) (node (lf 1458346) (lf 8486313007608072929308) (lf 1458346) (lf 1458346)) (node (lf 140202699612319) (lf 136351656640566) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227907) (lf 1103500667370799146) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286731) (lf 3293453) (lf 6493929528659879837704) (lf 286731)) (node (lf 53328528744465) (lf 1116991671687872523) (lf 53328528744465) (lf 53328528744465)) (node (lf 96114251527134608588390430) (lf 8486367050803601473564) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025113761) (lf 9150566945342316298294) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1155211) (lf 3408193) (lf 8560054939110678544396) (lf 1155211)) (node (lf 10846928735012479320070) (lf 1035944471588290644) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893198019) (lf 9150395803058917769260) (lf 13893198019) (lf 13893198019)) (node (lf 1908841) (lf 14227783764) (lf 1908841) (lf 1908841))) (node (node (lf 14027071633) (lf 3285391) (lf 7969885235038023893014) (lf 14027071633)) (node (lf 97318390243469) (lf 1116978477548142616) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 8486529189186280128556) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 9371954912317672259668) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48929945329673) (lf 85767678558219) (lf 1071984267011932264) (lf 48929945329673)) (node (lf 1466515) (lf 125351037157400) (lf 1466515) (lf 1466515)) (node (lf 52232909905995) (lf 8265123228703135580212) (lf 52232909905995) (lf 52232909905995)) (node (lf 8121147447) (lf 9150666053121420951658) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335435) (lf 3293463) (lf 101164197068808) (lf 1335435)) (node (lf 8265006124671624773776) (lf 12885426183) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 8043735265026314502172) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 123158187999296) (lf 15369789635) (lf 15369789635))) (node (node (lf 11610988677) (lf 3342667) (lf 828750302298767380) (lf 11610988677)) (node (lf 12416589991) (lf 136348502523990) (lf 12416589991) (lf 12416589991)) (node (lf 15906463885) (lf 8043645201829859950636) (lf 15906463885) (lf 15906463885)) (node (lf 61030076801099) (lf 17046683734) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12013756563) (lf 3449251) (lf 999887084515213344) (lf 12013756563)) (node (lf 4228243495) (lf 98961818288152) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 100067638165556) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372026984762097385646) (lf 1053962166686400598) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14698111123) (lf 810742494416699403) (lf 14698111123) (lf 14698111123)) (node (lf 11437260579116744491030) (lf 1117018059967332376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 990912328639266970) (lf 9150611980239078457396) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 206716307161192) (lf 1103464381473275916) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 6272559594774731063308) (lf 9463472261)) (node (lf 15235113123) (lf 1116998269764829248) (lf 15235113123) (lf 15235113123)) (node (lf 1459221259480481796) (lf 8634058096983858167836) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9003074085041039229092) (lf 981890277923536960) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1302673) (lf 3490135) (lf 8191246162823429537812) (lf 1302673)) (node (lf 828759099600830600) (lf 1053965467167572064) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465223) (lf 136350985551916) (lf 5436465223) (lf 5436465223)) (node (lf 1071986469458493610) (lf 131956697071716) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117110136348821) (lf 94567060045848) (lf 101166210334758) (lf 117110136348821)) (node (lf 11216124835161333678096) (lf 1144014369366392856) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106587207) (lf 8412580087702768582708) (lf 48934106587207) (lf 48934106587207)) (node (lf 132506789224625) (lf 9371954915616207143002) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 121506840682637) (lf 1026915279751708683) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115288719541) (lf 8633850931400998748188) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825498701911) (lf 8412580088802280210486) (lf 69825498701911) (lf 69825498701911)) (node (lf 69826438225983) (lf 1103500665894404116) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1237127) (lf 3211569) (lf 6272586616372495335436) (lf 1237127)) (node (lf 99517413499043) (lf 16107233392) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504384708614) (lf 9150638988642703196188) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407277777063) (lf 8855446067257749012544) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473613) (lf 3391845) (lf 7969732112650693017622) (lf 3288473613)) (node (lf 15772016811) (lf 1144042957273284714) (lf 15772016811) (lf 15772016811)) (node (lf 14966972615) (lf 1080958476085805100) (lf 14966972615) (lf 14966972615)) (node (lf 62129856929871) (lf 1035944469373567060) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 84023517438318590189256710) (lf 136347495104523) (lf 936849889374634032) (lf 84023517438318590189256710)) (node (lf 132504104607889) (lf 15435874328) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348761) (lf 954862082821095476) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007219) (lf 9150612004428334268512) (lf 2007219) (lf 2007219))) (node (node (lf 6375858207) (lf 954862082686615563) (lf 6375858207) (lf 6375858207)) (node (lf 11946770586) (lf 9371756723147742019612) (lf 11946770586) (lf 11946770586)) (node (lf 9371954918371161129118) (lf 8265096208204882935862) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326211) (lf 134704671424600) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548899) (lf 3244303) (lf 8559964864919107715080) (lf 548899)) (node (lf 87046201075363972919820304) (lf 864791188308672523) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 9371810766343270563868) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764496) (lf 9150611981338590085174) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1155085) (lf 3227973) (lf 972878683977744396) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 1080980466318344203) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772246211) (lf 7822239236948668891180) (lf 15772246211) (lf 15772246211)) (node (lf 66528037642341) (lf 126458065109076) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1543675923) (lf 3408241) (lf 8781623039076013375510) (lf 1543675923)) (node (lf 1062946280693907620) (lf 11543085080) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 9371972904725949218860) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735759) (lf 9150611997831264501844) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330573015638421454856) (lf 1026906486007955484) (lf 8781695121958818873412) (lf 10330573015638421454856)) (node (lf 1387137825643986964) (lf 1008926169741606936) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224209946) (lf 8855419039062914973748) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 7986798679) (lf 1103463281693196296) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597603) (lf 3522841) (lf 1071957875511640072) (lf 1597603)) (node (lf 2617548835) (lf 954868679756480519) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 8634031075386093895708) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 131954281152576) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 3260753) (lf 7969732111551181389844) (lf 253969)) (node (lf 15637880999) (lf 1008926172358901850) (lf 15637880999) (lf 15637880999)) (node (lf 14832771213) (lf 8633941012189639344172) (lf 14832771213) (lf 14832771213)) (node (lf 1630363545429098538) (lf 128657491050586) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 29139004497941) (lf 3187075) (lf 7969885240535582031904) (lf 29139004497941)) (node (lf 11879702695) (lf 1035926877187244056) (lf 11879702695) (lf 11879702695)) (node (lf 1531270608053633044) (lf 8264961099116549947444) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 62129856913457) (lf 1080987063388209238) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888236557) (lf 864785690750451723) (lf 18143888236557) (lf 18143888236557)) (node (lf 11437512784544503480342) (lf 1117024657037197336) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810651) (lf 9150620987438333214772) (lf 1810651) (lf 1810651)) (node (lf 136905775325369) (lf 1103500665357533196) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 7231790286609372577804) (lf 10000375941)) (node (lf 55528894275619) (lf 14228185172) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543875) (lf 8412724189696705167388) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 1053947873035206720) (lf 1892455) (lf 1892455))) (node (node (lf 1433739) (lf 3391835) (lf 8560262109091584475156) (lf 1433739)) (node (lf 1044936280432230536) (lf 1117015861950873696) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6375989323) (lf 8265096202707324796972) (lf 6375989323) (lf 6375989323)) (node (lf 15906726117) (lf 131956831289446) (lf 15906726117) (lf 15906726117))) (node (node (lf 954862087519248530) (lf 1105944) (lf 936849888703545382) (lf 954862087519248530)) (node (lf 12953460911) (lf 981890277923356696) (lf 12953460911) (lf 12953460911)) (node (lf 52232641470535) (lf 9150449850652492824628) (lf 52232641470535) (lf 52232641470535)) (node (lf 1085498367650955440) (lf 9150612001129799385178) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 990878240020267148) (lf 1116987274648551468) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 136902151184567) (lf 6715425576528734748700) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451407) (lf 116560447045686) (lf 69825364451407) (lf 69825364451407)) (node (lf 140204310388959) (lf 1103492969715548186) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 9739988966106397196292) (lf 3277107) (lf 7674539165976971395084) (lf 9739988966106397196292)) (node (lf 15369347237) (lf 17046757502) (lf 15369347237) (lf 15369347237)) (node (lf 113263053914246) (lf 9372062967922403770396) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407143526567) (lf 8634103152771341254720) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957257) (lf 3359079) (lf 8560036930209727168534) (lf 5435957257)) (node (lf 26941055131685) (lf 1144046255204073483) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192783) (lf 8412697176895033917484) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438324327) (lf 1144030862041071700) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 86871553228934) (lf 810733698323546119) (lf 118759604551742) (lf 86871553228934)) (node (lf 3557187619) (lf 17046683672) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865689) (lf 8486457135990288580660) (lf 66526426865689) (lf 66526426865689)) (node (lf 1859795) (lf 8855473108646722584676) (lf 1859795) (lf 1859795))) (node (node (lf 10671579287) (lf 981883680853491719) (lf 10671579287) (lf 10671579287)) (node (lf 434221) (lf 8264961085922410414108) (lf 434221) (lf 434221)) (node (lf 53332690018385) (lf 8855392018564662329398) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 1103503968992739416) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3260681) (lf 6051162634893771505672) (lf 90117)) (node (lf 53328528793629) (lf 1026919677798285323) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823350956087) (lf 9371765730346996776988) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457315872) (lf 1026920777310191670) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 9731907717) (lf 3424567) (lf 7969714092754625363980) (lf 9731907717)) (node (lf 125906229502117) (lf 981901276059746388) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 810742496698466348) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 9150620994035402981440) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715085) (lf 3359083) (lf 101165136592918) (lf 10805715085)) (node (lf 3288703013) (lf 10469212184) (lf 3288703013) (lf 3288703013)) (node (lf 15101206735) (lf 9371927868729675431980) (lf 15101206735) (lf 15101206735)) (node (lf 110620845065368920025317422) (lf 8855419056655101018196) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13745439023113) (lf 864776899422322716) (lf 1071965575314260038) (lf 13745439023113)) (node (lf 1482931) (lf 1035944469373550616) (lf 1482931) (lf 1482931)) (node (lf 136354476007636) (lf 981883680853770292) (lf 136354476007636) (lf 136354476007636)) (node (lf 2007269) (lf 9150666049822886068324) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1335429) (lf 3227925) (lf 6493992579054663139336) (lf 1335429)) (node (lf 106113677893777) (lf 100064618528822) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953518256) (lf 125354795368476) (lf 12953518256) (lf 12953518256)) (node (lf 1859683) (lf 9150639002936354357302) (lf 1859683) (lf 1859683))) (node (node (lf 9887652997285959254020) (lf 3227975) (lf 5903633724897170210836) (lf 9887652997285959254020)) (node (lf 15503646887) (lf 123151745466379) (lf 15503646887) (lf 15503646887)) (node (lf 14832771275) (lf 8633895976193365557292) (lf 14832771275) (lf 14832771275)) (node (lf 16175145191) (lf 14630469718) (lf 16175145191) (lf 16175145191))) (node (node (lf 10134659219) (lf 3391859) (lf 972878684917268506) (lf 10134659219)) (node (lf 3288719403) (lf 1026915279751708696) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 8855491092258906521644) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485263) (lf 8855491114249139077204) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10404368998033136959498) (lf 1080949679992307723) (lf 8781695128555888640080) (lf 10404368998033136959498)) (node (lf 1098979476296319124) (lf 1026943867054456856) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733373595) (lf 8634085131775761973300) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130743) (lf 134699301715976) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483101701) (lf 3293467) (lf 8560262102494514708488) (lf 2483101701)) (node (lf 6644097059) (lf 981890277923356683) (lf 6644097059) (lf 6644097059)) (node (lf 14161633475) (lf 1026906483659030556) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 8265096213702441074752) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647179) (lf 3424597) (lf 7969786154746709934100) (lf 647179)) (node (lf 12416491657) (lf 1053962166686400523) (lf 12416491657) (lf 12416491657)) (node (lf 990906280788394124) (lf 11543429164) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 130307900137643) (lf 126458870415456) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 7969759141945038684196) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 12214255640) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 9150404814656219037748) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792259289136) (lf 1080990361923141718) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 2214830101) (lf 954857684640038919) (lf 2214830101) (lf 2214830101)) (node (lf 135802102669463) (lf 94568469331996) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810645) (lf 9150666023434607001652) (lf 1810645) (lf 1810645)) (node (lf 9187586568371679461560) (lf 1103473178103300116) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 8191020978444014092300) (lf 13221798021)) (node (lf 10773348927599370608674) (lf 15301640199) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377182341) (lf 9371954881531346681884) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 8634058116775067467840) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433759) (lf 3318163) (lf 7674566193072293806102) (lf 1433759)) (node (lf 90068884478223274941366282) (lf 1080989262411497483) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 9150539918246993887276) (lf 14027448523) (lf 14027448523)) (node (lf 16175177901) (lf 139653681234026) (lf 16175177901) (lf 16175177901))) (node (node (lf 30238247673875) (lf 119852807421963) (lf 7969930279830390702118) (lf 30238247673875)) (node (lf 16174686381) (lf 1080969471201902616) (lf 16174686381) (lf 16174686381)) (node (lf 103367511405016791359471638) (lf 123157382692916) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 811091) (lf 8855491117547673960538) (lf 811091) (lf 811091))) (node (node (lf 4228128799) (lf 864790088797028359) (lf 4228128799) (lf 4228128799)) (node (lf 16711688377) (lf 8043591149838238384156) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862863) (lf 126456051843126) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162371) (lf 134702523793446) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 828743704423596040) (lf 155655)) (node (lf 53328528777241) (lf 1080962874132037643) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216672799) (lf 8043645193033766928412) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025212065) (lf 1144014369366655030) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 221195) (lf 3244351) (lf 828755799320117260) (lf 221195)) (node (lf 1368103) (lf 1008922871206674443) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 8486313016404165951532) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9076843046387410583718) (lf 9150666030031676768320) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456905) (lf 3506539) (lf 1044936278686892054) (lf 11879456905)) (node (lf 130304007577771) (lf 1035913683047514136) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948497) (lf 8855446056262632734764) (lf 16174948497) (lf 16174948497)) (node (lf 132507192090855) (lf 8634085149367948017748) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 48929945346057) (lf 954848891969896476) (lf 1044953873154637912) (lf 48929945346057)) (node (lf 12282388643) (lf 1144030862041055256) (lf 12282388643) (lf 12282388643)) (node (lf 16644833497) (lf 1080962874132316212) (lf 16644833497) (lf 16644833497)) (node (lf 8523817079) (lf 9371999958209550696550) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1335431) (lf 3211543) (lf 6494019600652427411464) (lf 1335431)) (node (lf 864779649745649808) (lf 1035927978913873974) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1597507) (lf 136349911810076) (lf 1597507) (lf 1597507)) (node (lf 7181459491) (lf 116561118134336) (lf 7181459491) (lf 7181459491))) (node (node (lf 11611021453) (lf 3162443) (lf 7969687075554907602964) (lf 11611021453)) (node (lf 12416508069) (lf 131950455947350) (lf 12416508069) (lf 12416508069)) (node (lf 15906463941) (lf 105564659515436) (lf 15906463941) (lf 15906463941)) (node (lf 16712081641) (lf 15704342614) (lf 16712081641) (lf 16712081641))) (node (node (lf 10403111059) (lf 3375481) (lf 101165807681568) (lf 10403111059)) (node (lf 3154468903) (lf 1144008871808172056) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 9372026947921477763116) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017710) (lf 9372026969911710318676) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 120407060603027) (lf 1144000076319801372) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307680295) (lf 1144037459110920216) (lf 34638307680295) (lf 34638307680295)) (node (lf 999920078253867210) (lf 8486529193584326639668) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1144050661371723958) (lf 1103500665089097736) (lf 1144050661371723958) (lf 1144050661371723958)))) (node (node (node (lf 4630618117) (lf 3244321) (lf 5903624713299868942348) (lf 4630618117)) (node (lf 15235063971) (lf 1053947875249963072) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021443) (lf 1116978477548617756) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603338648727093284) (lf 8855392024062220468288) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 81605370723245044590002182) (lf 3359063) (lf 999900282278887444) (lf 81605370723245044590002182)) (node (lf 15637881009) (lf 1144034161180262490) (lf 15637881009) (lf 15637881009)) (node (lf 1062970472298741900) (lf 126455380754476) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 129207851638955) (lf 139653010145376) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117110136283283) (lf 1105931) (lf 1044936279626416164) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 1035927976698888216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9002984002601856041108) (lf 864790090273521716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507191877809) (lf 8412724223781565628506) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86322065875085) (lf 94567060389932) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076626847213796245654) (lf 8264916049926136627228) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 7822284278442500816950) (lf 53332690034775) (lf 53332690034775)) (node (lf 1941725) (lf 1103490770289606676) (lf 1941725) (lf 1941725)))) (node (node (node (lf 319495) (lf 3244331) (lf 6272568601973985820684) (lf 319495)) (node (lf 11611185315) (lf 15436144742) (lf 11611185315) (lf 11611185315)) (node (lf 56630687948871) (lf 8634112140179386712092) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608643271) (lf 8412724209487914467392) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187857) (lf 3490145) (lf 6272631657866327261206) (lf 1187857)) (node (lf 11611234467) (lf 1080992560946429963) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 1026915279752052780) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 981901273039814740) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 126452897726488) (lf 972878685991010346) (lf 47832447000599)) (node (lf 12953460881) (lf 14630469656) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882133) (lf 131953475846196) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023669) (lf 9372026973210245202010) (lf 2023669) (lf 2023669))) (node (node (lf 6375596059) (lf 12080021515) (lf 6375596059) (lf 6375596059)) (node (lf 1458330) (lf 8633886960198017777692) (lf 1458330) (lf 1458330)) (node (lf 1144037465621479630) (lf 139650191573046) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3252619) (lf 1103492971191943216) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 3326221) (lf 828744803935240200) (lf 548875)) (node (lf 53330676293657) (lf 1144013270459334708) (lf 53330676293657) (lf 53330676293657)) (node (lf 11732696719070564040734) (lf 8633941003393546321948) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123709890961617) (lf 9371927874227233570870) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1269899) (lf 3547567) (lf 828759097855049740) (lf 1269899)) (node (lf 10847144907794593103878) (lf 1053958868151468039) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698537163) (lf 9371756731943835041836) (lf 14698537163) (lf 14698537163)) (node (lf 62129454243941) (lf 119860995244116) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027202705) (lf 3309935) (lf 7969930271034297679894) (lf 14027202705)) (node (lf 130304007577741) (lf 1144000075715018776) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 8634103141776224976940) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 8486529211176512684116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 48930482233353) (lf 981870486713761803) (lf 999917870841004094) (lf 48930482233353)) (node (lf 1482805) (lf 126450683002904) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 8412697181293080428596) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523800679) (lf 9372026982006338224234) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597579) (lf 3326231) (lf 972878683709308936) (lf 1597579)) (node (lf 1008911880453079184) (lf 12886007872) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6644359235) (lf 8265096193911231774748) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 125357211287616) (lf 15369789603) (lf 15369789603))) (node (node (lf 11611119757) (lf 3178833) (lf 7674566191972782178324) (lf 11611119757)) (node (lf 11879637129) (lf 136347495612427) (lf 11879637129) (lf 11879637129)) (node (lf 14832771269) (lf 8265006130714777223212) (lf 14832771269) (lf 14832771269)) (node (lf 61030076604459) (lf 123159932829786) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161240211) (lf 3473785) (lf 7674728328156437577760) (lf 14161240211)) (node (lf 7449468967) (lf 981883680853491736) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 7822239241346715402292) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372022478413690945710) (lf 1080983764853276758) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 8043492070650799079562) (lf 810742500255236140) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11437512784544503578662) (lf 1144039658134208536) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999919527894007962) (lf 9371972909123995729972) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 206716307161176) (lf 1103466580496564236) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 6493920523659648335884) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 1116998268757737483) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940565910645915652) (lf 8855419025868775440412) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003056068993060733092) (lf 1008911876090413120) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1433745) (lf 3178841) (lf 7969930269934786052116) (lf 1433745)) (node (lf 1044936280432230564) (lf 1053965465221333003) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 6376005711) (lf 139649520484396) (lf 6376005711) (lf 6376005711)) (node (lf 1062978719843958954) (lf 136354743648356) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 117110136283269) (lf 98965106622488) (lf 882806693175001126) (lf 117110136283269)) (node (lf 11216124835161333661712) (lf 12885426200) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232775721031) (lf 8486367063997741006900) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919587536) (lf 8486529214475047567450) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 720662262378037388) (lf 1053936877918584843) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416639157) (lf 8855211860285916020764) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701855) (lf 8633941017687197483062) (lf 69825498701855) (lf 69825498701855)) (node (lf 1720444884563640414) (lf 1103503964429336596) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1368199) (lf 3244337) (lf 6493947545257412608012) (lf 1368199)) (node (lf 125905692565667) (lf 16643981319) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504854511622) (lf 9371999917527620468764) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805324288199) (lf 9150593972437638709312) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5435957261) (lf 3424613) (lf 828753600967917590) (lf 5435957261)) (node (lf 15771984035) (lf 1144042956669141003) (lf 15771984035) (lf 15771984035)) (node (lf 16040714439) (lf 1116987273641639980) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929839) (lf 1053958868151484500) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 84023517546408279781031942) (lf 139647037456408) (lf 972878686393663536) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 15704342552) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426882073) (lf 8043735278220454035508) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023651) (lf 9150639026026098540640) (lf 2023651) (lf 2023651))) (node (node (lf 10805829787) (lf 98961818288135) (lf 10805829787) (lf 10805829787)) (node (lf 532533) (lf 7084369465202851627036) (lf 532533) (lf 532533)) (node (lf 1144037465621381278) (lf 8412670160794827784246) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3350935) (lf 134703730999358) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260687) (lf 828750301493461000) (lf 77978150488493595035746308)) (node (lf 87046201075363972919787536) (lf 12214255623) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362477601) (lf 116558702215196) (lf 4362477601) (lf 4362477601)) (node (lf 1013431976714764448) (lf 9371972910223507357750) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 80999653353768227677749252) (lf 3260741) (lf 7453376395475658784780) (lf 80999653353768227677749252)) (node (lf 12282290339) (lf 1117009263874179083) (lf 12282290339) (lf 12282290339)) (node (lf 15772377291) (lf 819749695953223724) (lf 15772377291) (lf 15772377291)) (node (lf 1621357445551800420) (lf 128657088397396) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1812111379) (lf 3441009) (lf 8560289131788860375062) (lf 1812111379)) (node (lf 1062946280693907596) (lf 954857684640038936) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839151171) (lf 8634112148975479734316) (lf 5839151171) (lf 5839151171)) (node (lf 140203907735727) (lf 9371972926716181774420) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10330573015638421438472) (lf 1026906483658555403) (lf 7969930297422576746566) (lf 10330573015638421438472)) (node (lf 101716973740181) (lf 1026940568519524376) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558295504352788506) (lf 9150566944242804670516) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 7986798647) (lf 1103464381204840456) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 7158066364012550996100) (lf 3162395) (lf 999873890375680008) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 954868679756480523) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 8855392004271011168284) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 136352327729216) (lf 15772442819) (lf 15772442819))) (node (node (lf 385041) (lf 3293521) (lf 828753600833699860) (lf 385041)) (node (lf 15637733513) (lf 1008926169741606923) (lf 15637733513) (lf 15637733513)) (node (lf 15906513037) (lf 8855301941074556616748) (lf 15906513037) (lf 15906513037)) (node (lf 1630363545428901930) (lf 131956025983066) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 46731190542357) (lf 3219847) (lf 7969930276531855818784) (lf 46731190542357)) (node (lf 16040468655) (lf 1053941275965161496) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522401300) (lf 8412535051706494795828) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 62129856716849) (lf 1035953265466703958) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214830107) (lf 864785695783780396) (lf 2214830107) (lf 2214830107)) (node (lf 101717107957927) (lf 1144046255204073496) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 9371981916323250487348) (lf 14832853149) (lf 14832853149)) (node (lf 136904835801273) (lf 1103503963892465676) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 7305577262904345001996) (lf 11074117765)) (node (lf 55528894341157) (lf 14227767307) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 8486511165991677591580) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 1080969471202082880) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695883) (lf 3440987) (lf 6125039690877872898070) (lf 1695883)) (node (lf 1044936280432214152) (lf 1117015860944044043) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7449731147) (lf 8412670155297269645356) (lf 7449731147) (lf 7449731147)) (node (lf 1941739) (lf 136354877866086) (lf 1941739) (lf 1941739))) (node (node (lf 954862087049461892) (lf 196619) (lf 972878685722574886) (lf 954862087049461892)) (node (lf 16174686383) (lf 1008911876090232856) (lf 16174686383) (lf 16174686383)) (node (lf 47834326425623) (lf 9371810779537410097204) (lf 47834326425623) (lf 47834326425623)) (node (lf 1085497268139327664) (lf 9371972930014716657754) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 990879889489035404) (lf 1116987273641295883) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16711622839) (lf 7084360458003596869660) (lf 16711622839) (lf 16711622839)) (node (lf 105785658228184424664121374) (lf 12214517814) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204243271902) (lf 1103492970118201376) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 9739988966106397196292) (lf 3391797) (lf 7969687071156861091852) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 17046683659) (lf 12148056197) (lf 12148056197)) (node (lf 1035941177349128326) (lf 6715425585324827770924) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008828350631) (lf 8855464081656258527296) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288604689) (lf 3424615) (lf 6494019608349008805910) (lf 3288604689)) (node (lf 3288703019) (lf 1144050653854679160) (lf 3288703019) (lf 3288703019)) (node (lf 62128917192721) (lf 8486484153190006341676) (lf 62128917192721) (lf 62128917192721)) (node (lf 61030076833871) (lf 8265123246295321624660) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 100065692762246) (lf 810733703893778460) (lf 122058139484222) (lf 100065692762246)) (node (lf 3691405347) (lf 116554004594712) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769369) (lf 8634031088580233429044) (lf 66526963769369) (lf 66526963769369)) (node (lf 1859763) (lf 9150621013826612281444) (lf 1859763) (lf 1859763))) (node (node (lf 14966579355) (lf 981883680853491723) (lf 14966579355) (lf 14966579355)) (node (lf 434205) (lf 8412535038512355262492) (lf 434205) (lf 434205)) (node (lf 53332690018337) (lf 9150539923744552026166) (lf 53332690018337) (lf 53332690018337)) (node (lf 3383707) (lf 1103509466550960216) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 6272523563778688778248) (lf 155653)) (node (lf 35736342749209) (lf 1053941277911760948) (lf 35736342749209) (lf 35736342749209)) (node (lf 69823350956079) (lf 105563585773596) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457250336) (lf 1035927976699150390) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 79174032212100) (lf 3522871) (lf 7969732107153134878732) (lf 79174032212100)) (node (lf 125905692565637) (lf 981901273039798283) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 8043591158634331406380) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266394310) (lf 8855491103254022799424) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879456909) (lf 3391851) (lf 936849887629803542) (lf 11879456909)) (node (lf 26941055082509) (lf 954848888546885656) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948559) (lf 8412724198492798189612) (lf 16174948559) (lf 16174948559)) (node (lf 110621361578709332567638062) (lf 9150566961834990714964) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 48929945346069) (lf 864776894657298443) (lf 972891881070067792) (lf 48929945346069)) (node (lf 12148170915) (lf 1053958868151468056) (lf 12148170915) (lf 12148170915)) (node (lf 15034163412) (lf 1008905279020646452) (lf 15034163412) (lf 15034163412)) (node (lf 2007253) (lf 9372026978707803340900) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1597573) (lf 3277077) (lf 828753600028393480) (lf 1597573)) (node (lf 123705863938193) (lf 100061329932299) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953518240) (lf 126454307012636) (lf 12953518240) (lf 12953518240)) (node (lf 6913040483) (lf 9371999931821271629878) (lf 6913040483) (lf 6913040483))) (node (node (lf 9731940485) (lf 3260743) (lf 828744804740546580) (lf 9731940485)) (node (lf 127005875298467) (lf 125351037157387) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906513099) (lf 8855256905078282829868) (lf 15906513099) (lf 15906513099)) (node (lf 16712016103) (lf 15033172054) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403094675) (lf 3424627) (lf 828753601639006240) (lf 10403094675)) (node (lf 3288719399) (lf 1053936877918584856) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 9150638997438796218412) (lf 14295916739) (lf 14295916739)) (node (lf 140203773485231) (lf 9150639019429028773972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671595675) (lf 1116978478555529244) (lf 8781650096957661364312) (lf 10671595675)) (node (lf 1098977826827436180) (lf 1035951066443415576) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245066955) (lf 8855446060660679245876) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114783975) (lf 1103490769484300296) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630585349) (lf 3326235) (lf 8781695088973470040072) (lf 4630585349)) (node (lf 11208532131) (lf 1008911876090232843) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 1035913683047989276) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339076) (lf 8412670166292385923136) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 385055) (lf 3473749) (lf 101165002375188) (lf 385055)) (node (lf 15637880997) (lf 1080983764853276683) (lf 15637880997) (lf 15637880997)) (node (lf 1062963874826322060) (lf 119858310889516) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 131407411962059) (lf 128657893703776) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 83418980840616371454885892) (lf 3441023) (lf 7969786163542802956324) (lf 83418980840616371454885892)) (node (lf 35737416622125) (lf 954863182198259736) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330671253) (lf 9371765743541136310324) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 1144040757645852758) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946329101) (lf 954857688062918700) (lf 1946329101) (lf 1946329101)) (node (lf 828762948696850582) (lf 7822194192156302082076) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832803997) (lf 9372026952319524274228) (lf 14832803997) (lf 14832803997)) (node (lf 1121530463204868280) (lf 1103478675661520916) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1105927) (lf 3326247) (lf 8559955859918876213260) (lf 1105927)) (node (lf 10773348923200854310916) (lf 15301927012) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276495052932) (lf 8634103132980131954716) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798918) (lf 8855419045659984740416) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695903) (lf 3375457) (lf 7969714098252183502870) (lf 1695903)) (node (lf 10994736874783047434250) (lf 1117018059967332363) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448519) (lf 9371900847131911159852) (lf 14027448519) (lf 14027448519)) (node (lf 1941733) (lf 136355548954736) (lf 1941733) (lf 1941733))) (node (node (lf 47830433718291) (lf 123154362794008) (lf 8191327237512327004198) (lf 47830433718291)) (node (lf 106114751766673) (lf 1116998268757737496) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215052822) (lf 125356405981236) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 811059) (lf 9150639022727563657306) (lf 811059) (lf 811059))) (node (node (lf 6375612447) (lf 864790093561856052) (lf 6375612447) (lf 6375612447)) (node (lf 1116998273120780468) (lf 8264952078723155656732) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 140202833862815) (lf 128655075131446) (lf 140202833862815) (lf 140202833862815)) (node (lf 3187075) (lf 1103500667102363686) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548871) (lf 3244301) (lf 7969660047360073564168) (lf 548871)) (node (lf 53328528777233) (lf 1116991671687872519) (lf 53328528777233) (lf 53328528777233)) (node (lf 11732417495893667069982) (lf 8265006121918684200988) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025179345) (lf 8412697182392592056374) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 352267) (lf 3309887) (lf 7453250294686092181516) (lf 352267)) (node (lf 56628540137507) (lf 1008922874092453972) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175328519691862294538) (lf 8633886968994110799916) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9076870068535266164902) (lf 9372026958916594040896) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940553) (lf 3162479) (lf 1071957876451164182) (lf 14026940553)) (node (lf 95119232770189) (lf 1053928081825431576) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 9150593961442522431532) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735787) (lf 8855446078252865290324) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 18143619751945) (lf 954848888546885643) (lf 1071975470918910040) (lf 18143619751945)) (node (lf 12282388627) (lf 119852807929880) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007636) (lf 1116991671688151092) (lf 136354476007636) (lf 136354476007636)) (node (lf 8121147495) (lf 9150666050922397696102) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597575) (lf 3227927) (lf 7453250292487068925960) (lf 1597575)) (node (lf 1008894837821505680) (lf 1116992772206690358) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4765294659) (lf 139648446742556) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 12885606464) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293049477) (lf 3195211) (lf 6051252713483388846100) (lf 95118293049477)) (node (lf 11208532105) (lf 131948912230411) (lf 11208532105) (lf 11208532105)) (node (lf 13624713357) (lf 7822284272944942678060) (lf 13624713357) (lf 13624713357)) (node (lf 1117024664621465828) (lf 16107044950) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12013723795) (lf 3408249) (lf 972878685319921696) (lf 12013723795)) (node (lf 4228243499) (lf 864790088797028376) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 9372062976718496792620) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8855513644349823500462) (lf 9372062998708729348180) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14698127515) (lf 1144000075715018763) (lf 14698127515) (lf 14698127515)) (node (lf 30239992635415) (lf 1035953265466703896) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253867162) (lf 8634103146174271488052) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2039929) (lf 1103509461182251016) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630683653) (lf 3277089) (lf 6051198665889813790732) (lf 4630683653)) (node (lf 11476983971) (lf 1080969471201902603) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021381) (lf 8265123215508996046876) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474179749) (lf 9150539929242110165056) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1187979) (lf 3408215) (lf 1071957876316946452) (lf 1187979)) (node (lf 15637815433) (lf 1144034160575987723) (lf 15637815433) (lf 15637815433)) (node (lf 1695823) (lf 128654404042796) (lf 1695823) (lf 1695823)) (node (lf 1071986469458690250) (lf 126459138850916) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 99516339626117) (lf 85770966892568) (lf 828755801064947750) (lf 99516339626117)) (node (lf 11216124826914795126800) (lf 1080963973643681816) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002017000365523092) (lf 8043645206227906461748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 8634085152666482901082) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88521223348365) (lf 94563771711499) (lf 88521223348365) (lf 88521223348365)) (node (lf 1107986675685179542) (lf 8412490002516081475612) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 69825498701915) (lf 864791189785149494) (lf 69825498701915) (lf 69825498701915)) (node (lf 16376496348) (lf 1103492969312894996) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 581639) (lf 3309867) (lf 6493929530858903093260) (lf 581639)) (node (lf 12148056227) (lf 15435874315) (lf 12148056227) (lf 12148056227)) (node (lf 12027664488512300269574) (lf 8855473069064303984668) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805726957799) (lf 8486511185782886891584) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1140957193) (lf 3514795) (lf 6493992586751244533782) (lf 1140957193)) (node (lf 15772000427) (lf 1117021359509012586) (lf 15772000427) (lf 15772000427)) (node (lf 14966972619) (lf 1035922479141011500) (lf 14966972619) (lf 14966972619)) (node (lf 62129856929895) (lf 1008922871206690900) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 47832446984211) (lf 131950455947288) (lf 7453367404769078444074) (lf 47832446984211)) (node (lf 16174817457) (lf 15033171992) (lf 16174817457) (lf 16174817457)) (node (lf 48934106603545) (lf 136351522422836) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007267) (lf 8486529217773582450784) (lf 2007267) (lf 2007267))) (node (node (lf 4228112407) (lf 12080734260) (lf 4228112407) (lf 4228112407)) (node (lf 1392794) (lf 8855247889082935050268) (lf 1392794) (lf 1392794)) (node (lf 1008928926708908190) (lf 954863182332723254) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260675) (lf 1103500667773452336) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 7969669054559328321544) (lf 286739)) (node (lf 87045020344130017658339344) (lf 1144013269854748683) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1581121) (lf 8855301932278463594524) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 8412724203990356328502) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1400971) (lf 3178821) (lf 7969786150348663422988) (lf 1400971)) (node (lf 10847144912192639614982) (lf 1053958870097805396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772278987) (lf 7084369473998944649260) (lf 15772278987) (lf 15772278987)) (node (lf 66527500755045) (lf 123159530176596) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7674638256168252833928) (lf 3342703) (lf 8191327228716233981974) (lf 7674638256168252833928)) (node (lf 130303739076749) (lf 810742494416699416) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 8855464070661142249516) (lf 6107603027) (lf 6107603027)) (node (lf 132507192058063) (lf 8634103163766457532500) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573015638421454868) (lf 1008892087498440732) (lf 8191291225207982391364) (lf 10330573015638421454868)) (node (lf 3557187621) (lf 131948912230424) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224275530) (lf 8486484157588052852788) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 8523800663) (lf 9372063010803357253738) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1335443) (lf 3408153) (lf 999900281473581064) (lf 1335443)) (node (lf 1008911880453062800) (lf 12885426187) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13356277955) (lf 8412670146501176623132) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 126456722931776) (lf 15772475619) (lf 15772475619))) (node (node (lf 6346382602072256233604) (lf 3211601) (lf 7969714097152671875092) (lf 6346382602072256233604)) (node (lf 15637815463) (lf 139647037456470) (lf 15637815463) (lf 15637815463)) (node (lf 15906513093) (lf 8412580083304722071596) (lf 15906513093) (lf 15906513093)) (node (lf 58830516477995) (lf 125358956118106) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7969876233336327274528) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 1008905279020367896) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522516036) (lf 819754093999734836) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1974385) (lf 1117012562409111638) (lf 1974385) (lf 1974385))) (node (node (lf 1286173) (lf 819749699241558060) (lf 1286173) (lf 1286173)) (node (lf 11437512784544503578646) (lf 1117021358502264856) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 8634112153373526245428) (lf 15101305051) (lf 15101305051)) (node (lf 206716307046488) (lf 1103473177566429196) (lf 206716307046488) (lf 206716307046488)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 828743704692031500) (lf 11074084997)) (node (lf 1351717) (lf 1144019866924613643) (lf 1351717) (lf 1351717)) (node (lf 1459221260487139332) (lf 9150566931048665137180) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 9003074083391570215076) (lf 1026926274868330560) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695889) (lf 3342681) (lf 8191291198819703324692) (lf 1695889)) (node (lf 1044931881714614408) (lf 1080987064931844192) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7449747535) (lf 954857684774584364) (lf 7449747535) (lf 7449747535)) (node (lf 1071985919098699946) (lf 139653278580836) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 810733704834072708) (lf 100064618266648) (lf 891813892429758502) (lf 810733704834072708)) (node (lf 11879702701) (lf 954868679756480536) (lf 11879702701) (lf 11879702701)) (node (lf 52232775720983) (lf 8633941016587685855284) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367919587504) (lf 8634103167064992415834) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 990879889489084564) (lf 1053936880133685292) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 136901614297269) (lf 9150359765465805717532) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232909938767) (lf 8855301946572114755638) (lf 52232909938767) (lf 52232909938767)) (node (lf 1720444884563640382) (lf 1103500666028621846) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1630343) (lf 3309873) (lf 693631312589963276) (lf 1630343)) (node (lf 12148121765) (lf 16644104312) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 9150666010240467468316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 9371954901322555981888) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731785) (lf 3457381) (lf 7969741119849947774998) (lf 2214731785)) (node (lf 8633859947400709554314) (lf 1117024658043895920) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 1144008871808516140) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574823) (lf 1080980466318360660) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 100615985488019) (lf 774704906874748956) (lf 7969885249331675054128) (lf 100615985488019)) (node (lf 1466419) (lf 16107044888) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 8265096207105371308084) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023635) (lf 9371999954911015813216) (lf 2023635) (lf 2023635))) (node (node (lf 10805829783) (lf 98965106901044) (lf 10805829783) (lf 10805829783)) (node (lf 532525) (lf 100066027552796) (lf 532525) (lf 532525)) (node (lf 1144036915530023070) (lf 8486457137089800208438) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3482023) (lf 134705744511038) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3293455) (lf 7969714090555602108424) (lf 1106053)) (node (lf 106113677910173) (lf 12214919222) (lf 106113677910173) (lf 106113677910173)) (node (lf 1441187619047604256) (lf 10469687324) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013431976714698912) (lf 8634112154473037873206) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9887580933094851559428) (lf 3342661) (lf 8560199054298754662412) (lf 9887580933094851559428)) (node (lf 15503515811) (lf 1144030862041055243) (lf 15503515811) (lf 15503515811)) (node (lf 129207314768067) (lf 8043600165833586163756) (lf 129207314768067) (lf 129207314768067)) (node (lf 132506789404901) (lf 131955623329876) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3422724115) (lf 3457393) (lf 7969714100451206758426) (lf 3422724115)) (node (lf 1062944631225090188) (lf 94563771711512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839151123) (lf 8855473077860397006892) (lf 5839151123) (lf 5839151123)) (node (lf 140203773485287) (lf 8634112170965712289876) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1269787) (lf 1053928083772227612) (lf 8191327255104513048646) (lf 1269787)) (node (lf 99517816152213) (lf 1053962166686400536) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765570287405265141786) (lf 9371927873127721943092) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 7986667575) (lf 1103469878763061256) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1089541) (lf 3195163) (lf 8191246156226359771144) (lf 1089541)) (node (lf 3422855203) (lf 105562176667712) (lf 3422855203) (lf 3422855203)) (node (lf 13624729795) (lf 9150539909450900865052) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 139650862661696) (lf 15772442787) (lf 15772442787))) (node (node (lf 647185) (lf 3342673) (lf 7969741118750436147220) (lf 647185)) (node (lf 12416589989) (lf 1026940568519524363) (lf 12416589989) (lf 12416589989)) (node (lf 14832672909) (lf 9150449846254446313516) (lf 14832672909) (lf 14832672909)) (node (lf 1630361895557480490) (lf 136354072559706) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 46732801155093) (lf 3416479) (lf 8191327234213792120864) (lf 46732801155093)) (node (lf 11745452199) (lf 1080962874132037656) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 8486322028001467220020) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129454063665) (lf 1080989262411497558) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15944730714125) (lf 11543830572) (lf 15944730714125) (lf 15944730714125)) (node (lf 101717107957911) (lf 6641602571436743295004) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 8855491096656953032756) (lf 15101305045) (lf 15101305045)) (node (lf 1121531563521933528) (lf 1103509461450686476) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 7453151215494289850380) (lf 13221601413)) (node (lf 55528357404677) (lf 1106006) (lf 55528357404677) (lf 55528357404677)) (node (lf 15369674949) (lf 8634085118581622439964) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616103) (lf 1116998268757917760) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302663) (lf 3473755) (lf 828750302432985110) (lf 1302663)) (node (lf 1400875) (lf 1144037459715145824) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 8486457131592242069548) (lf 6375989319) (lf 6375989319)) (node (lf 15906726061) (lf 139653412798566) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230220957683957892) (lf 116557292929048) (lf 999900283486847014) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 1026926274868150296) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641372183) (lf 116560312827956) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 8855473103149164445786) (lf 974947) (lf 974947))) (node (node (lf 1302559) (lf 1144008871808172043) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 98966515908636) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195727) (lf 119858981978166) (lf 123710025195727) (lf 123710025195727)) (node (lf 17114775790) (lf 1103496268653133856) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 1188959098322862084) (lf 3473717) (lf 8191048000041778364428) (lf 1188959098322862084)) (node (lf 15369412773) (lf 116554004594695) (lf 15369412773) (lf 15369412773)) (node (lf 126457193447558) (lf 7084360466799689891884) (lf 126457193447558) (lf 126457193447558)) (node (lf 135805726941383) (lf 9150611986836148224064) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5436088337) (lf 3457383) (lf 7453250300183650320406) (lf 5436088337)) (node (lf 26941055131661) (lf 1144050653250650123) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513262256791076880) (lf 8634058105779951190060) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 61030076833839) (lf 8412697198885266473044) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 100066162565254) (lf 810733698323546123) (lf 127555697705022) (lf 100066162565254)) (node (lf 3691405331) (lf 981901273039798296) (lf 3691405331) (lf 3691405331)) (node (lf 12691792317210438565912) (lf 8855392017465150701620) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1728691) (lf 9371981942711529554020) (lf 1728691) (lf 1728691))) (node (node (lf 14966579351) (lf 1008905281637974068) (lf 14966579351) (lf 14966579351)) (node (lf 368669) (lf 8633895967397272535068) (lf 368669) (lf 368669)) (node (lf 53332689952801) (lf 9371900852629469298742) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178761) (lf 1103512765488545886) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 6493884492663606050824) (lf 286725)) (node (lf 53328528793625) (lf 1053941275965161483) (lf 53328528793625) (lf 53328528793625)) (node (lf 69823350956063) (lf 7822284264148849655836) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738332016672) (lf 1080963973643943990) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1138699) (lf 3277117) (lf 828753600296828940) (lf 1138699)) (node (lf 125906229436549) (lf 1008922871206674439) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979607107) (lf 8264952087519248678956) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870068535266394278) (lf 9150639008433912496192) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14026940557) (lf 3441003) (lf 972878684648833046) (lf 14026940557)) (node (lf 3288702989) (lf 981870486713761816) (lf 3288702989) (lf 3288702989)) (node (lf 16175079633) (lf 8486511174787770613804) (lf 16175079633) (lf 16175079633)) (node (lf 110621361578709332299202606) (lf 9371927890719907987540) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 18143619768329) (lf 10470088732) (lf 999913478834339920) (lf 18143619768329)) (node (lf 12148170899) (lf 1080980466318344216) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007636) (lf 1026919677798563892) (lf 136354476007636) (lf 136354476007636)) (node (lf 2007221) (lf 9372063007504822370404) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1138823) (lf 3326229) (lf 7969741112153366380552) (lf 1138823)) (node (lf 123708011454621) (lf 981884783385329718) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953452704) (lf 128653330300956) (lf 12953452704) (lf 12953452704)) (node (lf 7181475939) (lf 9150666024534118629430) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293082253) (lf 3293511) (lf 7969669061156398088212) (lf 95118293082253)) (node (lf 8486322024707295297670) (lf 126452897726550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027415693) (lf 9150404810258172526636) (lf 14027415693) (lf 14027415693)) (node (lf 16175145189) (lf 15301640278) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013707411) (lf 3506547) (lf 7674593220167616217120) (lf 12013707411)) (node (lf 4228259887) (lf 1080958476085461016) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 9371999926323713490988) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 9371999948313946046548) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120407194837147) (lf 1116978477548142603) (lf 8781695132953935151192) (lf 120407194837147)) (node (lf 1098979476296204436) (lf 1053965465221333016) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610245066907) (lf 9150593965840568942644) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783927) (lf 1103492968507588616) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1409392645) (lf 3178785) (lf 5534689831825006821388) (lf 1409392645)) (node (lf 11476967587) (lf 1026926274868150283) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 1053928081825906716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727339044) (lf 8486457142587358347328) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 647199) (lf 3490133) (lf 891813891221798932) (lf 647199)) (node (lf 15637717129) (lf 1117012563415990362) (lf 15637717129) (lf 15637717129)) (node (lf 1062970472298791052) (lf 123156845821996) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 131407411962027) (lf 131956428636256) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 99516339626131) (lf 3473791) (lf 101166076117028) (lf 99516339626131)) (node (lf 62126769446957) (lf 100061329932312) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406084) (lf 105565196386356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 1117021358502264918) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88521223397525) (lf 954857684640038923) (lf 88521223397525) (lf 88521223397525)) (node (lf 1107986675685277862) (lf 774704903586414620) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810589) (lf 9372062981116543303732) (lf 1810589) (lf 1810589)) (node (lf 2007277) (lf 134700107022356) (lf 2007277) (lf 2007277)))) (node (node (node (lf 73735) (lf 3162411) (lf 8781316788803793485836) (lf 73735)) (node (lf 10773348927598900822020) (lf 15301640203) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 8855464061865049227292) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 9150566950839874437184) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695919) (lf 3408225) (lf 8191075027137100775446) (lf 1695919)) (node (lf 11745468587) (lf 1144039658134208523) (lf 11745468587) (lf 11745468587)) (node (lf 14966989007) (lf 981879282807259180) (lf 14966989007) (lf 14966989007)) (node (lf 15906676909) (lf 139654083887216) (lf 15906676909) (lf 15906676909))) (node (node (lf 30238650343447) (lf 123151744958475) (lf 8560262118987189125158) (lf 30238650343447)) (node (lf 132504104607917) (lf 14227767320) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 126455917625396) (lf 1777753) (lf 1777753)) (node (lf 679987) (lf 9371999951612480929882) (lf 679987) (lf 679987))) (node (node (lf 2080595991) (lf 864790088797028363) (lf 2080595991) (lf 2080595991)) (node (lf 12013887643) (lf 8412526031313100505116) (lf 12013887643) (lf 12013887643)) (node (lf 140202699612367) (lf 131953610063926) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195139) (lf 1103503965637296166) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 5903633718300100444168) (lf 155659)) (node (lf 53330676293661) (lf 1116991672695062580) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732696719620923834398) (lf 8412580074508629049372) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025179297) (lf 8634058111277509328950) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 614411) (lf 3350935) (lf 7969759128750899150860) (lf 614411)) (node (lf 56628540203047) (lf 1026937269984591883) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 8855247897879028072492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870067985174806694) (lf 9372062987713613070400) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587985) (lf 3244399) (lf 972859988790198294) (lf 11879587985)) (node (lf 130303739125901) (lf 1080949679992307736) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898670224) (lf 9371954890327439704108) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192090831) (lf 9150593983432754987092) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 48930482233365) (lf 85770967367708) (lf 1071978769453793374) (lf 48930482233365)) (node (lf 1466531) (lf 123151745466392) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 1144013269855027252) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 9372063008604333998182) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1204363) (lf 3277079) (lf 7969786148149640167432) (lf 1204363)) (node (lf 1008911880453079196) (lf 1144014369970962486) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5033730115) (lf 954848888681562140) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 119859653066816) (lf 15772459235) (lf 15772459235))) (node (node (lf 10537246853) (lf 3244363) (lf 6125039689778361270292) (lf 10537246853)) (node (lf 15637733541) (lf 131950724382806) (lf 15637733541) (lf 15637733541)) (node (lf 14832722061) (lf 864785692227010604) (lf 14832722061) (lf 14832722061)) (node (lf 1925227) (lf 16643981398) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 3424633) (lf 1071957877122252832) (lf 14161207443)) (node (lf 7449468971) (lf 12080021528) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 7084369478396991160372) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 1026940568519524438) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14698143899) (lf 810742499986800684) (lf 14698143899) (lf 14698143899)) (node (lf 34638307581975) (lf 1080989262411497496) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253801626) (lf 8855464075059188760628) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1693419988264484952) (lf 1103463281961631756) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 4630814725) (lf 3326241) (lf 6124985642184786214924) (lf 4630814725)) (node (lf 12013887651) (lf 1116998268757737479) (lf 12013887651) (lf 12013887651)) (node (lf 1459212463387459588) (lf 8412697168098940895260) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9003074085041039229124) (lf 9371900858127027437632) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1187975) (lf 3424599) (lf 972858889278570516) (lf 1187975)) (node (lf 15637880969) (lf 1035951068658057312) (lf 15637880969) (lf 15637880969)) (node (lf 5436465227) (lf 131952938975276) (lf 5436465227) (lf 5436465227)) (node (lf 1071986469458690218) (lf 128658162139236) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 117108525670533) (lf 85763786211339) (lf 828759099599880230) (lf 117108525670533)) (node (lf 91882494649641645491191824) (lf 1116992771199516696) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834291348) (lf 8265006135112823734324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507057660081) (lf 8855446081551400173658) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 121506840682645) (lf 981879282806915083) (lf 121506840682645) (lf 121506840682645)) (node (lf 1107986125593821334) (lf 8486276978811053899804) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690001999) (lf 8043645207327418089526) (lf 53332690001999) (lf 53332690001999)) (node (lf 2089087) (lf 1103496267847827476) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122439) (lf 3178801) (lf 5903651734897633214476) (lf 1122439)) (node (lf 15369281699) (lf 15704580202) (lf 15369281699) (lf 15369281699)) (node (lf 12027736546106338197510) (lf 8855491083462813499420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777095) (lf 8634085138372831739968) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731789) (lf 3375461) (lf 828752501456273430) (lf 2214731789)) (node (lf 11745452195) (lf 1117021358502264843) (lf 11745452195) (lf 11745452195)) (node (lf 16040714443) (lf 1053936877918928940) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574827) (lf 1026937269984608340) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 84022336846697872777953286) (lf 136348502523928) (lf 8560199070791429079082) (lf 84022336846697872777953286)) (node (lf 16174686353) (lf 15301640216) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769431) (lf 139650057355316) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007251) (lf 8855464099248444571744) (lf 2007251) (lf 2007251))) (node (node (lf 6375596055) (lf 954862086109429812) (lf 6375596055) (lf 6375596055)) (node (lf 11946770586) (lf 9150395794262824747036) (lf 11946770586) (lf 11946770586)) (node (lf 1144037465621479582) (lf 8043735279319965663286) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3318163) (lf 1103509463866605616) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 8191029983444245594120) (lf 548883)) (node (lf 87046200935750735069642768) (lf 864791193073483830) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4362592305) (lf 9150449837458353291292) (lf 4362592305) (lf 4362592305)) (node (lf 123709622460577) (lf 8855464076158700388406) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1663115) (lf 3195205) (lf 936849886958714892) (lf 1663115)) (node (lf 10847144912193109417990) (lf 1053958868151468043) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698504387) (lf 100067101294636) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642343) (lf 125358553464916) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1204243) (lf 3375473) (lf 8560262110191096102934) (lf 1204243)) (node (lf 792728653582860428) (lf 864785690750451736) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933395) (lf 9150611975841031946284) (lf 5704933395) (lf 5704933395)) (node (lf 132507192058031) (lf 8855464092651374805076) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10330573011789929414664) (lf 1008892084880637963) (lf 8191327254005001420868) (lf 10330573011789929414664)) (node (lf 3557072917) (lf 139646433148952) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275482) (lf 8634058110177997701172) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 8523800631) (lf 9372063014101892137072) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597587) (lf 3490073) (lf 1044936277747367944) (lf 1597587)) (node (lf 1335331) (lf 12886040640) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 8486457122796149047324) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 128655746220096) (lf 15504007363) (lf 15504007363))) (node (node (lf 139275) (lf 3244369) (lf 8191075026037589147668) (lf 139275)) (node (lf 12416508041) (lf 139646433148939) (lf 12416508041) (lf 12416508041)) (node (lf 14027366541) (lf 8486367059599694495788) (lf 14027366541) (lf 14027366541)) (node (lf 1630363545429098570) (lf 126458467762266) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1220629) (lf 3539321) (lf 8191237162221244547104) (lf 1220629)) (node (lf 11879702699) (lf 1026919677798285336) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522515988) (lf 8043600170231632674868) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 62129856913489) (lf 1026943867054456918) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143888236565) (lf 864785695515344940) (lf 18143888236565) (lf 18143888236565)) (node (lf 11437512780695877238806) (lf 1144042956669141016) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 8855473082258443518004) (lf 14832853205) (lf 14832853205)) (node (lf 136905775456473) (lf 134699570151436) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 666609714825691148) (lf 13221568645)) (node (lf 55528357404707) (lf 14227767303) (lf 55528357404707) (lf 55528357404707)) (node (lf 14295802051) (lf 9371927859933582409756) (lf 14295802051) (lf 14295802051)) (node (lf 9003074085041038983332) (lf 1035933474257289280) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1302667) (lf 3359067) (lf 8191327227616722354196) (lf 1302667)) (node (lf 1044936279761125512) (lf 1080987063388209163) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5302214727) (lf 8043735273822407524396) (lf 5302214727) (lf 5302214727)) (node (lf 16175177963) (lf 128658296356966) (lf 16175177963) (lf 16175177963))) (node (node (lf 954848892909928580) (lf 105562176487448) (lf 909828290939273254) (lf 954848892909928580)) (node (lf 106114751783085) (lf 105558888153112) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 8855301945472603127860) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919390896) (lf 8855464095949909688410) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 990879889489084556) (lf 1080958476085461003) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526455) (lf 9371720694350722990108) (lf 12953526455) (lf 12953526455)) (node (lf 69825364451415) (lf 9150449851752004452406) (lf 69825364451415) (lf 69825364451415)) (node (lf 1720444884563509310) (lf 1103503964563554326) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1122313) (lf 3326257) (lf 7231817308207136849932) (lf 1122313)) (node (lf 11611185285) (lf 16644137080) (lf 11611185285) (lf 11611185285)) (node (lf 127007486173379) (lf 9372026939125384740892) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526599) (lf 8486529200181396406336) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473609) (lf 3506533) (lf 8191102048734865047574) (lf 3288473609)) (node (lf 1417261) (lf 1117024657037197323) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 8265123224305089069100) (lf 1712209) (lf 1712209)) (node (lf 62129856897071) (lf 1117009263874195540) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 819742003734659206) (lf 774704900767711243) (lf 8191327243009885143088) (lf 819742003734659206)) (node (lf 3691421747) (lf 16643981336) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332377) (lf 8412670159695316156468) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023603) (lf 9372026976508780085344) (lf 2023603) (lf 2023603))) (node (node (lf 14966595743) (lf 98961818288139) (lf 14966595743) (lf 14966595743)) (node (lf 532509) (lf 7822239228152575868956) (lf 532509) (lf 532509)) (node (lf 1843297) (lf 8634031089679745056822) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 1103500669920936016) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3326223) (lf 8191075019440519381000) (lf 1138821)) (node (lf 123705863954589) (lf 12214255627) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288670369) (lf 119857237147676) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976446263456) (lf 9371981917422762115126) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 9887652990688889487364) (lf 3162439) (lf 8781650055176219508748) (lf 9887652990688889487364)) (node (lf 12282355879) (lf 119855827861590) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478159274122) (lf 8264961094718503436332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257893) (lf 136353669906516) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812127763) (lf 3482023) (lf 828753601236353050) (lf 1812127763)) (node (lf 1062946280693858444) (lf 981879282806915096) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107586627) (lf 9150620983040286703660) (lf 6107586627) (lf 6107586627)) (node (lf 131407411994831) (lf 8855473099850629562452) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10404098780955983101962) (lf 1053928081825431563) (lf 8560262136579375169606) (lf 10404098780955983101962)) (node (lf 101716973625493) (lf 1117012562409111576) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350219) (lf 8412724202890844700724) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114800375) (lf 1103473177297993736) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 872488965) (lf 3244315) (lf 8560181037701221892104) (lf 872488965)) (node (lf 2886000675) (lf 105558888153099) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 9371900838335818137628) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 954868679890862144) (lf 1876069) (lf 1876069))) (node (node (lf 253963) (lf 3375445) (lf 7453250299084138692628) (lf 253963)) (node (lf 11879620745) (lf 1035947770123173978) (lf 11879620745) (lf 11879620745)) (node (lf 15906414733) (lf 9371810775139363586092) (lf 15906414733) (lf 15906414733)) (node (lf 13355938164155175485482) (lf 139652607492186) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 46732801187861) (lf 3359103) (lf 8560262115688654241824) (lf 46732801187861)) (node (lf 16040452267) (lf 1116991671687872536) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 8633895980591412068404) (lf 119311307530389) (lf 119311307530389)) (node (lf 1657386792662138960) (lf 1117018059967332438) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1946378261) (lf 11543085067) (lf 1946378261) (lf 1946378261)) (node (lf 101717107859607) (lf 6715389547731715719196) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843421) (lf 9150639001836842729524) (lf 1843421) (lf 1843421)) (node (lf 1121531563521933496) (lf 1103512759985618956) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 7674512144379207122956) (lf 11074183301)) (node (lf 55528894275589) (lf 14630838362) (lf 55528894275589) (lf 55528894275589)) (node (lf 14295801989) (lf 8855446047466539712540) (lf 14295801989) (lf 14295801989)) (node (lf 57731273252903) (lf 8265123235300205346880) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433735) (lf 3490139) (lf 720658407912374294) (lf 1433735)) (node (lf 58827026571307) (lf 1144037459110920203) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 8634031084182186917932) (lf 7449731143) (lf 7449731143)) (node (lf 16175177957) (lf 131957099724906) (lf 16175177957) (lf 16175177957))) (node (node (lf 954862087519248516) (lf 9060401176) (lf 1044936279760633894) (lf 954862087519248516)) (node (lf 12953460909) (lf 1035933474257109016) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151174) (lf 12080300084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974931) (lf 9150621008329054142554) (lf 974931) (lf 974931))) (node (node (lf 2214846491) (lf 819754097288069172) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184565) (lf 7822230220953321111580) (lf 136902151184565) (lf 136902151184565)) (node (lf 140202833862875) (lf 123157516910646) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114775774) (lf 1103500666699710496) (lf 17114775774) (lf 17114775774)))) (node (node (node (lf 1188963496369373188) (lf 3359031) (lf 8559982881516640485388) (lf 1188963496369373188)) (node (lf 15369281669) (lf 116557292945492) (lf 15369281669) (lf 15369281669)) (node (lf 126457663250566) (lf 98967589650476) (lf 126457663250566) (lf 126457663250566)) (node (lf 135805726941351) (lf 9371972915721065496640) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5436219409) (lf 3309929) (lf 7969786155846221561878) (lf 5436219409)) (node (lf 3020251173) (lf 774704900767711256) (lf 3020251173) (lf 3020251173)) (node (lf 1513271052884099088) (lf 8855419034664868462636) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 69826438324303) (lf 8486484175180238897236) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 819742003734659206) (lf 819740903148535836) (lf 972886383511928902) (lf 819742003734659206)) (node (lf 11289650596080848748562) (lf 1008922871206674456) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 12691900403601495457816) (lf 9150539922645040398388) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 1108019663920054450) (lf 9150639028225121796196) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 999887088878043286) (lf 1008905279020367883) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1423172670111186972) (lf 8855256896282189807644) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 53332287299617) (lf 981884780365398070) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 5460866824533992112136) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p41035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x228c997846c893f025c24f533180e60ce4074532b83d2022c995532f801201f2996c4191809218e1d78862a657047c1d792c4a653105c1a85327807e027a992c80110d54c8e07b84d70fd54c862678067086211ba98fc06708dd4c7607b84dd0cbe1faa98dc8b309fd49ce93980ca903f207c06553198fa2104a98bc5430b094c56065881512721ff403e531380ce061c0b8448f8d66123a988c5fd23c94c3e40088b68fd7019c3f5530d902a032a936c36d084d24f69368292924724f44918768a3f7017c8fd530780ce4c1a985c80110e54c2607a808180ce0202983c04300f14c160c380f5064a218a981c06725214c06033804500f54bfe20c8350a4ff17f4280486380ce4a8c471886305220054003927ea547019c402883125454a5e94b8296a507032c941821aa50f006c06592870fcd21b6471886ca5fb048c97dc07103fa05e2421c1e90116210a44cc929113122a644788a8908710340cf888d11c6210a949d2930195205e40b80caa513032c944819ea3cb032c28091e510294be619d8752a5ef4b2410a52f580ce03b404d807b25e7200440652f1823e05ba977c51925db172c2cb42e1811a0b82975c82d10954ba645e888f10254ae6048810506224ae2973d2e7167635ec09d8beaa5cf4b9c09c813d18714b9e5c2813f16194b9628a857924b51fde3fb88c6a5c7486c30152e18f161ec296fc94311b324f446c492f926224ba40ec81d01954b7646888ed1291230649e88c0a5b70f5c21152d985520f1a96bc227084d4b563ca85d10fad4b4e34a91c8a5a310a448ec103123924fe4a0893f24a52086410893b0ffd4b3e27480e890b7040442d48679272219a966c23f0cc60a62965c92910bd4b26425880192522002963c1b704294b1603480cb253205ca961c1110c2e08ca960c43709954afe434929f0699202e49d880aa57b46ec47752bb8c8e49d63b4927511dd4ae602d80b4a52f4a5c42f52b7844e10a2956c06b25594ad60ef81b901960274949c8151272202242dc09100a202d23f9c6ef1a391fbe45480cb0fe6207a3f2c85b10c61f943f787fd114e4a4a959c81901951fae065881510321f943f587fd11464a4e949807ca56324a445152af90c6238c45352ad847e0a4a955c4310aba11d2954c0e9005e05e2953c05323e54a9608f9294a54701e4002816ea543026c1a5880b253f24ec438529d812e4a6e27180e8a52b4a54065482d925220b294cc82d252f24a440c52959036480c0b748758fde21d2949c00908dd247604881cd123920a649c8828a52301e4933c0cb24ce1ff2420c911108149ee93d885aa51f079c0b7528d9272216a41ec93b10794a2e27685f4913f24e444f5289907a4a1e49d8816a50b211c10b5273a4e62072941d267108d4a060918176905f20bc4888860a4ff05bc03c927d905249ee49c87fca4f3212493bc93b104149d64a08920a3fb025c8fe5273852249c63f78862a4df250c482c93d120949b643180cb0fde2072935c23f052149a61a580cb10de499e49c8814a4cb0b04214491d80b202d23fac7f5123902160808084a4c71e2c3ea9261a37a1eba92fc4f70981497613e920ca37f1e2c8df48858e261f723fcc7f91109496e29b9259918e1ecc3fbc7f712691fee3fd893ea4af082c30152558152132a929c78b0fad4946496887b927a21ea927c787249d1fee3fd892b0f65493e1c083a2a49b1e8c3c083d90f8148d63c09234a4971e2c3d95249849200ea923c6030a2623a4922c8c30a6d490e3cb87d690ff250443f5241918224f4473523f8aea1eca91ec5b90f9924964928768a477142c3ab48c39262230a91cc79f0fb920de3fb883691af250446b523791ae250449552358d421ef2919c2270c4148c63b488db12622492917c8bf11972504465522d87d60fb41c782f4a4570dc41ae80e8a453094419f82f4a44f1e742b8922582d61582911c76d2395488619e82f48a431454290844f0036225449c87e2a43f1b6c2dc849b09814876300921b925e24c447452198f2e100c1d952178a2614d290ac4f123e9484e2df8423045d48461ce812702a9483e04b84eb087a127a906c78707ba0e82905c12302a9482606880d50bd9222649c8888a40f0354072822c88f301d423c5205914a480e488882e8cd719ac339877ea4030e0c1d0424b81b6038401d42498492092c3bf51ff80ea13ac23c51fd89da127a8fdc39f02a947e608481f5045547de2df84c6a1a3139c8fa50a9a1ae42a42ab90d0a3eb07dc2f647c38f421f0a302c5cd0c0947ce08491f180de02128f7c12302ad08d62df84ca845f08d4068822ea3db1ba43e647c58f021f128f5c7810f3e1f028f4c61123cf139c28751e5927222ca8f1c79f0f4a1ab28f0c33b0e61477e30a87cca3bb139c28780d10be1476e3c3827d0cad17be272847b80ea10d423d45eb8bde03942f551d989ca143a8ebc1f70c22139c2f851d580de139423d51d380de043404251d189ca11e28e7c7910af61eca8e6c6e90ede472e2e387cca3931ec432391c7925a23c649e88f0a38b16fc3e651c38d0246aa8e0c78b0d161a3c34886eb237f1ec43ea91bd925646ee4a0893ea3731e3c2b987b2a36f04cc0d94f398ad63ce28dac7910f6546ce72583f519c146c61fb83fd197546be60a83f517a546b62928527007546ae126833d054d46a62e585190b29) (ReplayFast.packedGroup 6 0x17ca33bc6770cfa1dfa9fdc65908fd0b9611f832b05ca21ac96593faa803107c48e81cd00b20c4c18893c927ff170c9fec7850f994fee1d79334a7f317143e643bd877a0f0c220c441087e1dfa944c08d065a4a229fbc5bf09814fd693d8292a5e30ebc978882f05214fce9578292a6f3073411551f9a6f247e29f8c7190fb54fbe11c930727db49ec14853eb87020e829f4c4d311d94f9e21a91d0a7cb184411953e3807e4f8603d93dfa5e602729eec6db0da54f6e317864ea7b31b5c38686d0a7af12e43e653d586be216a9a6c07126991d3e3a787cca7a703b401f807aa7a3184411853cf823e067a9e6c6e10f994f2e0f4819ea793055c0af812707414f1e398872f278b18d436953c38bfe13f29e0c42d08d94efe38780e8a77b05e49ddc03708f14ee610b93b7813a202c42453b5a64e11929d9c4f108fd4ec631786d2a75f112c13353ad904620329d5c6350d154ea636b86d2a74f4c3c27e53a5824605e2964d2c9042d4e8e21a93a189e211e29cfc5c30a91426e84d865f21394e762ff8216a73720bc14c47ed82e2480c3f6474d8e9a1f329ccc43508f14e5e3c087cca72b15740b9528591da4a1298dc8ed26354e4e0a3826d00754e462998142a71f2384382538d904a1fb218ac3150f994e2e2e187cc849309241445389900201f29c3c4f308f54e1625f87cca707193416c538180aa47c29bfc42d08dd4df631291c8a6f713cc0745379846617040ec52bf86464afc1715351916613f29a4c6db0f994d0e01a812d07460a221e6c3cd10114cfe4008080a65710d42325327887610e43bf532383d623b298fc07b24fa4a3a98ec8eb0c014c4e0ad85c503ad4c360788049060a4a82982c187251d4bfe1eb8232879b20ec0cf43c5878a1ddc1e652f5852e4abe957846ea543022495052cd81124d0a49ec06b12794a5e0359296a56b03bc95a45218a3e1482955c05323e149fe07f933ea427023c99151b1864a4c723f7c4d70fdd1f9603687e4882701ac20951af81f213f24a0c4d324fd24ee19392fe891f023c247493986624caa498c06d259924a626c92aa924f022497a49258b8e484a490c1e126a1247e03a9348922b0784989491383c24c12488c4d1263d2436044932680fb019c03e407f80ce01fa03dc06700f5067e045819e852301ac148409f8112027a051c08901450b8e04682e28343022c0d041a38116068a238c06d08e111be036846e8137022404d448b811e122a236c06d08d911d6036847488e701b4239429580d60a5214cc06b05310a5e035829682e701a40b9417180d205c20b7c06902dd12260478488891b023c246409d81120272050c08901410b9604682e4921346c48d749039262249247dc93111f5233e49888ce910724c444148f3926223ca3f4c9290fd121564948854904724a441148ed92724c323f1c9390fc522ae49c890c912724e44554839912620e2475c8ed11d5237e47688de91a323b446848c791da231a480c91f121123f648f88fc91eb247c47a47f192821fc247fc941120523e64a088f8911f223c48a48e3911e240246ac88f11a922f644788bc913b223c44e48e191c6244a44bc8e311fd2166471885887ff24441ff437f92220dfa443c91111c12136488884c8fcf24ec3f348799276225a429c93b10a51da649387688fe324843b443ff910e0ffa1bfc87906fd006e3f8801a8fdb1fb400d47e98fd2006a3f3c7e700351f8e3f1801a80f303d40338078a6ef07a4196840ca66b01ac99a528f823e01a4947537383be4dca914c0952451488604a92208f871e043e1521180be48428e8c07523a1476608691d8a3d304448f446518f0619421d2c7870749470e03991c2854f01cc15342f5812a0bd23dec7810f7915263c2854882ff01c40bf40b5812202d20bcc07102f1193e3c1864e8caf1e0c32b46538f06194a32ac7830ca9153e3c2854e8a971e142a545478f0a151a2a6c7850a990e8e3c383a2874f1e1c1d343a18f0e0e823dfc7810f7d1f063c087c0a36f024c8db41b3812606ca23ec07508f911fe03a847ea46b1e8491a52018f0e48028ffc43d23fd4dd602b91f2a35701cc8d552f79096085203cd2f700f14a060389280a6e7022c08d81b7033d4dc631d803aa6df048c0bdc07102f54db60fa817d80e205f20bbc07103ea05da9b5c6e906314a7e19380fb08320d2a434d29f10d14da637484c0a5e307a403583af25e1434630890d0810b01440378084a6cf1d249b2c6170a1d4d8e0fb860f04594d86307822e890301d4240535f8222143a9aec82d11154d6e36e831aa6b31c343f0488d91c62232935c33100d607a4206885f24d5104e19881e924d6104c42fc85f1252222a9abc7750fbd4d562e88ce69163223c4585353901220ee49c883aa6a304640c0816ea69f024c0fd9346a69b07d4074534b80ae474a40dc33f0e650a4e03582928197206c065534982261394074534782264d1627380e8a6874a4c04f534186b603a2412c91110494cfe39d84fea67b106410a533b811a4b1299cc89f0ff91fbe033808f0fde4c8299bc83d11414bae975821a891f10c42475297a52e032a99ac32b24d54cce45088ad927622b294cc095066e03a240ac0670196205449c87fd00fa001c49e48a381964a640b848198196205440c893912521ff4451807b001211b2997c0cb102a206449c89290ffa)) (q (ReplayFast.packedGroup 6 0x1092adbc179079d56d6ada897b027a262aadac13b027227ba954c071255156ce49688f10c8956c63d287daab5f1e343d755ad8f460f6c3e055ab8eca0e62ad4c6270c89569e2e0861c90fb1e9c3ef47618d321d8447a86470eba1d943d8925107311d8643e893307321d843d854e58b9a53943b1875f0d6e49bc3e954e58b9a5394ace55a58f161ebaad1c3e30f7d568624d84c8a9731bbc31394b90d6d567e1c3814b074956762e68594ab371bb431486b6ab331ba4059831aa78b025c04a93c4ab2f108c1a18740ab2b024404a86e705060c729fad3f500f9564e4658560ab2304ecab448858f4a2212ac7c1370a6d56363d087beab1705ac88455898e92143aabbc5bf2aed561e8dd87d4aaf7025c04a93b1012200cc00f86db2af556162e486eb0fc1560e4638534ab03232c913557f8b8e131aabec36d0eb555de3709576aaf71194264557987ba0552ab9c091012655caabbc0970122141c26355758c4e191aab9c5c1044e075aab8c77b074955be3c892e4aadb15dcab5c5150a6d559e04b80930b6e559aab4c5130ada14da989c091005e007c049931303a5559e29185b0aacb1f2c0eb55638b92165a334c6690efd50c626b9430aac30254048835f0635557e31386990c8d24de13a831c8ff31e441da87b30ff224daaaec5cd0b2d556e01f807b25e62432aacc5cd0dde463aaabc903128955563868756a10706f48415553a4fa05baaa8c24f04a21dfaaa7d1a90ade172caa6c8d911ce180aaa5c08d06462072aa4c06b04721f8aaa3c08f09b223b28cbc33103e24aca89bc23904c144d689a85f90bfe44da89ad1970bfa44d2aa2c7930fa9550e2df84ab0f995506087953f83ee03a2a9ec4f308fd54ee1fa8e78aa731a6476c55379cee0fd468855359a320fd473f55339d1a0fd469555318d2e1a54768552f9d060fd468f552d9d160fd4694493f927e24aa8cfd1a722ce198c8cf552b8c4e4722a94cd252a4f0fd474355258a2a165aa91ce3b07ea3342a90c3f51991547e34c864b2a3b471c3d8551b9a5a54661fa8e8eaa2f543c733551599c6544e1fa8e4c8c93189c32455119c920fd466f550f87ea3402a86d44b0d71542e3a095098fea24caa83c92d118214daa0cd41908d95416830818b208d4b7e96f859687730444081905e87630ec43b083b8aa0700fc04e55018b261222a7fc05f02b54f3e0f393cea9fb4c3c27f5391809a4e42382c6b30e092086299882100f553ee08c811f2091208641081428fcf1f9c3ff48a380d2228a992d32505c153e6031803aa9ef18dca7ac7a90efd21a6191834b10d20b82a79c6e50ca90b8e191823b05f20b8aa78c4df0cb611baa77c73b06a153b60fc812b02fd52f627594bca9d71e8c1ea87c0a9d31ae4a73c2dd07d1539646f894911ba240437786b729c71d743e954e1884a073c3e654df87120fa22ecc5d90dfe1f4aa6ec5c70166076aa6dd1bb0fa5491e2b49246a9b315a42e894d51182109447382010c05535e3128646a9ab144c2b48536a4cb49943e248f98cce23e447752bb8c4a4aeaa69c35f085153461f083a2a99f0f8c3e254cd84ea0e82a1fc5c5287d532e2de87cca99316f42a3415f8f164b920acc15f00420562a63c6ef0fa953163bc864ea987148c2a354c18f024f32a5fc6d70f9952f621e8480a9771e048f654b98c8a52de4798906a96b1b7c3ad54b38ef61952a58c5cd0c0552be2db85230a9152b61c183eea957230447886450ec614d2a54c5d70b39529e28988c10a695296291854ca9471e0c3e654a185060e92a4fc383074952662dc878b0c5e126c2d594990d99527637587d2a9370db43aa54998dd617243e9549786ee100c1da549592021af2a49c45d0ca952463c391c4a91f1e1c3e6548d85da0fbaa45c5c90b59496e2b5925aa9131bbc35d54878ee21f32a42c2270849520e2dc849b0b5551f62dd947ca90315d4925547f91ce1802a3ec1ad0b5951ee319803a8b3317342cc54798116023ca1e8515248b491446d547786da10a2a3ac879116951ce49687b2a8e3053c2a6546f8c6618c401d546d8aea14dc29a81370892076c265820109ee1822a35c5230b5551a6047808d0d75519e3b587cca8cb1c6c38c80e9044a143430e54638e3603a2112c225043e03a2a30c92f2369517e0a883a4a8bb09f41d0545b85da1b3aa2cc2ed07d1515e176945587060fa2a29c3670ead514612382f4a89f023c0469440a89b1ebca25c92f120d51261af8422a88f4bbca22c8db288724bc3d954418c4e1af2a1fc1510a9150f628a859aa87701ac45392b124e24acc0088292a873023c26d88eca86f024408180e8a86b16e42d85433893e10dc11a53d182224f42a18c431285f11bc99c807ca68b07dc0889344a85b01a42ae8929240a05caa15c1c1013550a619384190819509e022942581ee01f2a11c6350d9950861938419283f2074446840ca83b17040ed541b808a11bca0cd33900f5505e0958176a82b024c2f185df01d200a40d954138dd21322a08c5a7236d503e31a872ea81b10640f18078a80307b41d7816ea7631b649d852bf85f208ec95f53af8ffa01f2939c08b00d60cc40f49272828b208c42a87e9275e0512188d401123a073402c8313062208bc9e4878523bd0ef60bd83bd23a1502e37494098c261f32a03c74b0a1d4dc631e9370a80b163c2f6540389ce) (q (ReplayFast.packedGroup 6 0x160ab24c1e101f6228a252c4a30949552e4189429911a50a2436c2e110da552a83dc1c1036e41eab23c5bf0c41591625e9384ac870ebc511564183de15740b8563f860a08e4192930d2c7e10544068855259644dc148839307520f92b1fc305013558f61fa834cac43037406796210c2e472c116563b8a5e1612b1cc5b9098d58de0e080ef013958d63708650ac6716fc1165631808e06f40a1562f8b7e4f32b16c1c127711ede02380ef0f6d58ae3bc854c959f1c4c567562989721d32b13c5c70a99244e1d78912a5934b2403d56258ffa01eab11c305013d588630b95fcac3f24cc3da561d8dea1992b0dc6f508065512b0cc78f0f65585e1fd898ea55b0cac956487190a621c2b0ac6e30f99584e3cf87bcac230fec4ba560f805a00743c2878308c958360d695deabe31e9caf844a5894a1f324fec783132b1b948e54243932a0fec4fe4241848609043f8560b8f5e58263f8892aac0f1fdc3d7542f8c5a1942a07c029003a056c0ab93ad8f0e472a95ac08b25694e2e456885c8d1b0cc443146898d1a1dcc344517b802611d23dbc1c10f6d44163c587d2a1d3126c36650e18dd202cc26550df84725792389c7a50e25436e2188488a06b472c0d9501f8b6e1f32807c25b0c95254e0c086028f6f02749d681428c0f40d430387b70f7601cc038895307120f2a4a9c0dd281e033c11990350c0e1eec03980712bea287489290dd075e44aa303c9530c0e29740b58a1d0fcb0f6c8824607a01e0374a0780cf0466181cafa80f900ea01cc03890e921c2436c268865f0fca40f480f8292a07b0064003942ea03f0cc486f500f81ba503c067823300e201bc80f95f5201d407e4a990e701ba503c067823300de45ec80f903d27161efa8bdd40f2be9254ea0780e101ba254c4ab910514f2287451984030be645ea4abc79f0f7d254ea07895707c2254ab02c6df0c9d5806022807b2bf3114443c87fea81f503c4ac54db8b72523aa07c071206a503c3dd8073078a40d4a6d940f0f761e0407080dd00e2287452e816b0d52299488485ed0b6e1f34b0089e900e257e437490ef04b626f2b00d6012c070544ac4560194c203740678071045a261c10590dcab130e0c1d154db8b0a40d2a07d40f28371e8c1ec87bea81f287487380712b460f8c81e9108a27704f429d5035a81e0374067807112b240d41f183db046657d450e90e521cf05ac52e5029885a506a303d029207a181c3de90e701c2037406782330d56143ca0795f52275503e4ac8a5d0ae2298281ec0e101ba536a814d60107c6181c039903d22ca01c488a9029202e580406e80cf046644f40c383db12aa0ebc8c9503da07a439c03880dd019e08ccac450e787c6580281ed0290c0e405c0c58958a0771b6c396501780ea01c40379041202e155c81e50298c0e5804550902921ce40ec51e895f01ba033c03782130466407a81dc3d92076288a873d60107c6439a87bc68b281e1a32873caa1147a43dc4af80dd019e01c4109823321cd43de3038a3d15420374067823312be084c0c5913ca05301c4039806f22ca40a487b818b12bd5806303960100e201d48c491812212155c52e560181c20374b00503581c2037403890352c06062cb009108ac07038406e91892c031f04a6dc79f0be540d607080dd00de1f043cf85f32069438e81981892025181e87194db0c0d57fe0c09012a16342c40c3818d214942c6858818321b957ee14c882f02e5536e07080dd0be5461eafe923c8c0f0374067918729b6181c8c395ff07c657eaaffca5d02d64e2e1ed8a1ca30f16143c09187271657f607080cf0dc2143aafdc0712b1357d487354db87c608ca81dc07100de405c1d7903a8c0f181c3dd90e301c2037403985f322ba181c87194db01ba03842f987bb00ea461cac491810cc6463aa6dc6070f76438c07080dd019e25ac350850f0be6461a3dcd4db11c9181e2b387b9220a57ec3df877712be259406e80cf07d610940ce8201045a181c0d688e712c2236497755fb92aa259487189730ace255c2019243263a2522882c7a30f7d1ee63dc83e12b464412afcc01d00561b943748288abef16ec0d681d4abeb29844ac82131465438e8718584a20b255c4a9c3f312a5438e067879f220a1eecad183db0f020384871850f0dc24e2a389c07500e61c4c34650e381ba033c119807114c225645198a1d14ba084c0b590e2abe716ec3e655f180e601c41c483cea20b1e7c3df80e1019e01c4355850f220a2564af58a5d02d62872a59c6e7050652cc1d055ef80ea01ccaf6c62d0d15562607080cf2b1157ae0398071078948be28995e9245e489aaf4c13d29a9579e40188a508da002403d542983c650a2af2c3251279578e3f28292abc31de43be8252abbf0e241f555dd83f205e2aedc2392bb30ccc14955d789fa4e269c488b68a9700940168033007246b42a555d5913222baae9c4f3090157463d387dcab9f0ca407892b2ab9b472c05a55cb8b26068a98cc1f1066a4c62ae4c1e7023e05caae3c103039202d2ae2c32b0531570e0f68172ab831e1c8f655bd8452142430e4f43a86e50ca555c78f0f122aac7998aaf8bbe1f7a555c78f0f121e443c68f431c0e1f7c3ee85e50bc61c9c38e83890b1e2abc55595bd07d156fe48088dcab7b03a428495bd05ea02ac37495baab7b00d415295b6ab7750cc8fb55b987ae) (ReplayFast.packedGroup 6 0x1a7c32856fb8b725be62d696f58ede1f32931c6ef24c5496e3c7925aac972fb41fb8d56a19b24044a387d4a18b369c4c58b3e940b46f48da4a0197e20fdc6ad49a588c20a16142865493430c24032499da18a43343e890ca92f724bc97043098926125c04b830912f60bac0d885b914090c262dc87cd0ed61f7c3c083e71402124c16e8097090656f4b25807100e60f3cb7a87830f020c241fd899d133226ac4d089a5131e25fc31394890f16144c1bb96f79206241ab7ac5072de7162430c55458dea5512509c33f0ead283e0f980e8940316e4249849705ba025c24181b105d61f343b587df14022816b25803b0a1202ac30e84cb021e5bca500c7830f0228045028a0f13de284c313878b13ea1af42b59696ade7018c18f56f187f60fcc6064f9997ca0fdc6a749278d4e1942121d4670fbd08c61fd8c3280cb0bac0d880650462124c24b8097124e090c7cc492785d606c403282310b72124c24b80970996090cb25892700752c2609e813f16115bbe32f9260addb09e432a544ba89656bab75c2790cad5ba6a5b8646adcf30ac34c8c28adcb15d4b71c3f31c755b862ba8ee09f33592c7cc803aadbf1e2c8e456dd9182241429a87630d795b6e13c831ead13512ca4455b587ee2f9a98ed31d07f60fcc603531d97be0fdc6a4498397d60fdc6aa497b930625ea7efc6a70cad3f4e19f87549f971f843ef87a52b893f261af8fde9f871e7c3ef4fb5824a05727d8c5750ad23aba7cfc56916d13e6e3ab875b067e1a74399498b8aee5a22032c2310b72124c24b82dd012e0bdc0d883e705d61f343b587df00ca592c01d898b1f33044c13b831e9317132c493c06306c30d8418f40658f061dac3c08483003a01c4039815d079e3e6c27b84a11f3e01941fd898a80cb01d4039806f00ca3ec47cc95b5027e249a7cccfd31f8e3f247e18fcb1f3207c4025833109ba03b49664fb180e601c47db8faf1f623ed409f83af12fd3e7e4f78a0114265b4c50289f50c4e1af42e8931d12153e6eb0784ca924f01cc038806f124e25fc7d18f9f075e3e6a118c5b90926125c04b84ad094e02c405582310486592ab6cc3fb18b9592e17381af01d108c6118964aadaf0804213564b812e06c4175803b0613262c1fd89ee84630c240d8815d0461260e1fd83f3130508c63e68fdf046146561f983fb18253fde19f872e9fbf109c0f9822c84631e040d782312c9643547ef8ff6a26b0fec4c3513397da52245f850d58ace43542fc85ff226a14cc85b50d5a1aa46542fd9132adab56948da8d449fbf3f7c2fe8ff8ada715d46b650d58a6643542fd90b292f725ec1fb89e4abaf03e4aeb54998db652629c9c27b27254a260f49288a687048c9a152a181e24a8247cc69311f12a8634a8aa0ac5b03bcb16561d8f265872af3c0f92bcd573e04495cea9df03fca77519780d6465aa16c1ef285950560fd9414a5e30cc497856d1821a4aaab67c4d524fd1fbe07c87eea1071e3c84156658dba5992b18c11b2c61588e0249622a9cb1bbca7255cb83d6572aad0c5b92b4144de0219136aa731a54a9c56cd81e60272a15c047285552a628c94a8a7c703cc9f1494181fa250249dc0fb1275123e26b848e92630cbc498492980da24a2b53c5b72d4d59c62679670acdb07ecb3656cb83f65932b31c1052cc558de0239636a1c3171c870557b8b7e55eab64c1f502f1577609595dcad8f1a4ca6b54118806490a9e8c1f727a124860348920921b03b4486522983f65042363c6c724515b1602d8288ad87198c81e56c1835a16b43be83eead7f13d419f80e8ad475a8c4f556bd87e60fe44dc56bb8eee0fa2b5cc343084d5ad61fd96b4ad6f0fec4cf56b587f225dab59d69f2d631fdc8dc56adad5a274436c89d2ad5f0fe44df56ad8dce1b7457056ab925e1ec2b54c2272b4d5a9e0d69674ad4b1ddc1f549d787f2275ab51c3f90dd226fab50c389078d5a7e09e9568ad3b1a643da569ba88a46a2b4cc7a50fb9206640c800300265062b4bd44b0f655a563bd868aad2718bc36c8650ad23061c346568f81ee40f2b46d27d00f55a2e1c183ea88e310b423855e385f24a7aae2c4ef067e1b24396503da07a578a88ec23f2b89420e2b585130ac541ee83d908322395a268589032ad0f16f42a456858f321e3c3ca8f8ead075a0476e86ed1dc55a0637a86ef1dad59fe5bb869716e159f634986991db554c676995311d99249e01f8926acf708e41988290acf3014c8f756778b6a59d629185acace718e401d52618f1649843e95671885e1222ae9c66f2ba548861269220a6f307d40819378acdf013c3218450acdb13b42d485f0acd71b6c31d84990d9959a62e09614accf599c721856b1ce5599e2b4856f1c991cae12282a68e531ca4073872aaccb0bb418c48f98c4a535c37a88f8a3cb0c9c07f873d23c9598e184966180ba02d2b2fc04b01e61344216965f278222849588879116e113c2bb84fcacbf012c079856d0ae2113ca3a84fca50f022c08f81e7250d05160268144acbb15b42b885731e1d56ce02b91f095431e3431295b30f612a265508a890ade29fa550c5750ad62a82b2dd6090f6125964b2856912bd576633195d8a077038406f86e1207559662e381daacaf170c2a656558dca594e3c191c4aca3145429a564f8ff61f4ab16c0472c5950163069404ac9b16a40d9564b8f0a)))) (q (q (ReplayFast.packedGroup 6 0x2fa41fb8d5298e335bc6b094e51ac5318663a83fb18e25b648e28c6098eb36fcbab91c51b4d080e3c18c7504063ff61fd8c28840736f45f691c5040531d663a8dc292f725ec4a24f398aea3b12504c5751e71083628a86290f265c24483890b1206237c1ba9732840737146d28d9914121e2c2ba85cd2e2e237c46c894911ce44142ec86030c021c04101820d2635315e0fc812b03651d9e3b38536986b3a147cd82e71342120c7e59133186931568ca8c5318aa315c1fd83f32e6e5d546074c5787f60fcc60b4c55a63a2804a4486ef120e24044828947123231543c587d518ae0fdc20b8be718ef1a643a04c579aa23534b8e86270a2a0674ba44c5597de0fdc6ac4c53ae76592a61ac2dd189e16fc3e6877118ae31945ff8c4b07f630f461f97551869312e62583fb18a65c6ca44878b2d2d314e2b58c1c98970fec62a8c790dde3ff42eb8c4a97ff31d45ff83fb18752ffe16e83fb18ee319c629878b0c4e145435e89071216240c46f8377287a2ffca26c19d2bbd44ce277872e98eb0fec63a4c6587f6309a62bcc6518ae36046be8d7f2eaa35da62bd44d2e5a2fbc5f38bf118ae44cab96d72d2e5e35bca44890b11be5cceba6943cae5f364cbad856b1b055cb66cd8dc70a2a522448588df0b2a175c6c6544d9b3237146d785150c4e1af448588df0b2a175c6c54c659b8236fc6d68dbd1b2e2fac6bd878b0d32145463287af125a230446c975898cb15ac6c44c4fae66319462783fb218b5cbc6194c4f989e0fec6318c6118b25d5462f4c578f161a64b554c4fa18a0fecb6c8575189e5394ba88c68989f315c62794890f161a64a2656d998aa539463c50c587f631dcb8c8c6698cb5cb4b6c973907f631446398c71218a3192b9ccf931ec65ce47c89245ae2e14542ba9244ae675d4cb998d732e7f5cfc6c05733ae66367c6d48da71b4a5d5634c94890f165aaeb558906ae675d54bab85752eba5d6cb998bf0aebb364ca728db2aeb7189c34c86bd120e242c49788c311be56943d78d9d0ebe5d66a1e81bf0a6d5d5e6cd94e51b8d5d566cc8dc51b5e5256a4a9716aea737046df8dad1b7a365c6d18d7b218b1e2c2ba869921895d4631386990d7a241c49787b4ae9f5cdc500574d833a0faab75c6a92dd55d2e1f98e48ae93240c1ba83eaae8f2414ba2c9190e7d5b6e1af96daae871e4c37a87d2ae831e043e685bf06be0f8c1168428ae7f35f4a728d74ae7b0fec61f571b87f630b2b8cc6270d7a0fec485971b18a554ae1fd8c729d0b26847cd87810f9a16fc25797192a553a0674286f51d0154ae7e184831f333e648cad1951ad13e66a958f991ade351c1fb9732ae770fec1f98c14ae7331bc09f8f22ae6f0fec1f98c18ae330d7cb8c57358dde1be476c573397c653945f65719863e5c641f197318b0a1f12b97cc31187e539461d572d87f630e2b94c6ef0df23c7ab92c5cd0ba23baab8fc13f027a2c4a7cfc5771f3d36de37786f91b6d3e6eaa78f9aa18b1ebc28a90c4ae37237cb8bc5152b395bc628a959d0f165c7aaa7c4ef0a0a51861b18756a46352ac49650b780c611927cdc3632e36268424f8437088a42dc3c1864f0caa0c3486a84a3246e3e6a86ac74d099542de4d0971b2e2243541869727045e0c34b88952b28c25c9c3e49711090642dc918546189461d5c3ad86a3103648deb5287dea16f120c16e9711093e5c9c01b802502ba090c4c590b6a4632fac6aa8da3041e48c2604c20124620fcc60496f0a4633e64b968d4d1ab2553c6a550d5ae365c5c18f50c5a46e56720ffc2dd07d6577c12181ff06ea0584862919507e65bc498e83fb1816305c60c8c0f0a2a1e2c31392312b39431686290b728c23e641fb90d517bd5186b9286270d7a0fdc4838bef28c22f6285bcd4d17b6353c6ad97290b9a06ec0df90b6a18b365c5f58d551b4634fc8628dc098130fec6058c172a9e3022b96c3f717c62fbcaa78be0ae5703fc98d57259b6636c469d84030ff15c6e1b189a12e225c94302d52b0c09496e289925aaa570fcc898c3fb18091f26355939709461d6a302d727093e00dc0d981f307ce067421b844508865c4416e84830c0a1f24251971b0f061d3432750c58b9a083c201913093170fdc5ee47c9863e0f9c26587c90eae1d6c3bf866d0f12206c7e182790d22095401b81b303e607e4012815d058e0b142c1931d218a54ac6cf898b166d5ca6b8e8d488c0b5c9c24f8037004a057421b84450886120c6bd8d9717d635546d1943d11b6236449788e70c095c9e28394328c0b083c30287c909461d5c3ad877f21aa1a4433687890f5e206c7e18dbe8c0b132c12184f70c0a3702b92c9a1093e00dc0d981f3033a10dc222971105ba120c18684a7095e53cc4c182430c3a4654b91c3fb07e65bc46058c19181e52542cc5721a87a5c7e91b87b093070b744c1971ba63a5c741fb8be32e362f9ab8ecd4d1aa25c6ea1e94958c4e525446e571186ce473424f80372e225c5c18f971509460d9c3ad9719858a108ab8bc4af2e2b1f34b89c77107d55c460d981f3084d473628284ef0ead26868e689a0a4b3496429d570f8aea14eab86c69923915c2e90d87b4a39b16e40d691cd0b5924fe49f87b2ae1318a437c86beae0f1bbc34c9260ae0b091c32a5703ab4a1ebc3c78d8e93432684b7d570186be0c7ab7fd6811dbd496e09f925aadfb) (q (ReplayFast.packedGroup 6 0x180c90d87aeaea7195418684caaea306cc06a8037093d5d2e2e88f2eae431a6477054718b86117ca38571d87ae0f12a3fc90711e656a254ac8d928fd080e10189a113de2a547bd8e8d28db0fcc715523f9f0a0fcc72297611c9d3e161f98e4a9d1b3dec7268af113de171c16e8fcb2946120c7c2975128823a34a4497709d1b120ca208e8d0f16596c5d74f859f0a0fcc73497611cc13e4e2ba8ec09f0b0fcc7324f7b9c9a2bc44f782e701665a7416e84831f965c747bd96db01660b747c9923f28da5394a448f851e1151b678d86270d32510448388f32ed948fe16e8f171e1a510448588df23523bd27c9cf031e0e5d8477e4f85aebe5d627bdc0b32d3a5c747c980b309063decba894411f0a522435e875d2cb62eca7c2cf6f288a3e127bdc0b31ef651b43c59489120e241449789192eb248fc7a5546d8b8e3d6c7a886270d3215d435e8907121624bc46188eb0f5e1d7ca364f7b9ed63d5c7a7878b2ecd393657889ef05ce02cc2e3969d1ef65c841f993971c995c862e384831f964e5cb8e8f2d1e523c14a728f0e9ef75d2c7bd8783238a5c827bdd74b15e227bc16e84832ea65dbcba88f7b29120fcca208e7aaee30fcc73f4e8d87e63a32bb7c3f31c5d5d4e16e84831f865d4cba886bd0c4e0fcc73e574b95e202cc16e8fcb2db6171c9cb84832e965d4435e86271f0652247c3574b8b8e4e5c75e5739827a5b861bb839895e327bcb708af12e9627bcb708af12e723f2cbb4878b2cb65d8e1f98b60ae7327bcb70976315e30b9c7e58e9b01665b6c5784f9381665b6a578c0b32d3a5c74241976f1f262bc45d3878b2cb55c8617580b32e425a76016973895e32bc4b8e8f749f2714542ba94452e5a3e4cb4e8f80aedf02cc5608f551ece3d8cb8e878b0d323d342ba87af125a5cb447887632edb191c12a9700adc327bc2e38fcb2ede5b849cb8f24adc30b9c2e396e1272e5db2bb4c3f31d115b8628a80b30b8e120c9cb8aed1f2a5c747b985cd2e2e236c46c88c311ce5b84bb4576f8b8e4e5c7b2576d87e63a1a54ac9a1040627bc17385c705ba120cb6c824318e22a547428ac71d1e3e6cb7297652ed70fcc722576585ba189c35e83f3120e242c47988df2eca390c28390e10ea611243488644aecb46a471f56e58f1602cc2419751288a51042e396e50ace3b04b9fc5070c315b9628a973eacb704f49724f9b9f360fcc7274f9b89065d447bdc3f30d7a189c73f4e8f9d0a171c9cb8e8f1ef60fcc7264f7b9d0a31c42419751041a51042e3939709063dec7cd965b1ee13e6e28a85cd2e2e236c46c88c311ce5b94bb44e8f87e63a3a563c2e71d0a31c4b6c8ac72eca3e6c1f98e409f371e2c7cd82dd09060fcc72f8e612ecf15d4b4bc6272d2e1af2742cc7106ce3a148e6802d093d5d965658e8507e639a2563c5c7272e2b1c742975387e6399a54ac9a104060b9c63885c7048627bcbb28f8b152a3a14ba54f8b98e25b6405985c7241e120c28a8f8b2e4e141c24890e10c3211242b3853508ca22fc03088d703b20674a1e4f8b8a2a171c05984832ece3e2c3c58f392e7d3e2e0598f750aea5cb48da8e250f661ed43c686912ea63e2abb3c5150b8e4e5c2418f731f2a1734ace88db11b2230c47397672ed3180c29b8201026e5372bb3c5691e8d5d961738c7113de2b04742976387e6398ab97c363063d27beb6c89eeae435cbc87084e32dbb127c22296ec93df0b7424189ef2dba5c84bae97632eca2414ba889191aee35f46c08d7f2eb31a64bac57658d7a189c6d994891b5d5d8e6c98d9b1b323674bb0c69929125d64bafc8ff122d5d762e39396aea3145405985c70906241c48588c311be50f40ce81d9026e14e422490e109c65d42bacc6ef29721cfc22484f721c15d563cb84030fa95c8605985c7090636b46cb8d7b1b7a37049cb8dbf0f161a64baa819d2e415d560ec813702be2ceab8ec5c7012e089cade81d72b4e069494d56dd9f9627be17385c7241e0b7424182431ad231c4b6e8d771ae636044f786271d0a1af46a489071216240447988df128e5c746ba850721c21d4c22486912b515c762e6859928220674aef8d32adbb171c9cb84832e3a141c87087530c32112434885672dba35bc49695a51ad95c762e393970166120cbaa8515292a5c74a228d9f0c4e1af448588df0b2a5d5e2eb8d84ae3b171c6d98da90c4e1af4483890b11865c72a4acdb11b8e52546d357558b8e4e5c2418d931b3636446ce86270aea1af4483892f2b4a46d434886951a6e3654ba9c2a30d1131c62e3809709de127c016843718e24382ba8c49f03b25d2601b802502b55cfe3d9892d1182236429b943d026e06740ec573981c2127ab9bc445093d5cb62e3972cae5f171c04b845908c2127c01d80d501ca06a411981d6ae5b24b449a88c12e3b23aca3656d98b8e528ab2dc5070d461d4aa22c5150b8e5c5c46d88d91186239ca3650c5889243827cdc50728c13a162e3809706ce514c8e68c718a165c540d280e898c313dc39f4c4d8c521e34b2d4c358f4a1a3a101c9a105ba120c7cd8e85186a1e0c7e58203238a31341fd90c5187131366b9973f1af5080e3c1820318c231c4a2291c507f65c6ca4486ef0f1624044a387d3189a53946104c4d989a1744620544587f631cc6288d53238a31726a9c78b0aea5114b8b4c718f0635a48e28c7098eb) (ReplayFast.packedGroup 6 0x23c4482864705fe51025f3c78b09062f9c6c98d9f2e2e1734b78944511be1a442538949293a1d4abbbd7771add5de61fc8d2caeef0fe4669577587f2340abb2c3f919795d6e1fc8cb0aea70fd4648575187ea321aba0cd4d07ea3212b93d7272e7f0fcc1fc8cbeae4f324cb91c3f51ab53a16acc82e71d095c661ba83e8adf70b7418e56f980720bd2b60c2dd2d811f261b687c8965732a467a816b16555bb60ce83ecab7b025c2df95bd0f9a039c0728771245a0fa40d9803505e95bae68097171a195b9608180b4adbb04ec5a055bd893e00942df97272b7a02d24d0d2f913415b662df973ead8306741ba83ee84871b8412156bb8aba418ab52cc8107fa2f7a44bc897114d5a761c494df0f460f6491083c6ad2f17443e9535787fa2fa2969c7a307b20f1a7e4c3fd17cd25d60d793570b59090e12189749d1f18943c692d2940f0ddc3cd87f092eb3a3c4ba85b900ca281c7e4547b8cae1944230947a9d1f0fec747565386da108a747c06512ea3a3a97cd2f90eb5553e353875aa90315d461054618f520f2a4bac5b9294625d283cc0e3045525d64ba907f00ca16e45039078a58332f41fc8d58a0f316e483c83f9272e2f5283cd39717dd31c669283f91b7d2f0609e8b0293330fcc5f34975a0fe019496089750b72281c7264975a58241fc2dc849300ca025ca408c710a0e186430e8a070ace26641fc89751782088491594610eb52666283861d181e266483c4c71a58241fc2dc8065140e16e424187cd0ee2539c6385245a48a537aa72c3f9196952061f992c0a8c3189c34887b5125a23c4323825b17854d061fa8d54a58341fc2dc8a0717b9491616e9696a47f0fd463f50d587ea322283cc7cd2b7a1dc483c509f86da1d5a83cc221245603a483c8756a0ff0194464c3fb119141f6283861c8d431a843df5079867e0fa2464c3fd18fd20e60b588c91072065283bc5070ea50dbe1b79340a0eb1e8c35583db0f7d41ce1fc8bc0a0df2ef41fa8bdaa00313dc375875295a71e345694fc99f162f7a7dfc4f70dd61d5a7ddc3f917a93ede37597549f6716ecb604f9b8c521be435b4bff87ee2ffa7ccc3f919bd3e2e1fc8bc49ef70fcc7a1c3f919593a3e1fe8c809d1b2fac726c3f917a131c662a944107f2241c5eb8bcb125e520262ac3f91799313e3d496a098970ff46464c0987f232e25ffc3fd18f92c261fd8c3695e7111421b86a70c9d2bc61f98c1095af16d43e645a38a5606c42d6424384861f7c2d196a495a71a543d84ac7871253da54ec77d07d52a162dd8a07835a5be24d0c4ef0e65083613c831880cb019410684af134127beb5d87de841b019410649a186c60c6a4c1c0b1063518162dc820d8f9a080e3b883e880cb0194b6c82031342019416e848313de2bc47268f7b1d1a3f2c91f4203934201942e3820305ba120c17389ef04863a14638820d158e3a3c7cd96e52eca2a3a106cac31f162a5a0ffc97d07ee279a032c20305ba025c24182e700ca16fc9cb81ff2d3a260c10684e3094e141c28480e91f9644cc62a85bf011247141108fbb1f6e3efc30d87d10ace28543028a9c9307594c032430987e62612106c20d00ca16fcb8a420d80ca07fc1738203090608347e591330b7e4e5c16e91c50c32159c184898317fe312c4ffc3fb1319260e50889f112fa282cbad8a0286133194503420d80ca07fcb4e85bf05ce1874aa781f31e8507fe18496fa80cb080c241806503fe18fc3c1820d0942128c27184a7093e00dc012844502ba195432782c721aa3f2c4c189ff016e004c045808920ee41248009601027a04e44c649ff8f06128c25084a709c6127c222864f21aa5d44287499f895e1f32302cacd135a12a609f9478841b07fc03282e70406120c3028a85095e12a47e5913313065bac4cf89ff05ba0834536862d2dd90836044820d0dda0fec84f8997132617344d64a85a94607fa4ffca9915162a14a728a9c930727ec50389ff1416539450a420d95f20834562460595a6181425480652dba07fa302c1ff00ca553c24f8445086e5d4a0ffc203011602240ff84a3094e18147d987cc8c0b01940ff84a315e6138c24f80370366129cb88860483ff07fc1738c4f1f8644cc3c0898315ae080c04580890f9a12bc584907921021cdc83f86a52d0507fe4c18ad700ca080c39a8b092a9e07fc24f80ab25812c2605b80130006030c0458089095e12a483c907d20ee13fc45b8899089e0564117904920de17f458489fe83ff260c56b80652a9e127c01b802502ba5a7404b82e701d210dc9cb848303fe120c604498395ae01942418983189e3f0c7cc4c4f80ca0b742418fcb189d2bce16e84830f9a3f2c3c08c4e930701944c18037093e2b4e27794609307260c2578ad700ca06cc302c36301ca18124c1c06515ae080c04582dd09064e5c12189832e46267e5698ac315e6267c54b8aef027e491256bc06505ce080c045808905ba120cb888fcb2266313c9cb84af1f9241e4840907506ca41cc39d8af915ae2bac5058a992e322b8a83ac2030112022cb888fcb05ce44cc9cb84af210241f4ba08037004a41d2ba0c49f01ca5d0283ac08b0112057482490750fa22854b8f8a9c9f9301947e4975181a25d42032c0652df55dce271850eaee31e84347576f8d3235aabb6cb41239e3512bb3c49f09c6132abb0c57b16dd5d661078b0ca437))) (q (ReplayFast.packedGroup 6 0x362459d8d3f3002146491357eb833a5faac04c6290dda1ae2c03c7910f1e34d2c02c3f51a8d600e64183f51a9560066cb85cb1b115ffe27685f2affb5ff46ce85cb1b1d5ff62e885cd1b055fee06f82f4aff35fc4bfbcb350ae63612bfacc8f07ea355abf9c425057a109abf8c57b0ade2cc2bf7c6ef24c15fb61f583ed012a5f62bf5c5c9246d5fa6049809507d95f9e27a91f4afcb15ec2b78b68a627033406b823326255f8ebec803b2fc306a41f557ddabbe06a4bee57df96da15cc75257ddabbe5f040d28178afb734049778cf2afb30e3c1c8803aafaf024c04881d8afab1eccbe9c7910f1e3732be8c5c52fa15f1e1f683eb012a1ddcbe357d18b16151abe7c1d503b2040c1195767aece1322be6c4c9020e143abe5c33705e95f260fd97a0af8f48b41f697c5867e1f72be1c78f0f223802be0c3890f4e5c241e757bf8bda13d43ee57bd87d21b1c3bf57bb828649e410b57b98dde4412b76c3f91a194a9603492a4a9d318a437c94e88ebf1d7c35c859705ba5bb2bdbc223084d5ed63d482a30c5a1a7c34357b38ba23942bd8c7750a7a1ef2adbc3892b6d5ebe2eb9104af5b542c97057ab8dea1a5c39f57a98d161a1cbd3c4f308f15e962e297a38dbe528abd0c0e3245918ae377879725c246fc49689331256102420589050fea46eca4486b70e821cfc2ec862b01fe21b2659c3f907e632cabcfc19d0b355e763d183892f370fa41f59221034a06a4adb57998d4a1efaac6c6a52b195e5e35287c2af2b08040ea579385ba537abc8c6a912ad5e3e46d88cf244d5e360b5978b87c64422bc4c8cf11b55e1e1fc8cccaf0b3b7c34c8ece9f973f2c4f74e258f161e4471257838dca4ffabb4c1c70365312e02c80b498130fcc6044beb9c9a312c5f557658ade3aaabb1c3f919cd39de1f98e76ae971734ba5575188064b52b99c1cb07d93566ba98d58ae471ea431c877ea6af041405a4c8ba6ae322ab8bc3fd17e15c462e68213241d5c2691083e8ae0b170c057845f09955be68da8d30ad570fe4655406580ca55f637093fea8a71dec1f4520fa5c61eca837d1c70f5d40d6319826f0ca13dce36f862d0d3a193a746c54d089219225f3c5670a912bce2db852300c6017c2a6459991b65d342cc406597ce01946bd8e8d1f311f2636f8af280cb01947b986e10f913dce37080650f02472c5f3931c888b1aac1f1836d05a5090e1fc8ce480cb090c03284450dbe2bcc24f836d23993a167b982f4888b01945f382432d563a14b4d82430dc23a14837844509de127c01c8037206a483c25194872de140d6071833f07d20fb43b89034a41f1b8439986a32af9111612186e11d0a41bc5f3920f0906427c27184a3093e1f3422287710ed60fa4910868f28a55bc617a83e8a13f1b8484f4e858dc25c441b386e11d095aae5f38d5cad370fe467155838a323352a8ec3f91931514e1fc8cdb19ca547466e507f8dc6514a032cbe720fe560c37083f900ca32b2ac1c3f320fd54763c586952d563e6aa25d51d2b514d062b7969aa4ab3e6c34a944aa0ff2f9c6a48e8d20e70fd46404c8da6823232837c24320dd23dead4958311ed2ffe5ff83f307f641ca62ac3fb18a92f9e1218be720df3a343f089ef09de1c6cb7c849e9f77171c92a4bff97fe41ba746c6e100c92f9e3708be69c9b0fe46a9c3fb17a131c61f98cb097cf2f9c638878120fe01948e58e8c98e341fc5f38d530486141c7dd80652b8e39346385001827a14da726c5070f164004b2d96f12d523932b78c5072ec640065f58c8d2d524d027ddcdc118e65aa4bb44d5397ce090c0328d529ee718ccb824d53890656f4ae38fbb2002354c7b95001ad821e2cb8b85cd0aea5bc446f88d90d22252447387d3200218027ddcfbb2b8d5b061fc8d08ab8f33f41fc8d96ab7b3704693c3f91a4d354e6a992f987f234927ddcdbf1aa6368a5f3cbe704863eec25193969f77483c35587530eb64be42778733093e1e8422287bf05621a2a5f3c24317ce141c83f80652e1216fc30e86192b8e159c27787532e4656f47dd82272e7d56f634884830f16569449683f32b7a089c3518e2f2cb65b045af55bdab7a41cab91d7332e455cfe1f99764ae67089cb9f572387f22f5ab84c06517ce41fc12184830b7e141c30e86190ace571c277972317de5c246485723ae465cccba855c7893e50cc01281032b9a571cb8957338ea61a44ad2892d0f9a23643b89732aea332145f1822707ea3532b91cc9317e2089cb91570987ea089c6ac4be7a0fe090c2418be70f060194579849f0a0a13bc3e687530b8e1a44b8497511f765e046a983f917955e061fc8bc8aea32f8c5f796f117c95c265eb83f917e15b06314851511b22414491943d2d825c22b75c94924895276ba88d4ea48b1be43c987d297cf41fc121848300ca5ddc5f39245293a539c28a978107f25baabc0c62711ba237c480944107f20b74a6f8ca706ee1e5c3b454e787f23402a4ec3f91a2d4916241878b29ce5c6428a949d07f249142b58ce8a48b189c9228c9f2eff0ddcbbec92328e55dee1fc8cf6ae330fe466254e7a92a354c1fc8d04a92b0fe467c4c4f8546313a5f3d77709062f9c6d88d9b1b4e525431385152e2e0b7446d94df1a861e5cb8c890297cf120c5f38d611ac6527628a86270f165c5c46d88dd120624041ba94e72881511631395a5125a) (q (ReplayFast.packedGroup 6 0x1734b4e918f07f20f8cb8c87292ab233c4652958b164d5d7e6788ca5164e48bc670518f8b9a0f8cb8c87291b6e463ab8cc3e32b195bde0b58b3caa9b4af4aba4b2b953a538c6e298cf0bd60b7caa6969d16565e2cb78c17b02fa00d41c896e981c65bc2595cb2b07f2363c6a2816b168155362e597fd07f233d2a71ca9d1b8a538aa9ad2d5248637faa72c5c72981538eb8c8d609b8b0b7c6ddc3831a430f7cb4583a3038e10923cdcd210f3656f2690cdc507f234aa3cdc6271b760fe46908ca90f361bb41bb96f731f136ee6498dbb0d261bb417d975f31f13d5ea7186b89d1b15c4aa691a89c7f084c2bb86029c2f04dc12a83a49bab0fd464e4dd3a9ca32223afc5cd0c4e1bbc3af87d2948306742cb42fb8c4e1d0417d83032dd263e23dcc25531510b7e989819d0b8e5304c678a9d13fa0b7ca9a974b0f7239ec7ab8f3d25de237c4a494112f3a385a3dcc2df13fa2a74c679313033a54d452083f50f712906ba58e551482398267ec3f32fe92d66c728d56963f0fe46a642dfa62606742e394c1153a640416f935516b21ee46788cff164e4bbc10985712a991ee69aa87b919861e5497788df129250443e986ef2f3a328a3dcd355163e339c67e82130ae21e5437787b90c052d669aa8caf1976290465842dfb2024c4c0ce8a9d07ea171ca608dd32f660fe416f8b591482600a6e9d7b31cb639945b1851925de236c46792272f3a37525acc3832f66171c16f8a411cb22d641ea98d30746054471f4b598dde5ecc6e69849128623c446c89052aba165cc7c8e410a220bfc0a88e8c94831e5428c92ef11b6237c46789490fa61bbcbce8dd3244e2d8216fd7b3148239447318b5914861e542b886270dde1f4c4a1894911e2241447598f90d6e180c30082ff05be081c10884f90c92205c4569670b203633cc3158ff87e636ca9aac5cd26a95f3e3ca87971a695b161c190d4a6270fac3be83830722171c989838f13fa0fb49169221066e037c06980e30466075cc5380af2d8a021401d84570a8e5f3c16858fd8b9a17445c657b38b9a5ecabe7c7bb05a95e86bd097cea19b4334c7c58fb98120fccc7c86f9196d63e631386b88fe71be43f94a9d835a633c54e98f4b1ef125cbec58f5835a50d4a3e8493305217cac79c1ad2d1563c625881d6b1df0f8c21258eda8e2115cbec58eb8d22568ac74c3f31cf5639e1f998e587f232eac71c15129a162be1fa8cdab13f1e7c1f0989eb1570e3cc554e41b15e3902c70d23909ea3f0ac6fc49f098563760b5879d0a32636e2e592ef2f135e242b058d989da17b2c6bce6107ea33e2c6ace5507ea33aac5ac691316956fea1e95bf0d6d4dee03a937ab1a714542cb88db1186634c2bb8569163a0fd45ab58d38a2a14dc09b94d0b1a348e419f9454b19f5f1cc66c1ad2f91632e1fc8cc8b0af615ca9254e587e65392c64c6ab2c25631e6b298c587e638cac61d8b9317d4356c6183f321a9630ea728d50b183302464658bfad56351ac5ec3f51a2562ee1f98c84b1730fcc91f58b7835a0faa807c1370a75346e80786450c4a346a7a1cf431a9162d61f08956b1672c6c66a82133163172c30158af9b962d5471f978f8a32172cbc792eeb15b110424058aba4720cfc17a58a987c24802c53c1d503ae01640ad58a59d2215c45b358a39d4a15b45b658a1affe16c2c4fc5850f8162762e48560b13739641fa8ceeb1331e3ca23525f8892497ac4bd45531260bd2c4ad2e51751624e073833f3115624649a91ceb11f0694c46c4f50bd9622e2f687e0b1130b74a2a588787ea38eac42d7892351254eab489530ac1620e3c8813725c962061e983a2b0ff0e0c92e587d87060f84a2e587b84fa194ac3cc6ef2f5961de1fa8cdcb0eb1e2c2ba944311b661ceaae819d2d1561c622484c0b0df343c1fa8e749ce734341fa8e72b0db24b448294e8b0d733641fa8e42b0d339bc1fa8d08b0cf38c41fa8cc6b0cb0fd471b58639c7a0fd4669586187062794bfd9454b0bf39041fa8cd6850f053414383a4b0bb33141fa8e2eb0b739441fa8ce6b0b33a04aae585791b6230cb2858558ba25d0ac29c05d03b1614628c85cb244d613e3779754add71e4c7544e8191be5baa710c3470e81387670e879728223a043e94e1d9c425d0c70e584d8d52568ac25c0d50be5612637787970fa5611e16e86b8b08b13dc2e48600af2b0674bca538d86f64e340a05843827a55b2c20c23b0fd221ac170583f8c5a194ac1ec6df0cad5fae2ca97eb0b3560ee8da8d32a43b48743d9581187ae537c91095df03526042c1cc7190bd960de02b82d4a9eb1e0c31694f4aabb1454aae58358d4e09fc32b550daa1a1ec2c19d73f1ab141ce7bd90731a9160c61fc8cd090bf217c206582f8dde46fac16c3770f220eca013c3eb07da009c1c797fab057358cb698d5cb053035cbd05817b02e27a2013c093004e5fb2c13cf0325de3bd2c12c0732442608ebec83e8b04300ac12982ef01d13ec6c108fb12fca2e24b2e8ef6b0433a54c0d8ec8b03f174491757fbaff65f8ac0ec3f92fb5606e2b58ea4b03311e4344581787e628cac0ac0932fd9279604983ea935f26bc1fa89e49c3f1e2c3c8878d1c3d604eaef9811834a603e0bc83c4afe35fc46b6580d9b3615bc6c157c98f3e1f7c91c84f50bda035cbe44a95a5de172c54a580b8706054413e83a4b003) (ReplayFast.packedGroup 6 0xbee17d891911e22414aba82ff31f1385e1fa8f429b8b3dec6404d7187ea0fe46a44d0ba8fe63e25adcdc50f6927e68e78b5490db0c8c43649e387ea372a379c3f91afd11361e98e5e8037006c4f18b5b2fba006c22689e30de615ac28989f91a160fe464f4d0b8a6a189cb6049f9889a144cbe381ad2fba006c4f186f30ad65f0ca76819d05be368c6c88d390c4e161c59a816b2372443caab892d0b92248c4f783ab244243d2379c2df09f73434242c3f91b4d113600d8cd913c605b61fc8d7480371214bee97c7034a06b427d816d0aea1bcc00d844d13f20fe467749f98c4e5d8c28a853507f2326a29ac7912efd11362ba97c7035a06743c794472b8e144c3c786272efe0fe464e401b8aea5f74be381ad033a601c00d8d891b06189c28a947306f7236448289230b2e0dd42e483e90fc20b7408ec6eb0d71006e2ba94471b2e34dc31385130aea27e44fd91b5125a2304482892329aa14d41ba837b023a112c22683e900360b7445886b90d7a136c244416d89f65f74be381ad033a0b7c0da89e302da342c6aac3f919e5342e2898a0d941a189c97c4a0d87f25f6c6aa8ca682db36346cd8a11141a36fc6a196d30a26172c97786270f3a373cc2b955711b6112c226816d1186240c9c694d489f75f74be381ad033a278c27d8d0b1ca63e6431383f919ae326428c92ef1aab463c46d4d0b9ae635c428c85cb0f1e15bc977955711b6058449797c13075278e24297c7034a06b4379c38328aa625c123920c89f75f1c0d6819d05be5f74b2e8dfa890b342c2428cb2890f58248da4485890a0fcc6858e17090a121cbee980709f615d41fa8c8518f6320c8da85cb2f9e24b449a813711b223ac97786030b8e5e5227dc3f30aea32340d695df300e189c1fa8c7b190646d4289950e890f121468582df2e7e5d4a242d1c71c2e4b042ba8d0b090a52542438c090c4e0fe46578c950f1e144c1bb8923125a5f52243c575300e352c6a693410906171c37084fb033a121a27dc5cb152a497cc2b4487ae26396a242d7dd0aea12141fc8caf197232ec3c786992f9e0e5c6e644858aea31f44f18d551aae601c6a58d4d0d32144c2e593411b9a1ebc242848705fe097412b8303125a24cc49588d9120a1fd4465859731f21d0c2b086f309f64a1a8e3ce172582342c8e381ad2bbe15d4b3383f9195e32e464a8cbb0f1e144c31383770d32582ab33c1ad2bbe35546ab98071a96189c34c85130f5e543e496892306ea62da960cd0b05be4b02a4ac7a72bbe21f43ee81a53071471e72d8771316d39ce3c791c89ca70fe466a4e179a1641ca6e6c7af1b8b471caba4d0b8f0e396c16f838331e63734a878e731ca65f74be18dc507ea52546848d0b0c4e1a649728e172391394e7378e531ce2599c3c785132f931a643d797b3925a557e47888c12aea385c29b4e739b9a0b7c739550fb0d637363c38dcd1cb71b848e54e41a39e375e91388cb1255373672098f305be5f74b45819d1b9937561fa8cf29b9f1e740b598da9b9b0e0c72d97b31bae37346ea989907ea326a6e6cdcf3132373272dd50f0f2215d4be787b3026e24b41d288f104aa396c2ba83f5198662646624e5b8aea5f24c4c8e592abe396abe4ce632abe3992a87d85b2a1e5f2428a857707ea5f6c67988db0f3a05ac2e588cf0ac1616e7338b651cba172c28a85772ef71e74bbd4dd79bae609e1fa8ca6af9f15d43d9892d1182535429b851530b55f261fa8b28af435354ab68f34a5db23c446c98270d324724aba87631e024bb47794e41b1e60b7cbee8e412d15597677b8f0517125974c6e4e41833a3904a8a97892f4215ec8e7893511d60fd4c598cd6af6715d42bb8b4eaf43372c1fa8c98af1b0fd4592578996aa0fd458d46a18f421a82bbdc16b2aad5c26bdb80e8aaaf5e242cb4dbb89ce17b254ec5c5035a148c1f585b128e263da16fca9d05be27f468295871b76555aac3c3f91b3d555e16f89fd153a538e68283f51cd53486ac38916953b0b7c54e8d091a420fe46d14d218706348454e82df30d14c4e1fc8da49cbf0e24b8496a09b8b0fd467b4b5b99d20fe46c24a9d953a2d6cbe4969d05be171ca608e5f2626189cbbd8dc5190e36146d2978d0bae1bbc17f94e32aad37161fc8ce9193e3714685578d9b0a36942eb9557128623c4b8c96c71b415deebbd8d90a627343c1fc8da89cbf36ec5ad47d78f2a14642eb92df0fad2d6e16f8b5b196537163ca85190bae37125adc38331c6171ca60838313ca4c4c54e82df16b65e74b458e5f033a343c67b8cd9193e33a468586ef2eaa14542eb92de9cbf0b7c54e9313070627942e394c107ea2d6e73a8e5f1ca6390c5ad8e710a2a1e542eb86ef0fa6250c46088d92ad2165cbc5c137033a5e82989d8cd26255bc61f087c0aab3358ca4ec3f9198d32ce659949caaaf34e46d498491b49538e93798f8a92b2d6c1fa8b209ec35c647b0518f86ee1e74481511b89b622bc2444dc586ee463a6c9d4951b252cae3be98b6964f34641fc8db291a353b40bd839107d50b7e54e94e31b8a633c2f582df164e56f42e685c729825a74b7888d107f233bc651978d164923462e697cf1b7a362469f980116762344467857102d6252447491150c02180c3e987370402446c3dd8424964f2a74a718dc5319e17ac16f8b2b2d3a5bc4593518faaae6122593c5c72982))))) (q (q (q (ReplayFast.packedGroup 6 0x5c322ecc15107460f742ec49cb84da09ecc3045d982a20e8c1d283eb033a17644f185c513ca0b7c1e989ca940b15bcc4c49cb940a09ec1368a393132272c2cc4a0584f609b451c8a053132288c2cc4a398ace15bc2bd854912be46b2502c7910f660fd449688d925de28f42cc49f98f1e1e446ff49e38bb205441f581ad0746235c1e98151074a0fac0d685c513ca0b7c136827b13c61e444fc8ac10b3127e60a887b3125a23c41d282550b8a1924224854d0a4a61824f1ca270b31235e2b7857b171917660a883a307ba1762379cdd51cb917660a883a50b8a279416f85d913b216622ecc151074a0b7c2e289e50b320fd4528459984f609b48d6858b0a91147e136827b007512162ba98b730ea1e2c46b869907ba0fac1d181c728ee3aea226d8b730ea6172108c161040e62dc10888dd089a3c045498a97170a37dc2e6857b239e24b44958935125e23648dd88eb0b32494c88286030c02102420584d501fa5a2c40b819d115a165c28f848a889b0844c5b820702c211342ec857b0909176646e8b7d168a173490683dd04aa0fac1d19575038e23bca3b91bb30922e1a242c78b11ad113646e878b0d3248341ee825507d60e8c0ce81c728ee37e45c391cf25da24b2121c3eb038e0e8a108d511316e081c0b0821104861e2c2268dcd04aa33e2226c78b0d2a11341fa8cd72e222c6a226ce470f521132108c211048715ecbc442118c4e1e2cc2f85cd048608443d794452fde46cc4968935090623c447586450c02171c370925e848732b464c8a0528210846c2f89e30b9a1a643c583f513f228ec51c8b55125624d48dd88eb24a6176430186010812102c1084161840e2e8c24282430de62edc52795df034a0674a6f92210aea5f846548d030a2a5c74adb8cf502c21e24c6d4ca9949e577c0d2819d29be48842ba97e107f2367428a971d2b6e5ff46c781610f12555a527d5bd0aea189c5278bbb9a0614544724bb78de62e8c12195bd174663d428881ad2bbe081c2ba862711ca293e1fc8d6e91cb324c29a8ca88de72e8c1218485040e62dc46e86f31ece38945db88c7949e4b92379c8dd0aea189c379910f1c261e443af91c88de723742ba86990de614541ee83eb074604dc0e3853728ee231c714989117751bce34c87871cb63daa121c485040e2e8c37982431b011bce79388dd171637f42bd87910de6235e6e6875f84aa4832379c6991e560f741f583a3038e51da242cba330c5081e16f89fd040e345c24283831b6112164fe82df040e3c6468b8f7117463e1c2428e7d0de63d646d885cd1efe23745d88e190aee235c45f88e52ada180c09b8201074a0fac0ce955d11be2524a2a9849048e3e0c17a835d084d1bce10382df13fa345cc798db0890b0fd468b420785be1bcc686820709091bce10382df0de62e8c6828d2d192234943138e610efa1dc41c48ca731ea340428a8e1511b6241c4a2875f1cb634a2730c2df1a5a62dc68083eb033a557446d88c330862ca270ac3770f2e240a682c20707f20b7c6b64b4f97461c063be98f4840f081c16f8ec8840f081c38088dd87065f8470a47018de6081cc79838317460b7c77487011eca2ed446b88bf169d235e46b98728e030b7c5d186f3040e3ba41c187870e0217341f5819d2aba236c46f88c3129223745a7d56d149f04dc37f48dd969e612472d8bb88e030b7c5d186f3040e63cc77483831c221bfc5cf81372f423cd445f85d10a26560237fc3dd0745081e379838313ca0b7c5d182071a5a32f45948577042663cc68085cd0c06239c2e388c111b255b4bc5955c840f0b7cc7995192a4e0fd416f8a53149e399c5b285cd0aee5a2ca2a819d05ba557446e88d91202239cc7c86030c021bbc38086ff040e0846108931a99f30f4c90046f385be338c3798cf905be3c3c5d18f2d07065f84c798f051a0a37ec70ad4df07a24884c094d058b9a1e1c792862728aa0b746828dd38dde61246e7d26f0d71341672d8f2899f30b7ca8a4ba393fa006c6e78cf91a0a3c24ac389fd0706374cbe381ad034a51545d18f4b312e091c90083a507a204dcab78e149ba727f4a714cf99b9e006c4fe8dd32f8e06740d681a51cc23bf4bee85752a1e33e46508791288e33aaa87c5752a1e3834c4c8e02aa1f1e446c994471e7f0fe46c34efd8aea0e0ca2a9897048e48041d283d1026e3bf446389350f661e3c3c88e029dfb14dca6a85151e5d39864fe801b19b639841fc8d769cc327f400d8dd32f8e06b477e81a5033a373ca2a9897048e2e04900857b07a237cc3c894471ddd374e6e7801b13fa58247308dd313fa3cfc2ba8ca1236a24b446c98f319f2543c6754e619b9e27f400d96091cc20fd4b0f4d3b87e634eab0fc3f91aa139861fa89fd1e7e0e0c2ba8dd10f2263cc730944311b60fac0ce92ef1ca95826c578e449e7f1e9c2264dcf80360b7c4fe8d171e32373c6d8c3f91b61373e4fe82df1ee25824be3819d035a0694a2a8bb11eb2625c2bb8515048e48041e88e191b9e3cfab04c9fd05be547668b83f51cf9543e1c1974d25dd525609b94d4a8ff4ba427e5473997232c464a86270a2a14d29c6c69905f54d061fa8b1ea5830fe46cd528791ae54928e3c8931011443e28a910f04aa2d6a8c7c8f52c3d443e2ba8383074a04dca8387b49f33237cab14f439cb63da2729c14d04f60e9217fd51d1a65) (q (ReplayFast.packedGroup 6 0x26de00d8b4f15a2559c1fc83f3136e2a72568c01b07062d3cab389af15392ae6313801b07120dd43be82df02c22ae46538cf31a021e742e58519124623349138b2895730b7c00d837507060e24313877d02c20fe455c4acfaf8e1f7cc4787dc9573350c6c6879d1b36172c28c8923119a489c59f4161835a5f1cc7a401b82c2006cb608ab90c4e0584c5b801b2fc22b3ca6f95df2fba0b7491081a52b6e1e243d48ad119d233dc6878d070bae1be46e787d295a30fe400d4acf8c4e0fe46748cf7193e146429a857316412ae600d816105be5bb2463c6372ce5006e0b088c70036368c684815107460fd41ee8e6e80372b640b08ab92fee231cc5b816115722b6400d8d911b0a175cb83957d1b492ae656c801b118e05443c583a50b8a2ae449687b30ace272c2a44ab9918e05441d282550b8a23c432484490a9a272e29289ca918f2b6400d878b02c22ae46d18f0b159e2e9cc5b88c71e992b3e0b0986915732ae40b08d6295732ae456c816130363a5255ccad900361e2c0b08ab9159e0f741d083a304aa0fac09b8dcd038e1a64a3b98951e192b3e56c801b316e1e2c0b083dd241a0e8c12a83eb1b9a071c34c94771e9d2ae60b098668b33175c5db401b80362b640b08ab92fee17142b3816102a2153c2248ecb154205441d28255074617140b089e505be5f74be18599058a547c5674ab980362b640b08ba31e2215e45d5401b82c2279416f8ab91b462b447ba801b0b8a355255cc62715722b640b08ca915aa1bfc6d48d852fba14641f48d3905ba2cd43c7816b0f6624b4495890511961ae4ac285608dff054437f4ad599522b640b08cb30c4e05840a883a504aa1fec34886950d322b54c374da7a35a365622b854c95ab05441d285c513ca0b7c2cc8acf959e2b52654c62715b205845d18da91a1e1e1c1fa8e75241a396c12a8f770d321fea55cc16113ca0b7c65485c5316e364455c8d5582a216641d24ca982c22e8cc5b8f5095b3058416f8ad91b4d2c7696e856095b3058416f820702a20e942e28ad913ca1662226c69912f65ee212ec56f1985058622681610ade0974242c3f9198505860b0825d090a11341fc89f319dd058612e8485089a058410885cd2e0e5f841fc8ca91aaa146458e8cf1193628f48e74d558f1634365db87b299db1e2c528975e84230fccb55416182c2189c12e8485089a08441fc8ced19ea1464472944d140933b63c2858f07d65f744f981a507d22c7464d82dd312614d48e782f50a2224b4aa889050f4a1ae467686ed2afa33c264acd0d0a3214d41f98c949a1b0fcc6574d058dde4e3212ec25d04220b7cbf8425d890a1134108825d171931c628a8bb7925a2364ba68596971b36243c787b31b12163c496892b11b2232c977944d3001254e496892b126a230446588eb12a5097612e8485089a084464189f38f1e27ca12ecbb7171a1214226821104ba1734b8397e1195217343c58c7114a23502638c5cd2afa2cc66c58b3d0a32390212ec485089a084412e95df033a5f745028d8e84bb12142268211300e097469a89f398e20faa12ec211089a601c5db84851a0a0decabe825c86f7363c5a0976d0a32375a12ec211089a1214313858f07d606740d2944707d227cc4fb8b311b16624c8e7869905ea24b43fd944b046e0dec12e85209a0b163c2e485cb2ffa2cc48e787e107d224b43758cfb85ba2414c7c4bb7971a5f845db8ca9a9be48841eb981298e30674a234bb7974612142c785eb089a05842e6970704220b7c2c388d1222a3fe45db8e5b1a812ede7fc8e5b2dee362a5cec56f300524fe3c5893e971b121422682113006293e1f5819d1409235e6418c7b0b9614648da892b1196489c58a47fba31e191a242c485089a084416f87fb316e293c46b8a970ade5d8a560c3d72ca52a5eae3878b07f24d54b838cff14a31ecc51ec36d126a23ac4fcd6d70c05235ec5b844d11ae0b7c108844d090a1fecc5b8a4f2eea0b7c108844d090a1fecc5b8a4f07d65f740d283e913f2624c17a95c705ba17143c2862707f2327429a87b30a2224b4aa889050f4a63e467d86ed154228f467f4a4fafc260346cb8a4f1b3a5ff454b8a511a6d2a5ebfe8d9d1b2e2a5cbdc957d1b312a5e4a2892f239e2cca527cd970c4e17141f597dd07d234dc16e91b5125a23c448298f90dd61f743ba87a51b2a1a5437686451b3228f6224836d0a9a071c21347fb889a0844bf08ba302c262dc2f587fb152e537caef9221034a56dc3d495c7147a0fe49aa8a4f19f52a5eae38a3d0c4e0fe4549ccd7193a339c28985348ff728f4bf097fd1b2e1fec528d4df2bbe48840d295b70f523654527c6f90d2a49823fdcd97147a1e2c69b83eb29da1feca9a98491b320fa49108e5b1fce0ebc7eb4a3d8ade15d47754a398ade15d466a4a0da9ee5c8cbf149e3ab2624aa242c485042262dc2ecd34118e1121610898b72e811136226858f05be0844bf085d92fba537caef9221033a0694adb87a9090a17344f18a0d11be6072506c94907f234949228d1e93c717346df8d8d1b723a0497745d9889a0b7c10883eb033a17640ce8d550b1e146450645d99a863634bc78b3e890b5de46e3444d85be0844c5b92c11a0108462ec820702c208443c58575089a61d4c5b88dd090a2e7470791cf125a230490683dd04aa0fac1d181c7026e51dc29b8f630ec6) (ReplayFast.packedGroup 6 0x6c11385c117363c946928f471f2a3d942eb83f91b7e23745cfcbb5119a388a5cdcc911dd22e7c56c8eaf0f2a2ee45cd86ef1a520fe46e14bb98bae1e5400d82270b8223746548b9b0dde2ee44668e2699533ca45c48dfb0dde05ac58e4b9fb16e34047b486ef258262dc7828f350a26006c11385c111ba2e7c708816b163a17242c4861a963b1e5458e87d2919b144c3ce816b2ef615840ce88cd03aa2304ac74c91aa52324437093ad30653246a8d98b72a2e54b437786f30f2a2e6a5cec7950f2e382259ac3df08491f5e3cb85d70a3205ac58e98488f7f22b445a42fbafc20bec3eb969d166a06743df8ee3173a14547558de519522dca5cecef31bee32445c247bf80360bec3eb85c129821efa5c6c5f50a06188259ac01b044e1704b4598a68f7f2e743df87890f422cd4756973517352cd63778b9b19861ad475447bf971a1454b4e801b07d606743df8b351d5a379c5ba8ca98bae5dea59ac6ef166a330c64fc3f91abd2e36b4e83eb033a2e3477a8df9170e32462eb8bbb8a325dea5cecb9d0f423b9c66986b51db92e7600d87bf2eed1f5e3eb986519991f5e00d85c129820bec5ce83eb033a54cc5d18cf119761f5c201979d19492e8e1fa8e38973b0fac0ce98630dde2cd471683f519852e6e2eb8b350fa606744a18cfb07dd2e363778e91166b1e542eb851925be1f4a17dc01b0b82530459a98b705f61e8475c8ebb198a1ad475b42fb80360becae387bf844e0f7c1d0842905821efa5a7c0d50be90bee6628ebb0d6a3d8437798eb05f52cd6c5b985c96630fd46624b278f021e7c3804b21a4ea5b1a57ac1a507d52bb62e088f705be5bca574c5070d8e178c07480a92b752b4638d87dc8fb7178c3f046c78b8251943ed452d80362794363852d15a2089cbe38427034a0fa419b82f500562b5616f96a90bc61762568c79f2e7d23de1f4833f0fc114b6c5b801b2fc2279429686c715a25cfa37fc5152b051b1ec5b801b2fc2279437f88f715d22b54296c2272f8e1f7c21381a507d21f742f19221066e1b1c17a802b0072091cc1082df0a5a127c05487010f8e47da574c76b0f3e1e9472d8dbf192236e435a8dc295ab1bfc47b8d5915a362dc00d97e113ca1e044a948f7803623dc4ecc22707ba109247bc7871cb62b543cf87a515b223dc57689d915ea1ad457448f787d606940ce87a50f3e006c3c38e5b13ca2b446718d251a52347c31386930dda23dcadf8449090613ec1f482dd067e63e43f08f9912152b6628a85191ded2b463d2879f0f0e396c1fa8ad11d152b5600d878713ca5f84c5b895295a33a1c35a8e828d631ac4567c9bd15730fd451946ffb16e006cbf089e50dfe366c3c0879f12a51bfec5b801b2fc227943c386ff12a70fac0168701af7a1f7237fc79f0f4a3d947a18d011ebe1ad634986ed05f51ac63c3877f034a62dc4f2801b31a2534416f8787029a071cad385e32e6e4ed427d402d834a1dd4296802d264e110c27d862baf8a0fa227dc5c105be130c0e480a92b4e178c07442df8a12140c07442078efa63b20b0c5c50a91006e00d89fd1d8227f400d81611a26081c00d89fd02c20b7c68983830dfe54ea16fc9fd05be006c0b08f7f17463e0478a8d1309f627f400d81611a2663cc10344fb9eaa61d4103c3f91b5905864fe84fb07061ddc1ba877d040e006c0b08acf2ec2364c593862b0f165d2c3d98519125a24ac46c8905124646ec8d486b50d623d5a27dc4fb13fa62dc103801b0e0215bc31547019b2627cc315cf3f19d513ee27d86ff17465f8427d8207003627f4c5b862b11ba537c9108b272e96577c0d295b70f5206746c98701140a0fe467547019aee61646d5462b803627f4c5b8207174629443158b272e96364c380878b1aee361c2898d0c8e031e2c1fc87b319b633ac2898bb68c572e8cc5b85eb13fa006c1038a5105be1c042c388d112a65d2c88a8ab924862514497862b239e61d45c04ab9875e5154910916492a71e447a08f1b1eb62ecc2e5851912a646e227dc01b13fa5b1427d4a9782a2620227dd8b7040e006c4fe83eb033a13ea528cf930ade3bba380cdf31c1a61d470d462b9c1a473c5cd44fbb1ae2814c6a420793fa006c16f8d17040e36c21bdd8ed0a99081e00d82df13fa0e0c10381510746345c1fa83dd1cf9006e00d838306f613ecb608da289f70deca4e84fa8b23189c29a86992e0e164431544fb94a21c0416f837b00360e0c27d470186f6006c1c18771190e36a46828e5b26250dee16f837b0e025d94770470186f65e1c1bd801b07060b7c6df870107062e346cb470180361c04528c01b0eee2b3c0d697c6947b0fe458c45d986d603a21bdcab900360e241c187770efa17640b08acf06f629441fc8a9704ba189c54e85cd2e0e28f4abe8ca4947b17343c585350f66146451e8cf0953b33d428c88e4952f339c681856f152d29461bd801b0eee17643be8161159e2ae4313838907060fe451c8a9311ae1734b838cec91af2eec672437b80360e0c3be85d902c21ddc56797fd07122ae4c0382df153a5fc41bd970714a2235a54ed7fd300e60346ce970714a236624dbc5152ef9235e5988d4086f70dec6a245d991ae26dc55c862700360e241c185d891af006c1c18389157226dc46b98070c4e0dd49a08b9d30061464bbe45d98bb20fe412e8c9491af3214641856f11ad))) (q (ReplayFast.packedGroup 6 0x2ede00d81d50a8626dc01389e9300e5dbc31389e50b821ebc496890507d6071c0e588f70c1a0fa42618b8d85ba335a013c1d50f0a396c01348ff835a16c2013c9b7004e60ca243c5c1171a121a128c1c707d5009e5db802703aa1e1400d85c1272e09443be838f072215242a3947108ae550c25a824b0c3218845cd81c70b6217d2128cbb72b5a09423cdc4b50c41094600d81d50b824e5c5db802707d6121c2e481ad034a26dc2fa80e70a0613d4278862107d2071c16e922105ea5a1c2a782510a221124bd897710d221e6c6468ee31c3a250c4788d1a8f3756a468588ef11fe1e6cb9383f931f51e6e6db879a99db1704011802508be02bc17a941d01ce4b0cc6f4ce586e60b42670c33705a1335e24186bc99671ab416a4cb18efa559cc7b85b0941b27945064c998b82150c0e381cb2b4e4a2c2614027976e006c2e081d50f0a1f34525877d0a92151ca388457096a009c0e386209497006c2e089e515ea0fa44ec82ef067e1f743ba854728e2115cbfd49d993b23262243c5c1090e071c30d49d594960fd44ea4c998b820b7c112c6190c42178c1124bb9886a11f25dbc9b703aa006c2c09832973b2d64c7c848305ba5ccc2614b598c4e1ada1bdc77d2fae0dea380c3e924420facc5b801b0b821e140a7853f0a86072c38084c323c6127c01c82f505120cdc1694ad585b24e0416948f795ea23dc16f95a6936f07541c1815107460f744db4aab8f0a396a4dbc1d5070605441d297e113ca006c2e08e53159e26da4e5c38302a20e9400d89cb2d0d270e1c18151074a0e8cbf089e50036270cb43852507c229d428f49c3870605441d297e113ca006c2e085811ca629d44dbc26d1b4e147a243c54f096a18620eac1d5090e235ebc38d688ed3006c11384272f8e06941f4833705ea00acab98ad4890f13ec24345e18bae1da20eac5e10ee2396c00d85c1090e17843b887cd07120e0c3bb83750efa189c11381d5173e2aac4e18b5911ae254c3c589b696b3089c37f83f90a2a189c6b7878b2ef92aae31384270fba0d0c37582fb125a24cc3fa8c771556248c5ac8f030a323bd25acc5150a263cca2f0c01b090e089c93685e09683089c93649d980560bd22f0c4870bc262dc313801b044e07544ec981113862ba44a9851518fe14d464b4ae987f235bc6828d6a8dff0fe46cc86ff1b39270e3138ae919ae33844e18c811932164446b4b1f844e56e2574c3f916b235f24ecc01b090e55cc11381d515ea5f741f4842705ba488419b82f505f60944123892d120a63e437587e10bc60dacc1049c587ba51da2f0c5e1090d254e67f8d030dff1a64b5c89c48bc3006c11397f3241913ee4ec801a890f13ec1c198c109f61dc472d86ff09f60e241c1837503aa254c2f083f30c4e0fd46428c7b0a2a1e4424345e189f607543d685e095a335146c78b41152705ac88349538dfe13ec1c4838306ea07543d685e112a526be6ab97071ab5254e5748b1f0a2a0fe43138d571a5e1a643c8960a8dff2ee427dc6ff09f607544d789531526006c65698b73176170428397270f161ecc3708515125a2edc46085c92ca20194c384a9387ea254e65584fb195a254a4d7c4fb195a41ca37fc4fb03aa32b437f98c1196232b457a98b713ca189c5688a9307ea32544d7801a9527189c1fa8a9319092b4665898b715a22ba6a398c7c95a32bd4c5b89e500360fe44d7c9af15a11bfe27d8cad173a62dc27d81d5195a189c5748cd70dfe3202658c7a72f352ba627d8cad1c2d2b4672d86e10ed62b445744cad8f0e396a5cecf7b1af52d666828d8089f713ecc5c8b588dff1bfc29a97dd19312d6627d98be92a70fe46a346b599fa2d6227dc1d5316e13ec35a895295db147c1d04ad99cd2398c73286ef0d3256944968cfb07d1254e56c8953199e0fd456c495395da1a641fa89530a2a5f243c58cd292a7254c6814ad99c7238dc56c8cbf19621e2c28a97c895b3341471e46b58d6a2b64576c3f519992b6671b86b5afba13ec35a8ccf192e1e44be4851519891ad6bee84fb17460fd435a97d32f911ad628a85131ca113eea8884fb0d692716377950b2b491ad635a8ce1195a339434c89538dde498c20b97ac8d6b0fd47258d051c9d13ee3c384fb0d691da628c92248d6b5f7400d89e50f5a335c64c8791236a2c6c49588cb1932271457a86ff19aa05ac2b085c915d913ee3b486b509f61e941fa8e468ed30fd472544fb80362794bf0895285f71ecc3da878f0f221a6470341d585f632cc1c483830eee1dc41ba877d0036170467682270f9a35b4b4d84fb173e4be400d82270b82189c7748b9d29ce2b643f88769117e237c29b81372cb2075425d819d2ac65aa25cfc1ad31e216c227dc01b2ae6089c2e08c912f8e1f7c2f284270fba1724375833b09f63d1c5cf8f6489f7067431394e715b256fc2cb848311b6230c27d965099db0e0cc1945e187120e0c1c8877d003617040da81ad28fa16c42f08097092e05fc91680df2fb20f94c53803d015e183c3089099230a441c89196cd19d34d4c9e74ce7803e056cbeb4cb3803632cc11398ee99670e0cc614ca987f26012648c5df28f92ee61c19072976b33441fc8d6c91bb0b74685452d91e25d1227dc44914ea13ea17dc52d0036170417d8c91044e62dc46e85070c3a2e6c2fa84f50036141c84f4b9b834a60a246ecc91316e) (q (ReplayFast.packedGroup 6 0x151a10fc1d5195100b6016801b004e159c2e089bd0d623304525877d0a8e2704103402d83aa60cc0138567005a087ca8885d916e5087e00d8a6f0b82292c3be854713aa081a016c0270ace006c0ea85c1272e189c10f8d71005a1df41ba98ab19220fe46b0851505de186c31085c90976075c0ce859711b6240c698879d1abd0bbe28a86272c261a442e0923907da27bc375819d0392172486895bf0b2e120c46d84c311e60bba1c7c3f913d1087e2b3801b0b82292c3be838f28e2151c1fc845713d227b4bf1402d8f0200b459341d5804e270c0ea85670b22006c10f850307061704c7983eb0c3606942fa4591870609441d183e105f63a7c2c88b768d632c642b68cc28bb315b475545918ada0eb61fa8e2c86ff0fd44de41d5804e159c0ea879f2de107564e181d5004d087e00d85c10c420e0c00d85c1043e09441f583a5035a0dec07385f50c310deea28945483ab075417dcce319e615b459441d59386009c0908787070600b43cf86b107d50486a8986f30ada0fd45b2402db16e5f844f2801b005a0faa013c01b004e089cadc801b0b82075401382270f0a1f341bd8e5b05f626dc1bf8121075a571c71297850f5e24ac4658d2707f2328c67785e116490eb631383ad0f161c048e4825b12a62b6431385350a3233c44e48590875b5dd41fc8a9c8243006c646812086ff396c00d976f300e0dfc3d7892b11960eb4c038d3f2b8e370459d85e11b110eb611383ad12a6324c6478ad119050eb6bb798070f5e24ac46582270dfe35bc6828d8b167a17846a0437f803627a4090c1210eee17621bdc523173d0bee0ea802705f6006c11395b900360dfc2c087851cb6170453a87d70eee0dec2ec92f9075a539a2ecc01b2ae6089cbe387df0fba069421385e3067617623ebc01b06fe160453a98b702424be42c094e70b021e1472d83ad87f233cc6968d29194e1f5c59442fb83aa009c4db82fb06ff006c2e087850f9a089c31084b509762e6c2a381d70efa148c525848685f7006c2c08d6c824355cc1138af511ee109c1f485e306d64a62013c9b703aa006c2e080270f5a04843be838f07120bec2a48547029e0f94144837f2292096c1d689bd040d0eb61f989ba86ff26dc090838f03aa006c2e0877d05f615240a78289004e1eb41c483e50a8e45241bf89e9040d0dfe04a8091136645ac180909885f707543c28e5b004e006c0ea812107120bec64685c106f630241f9837f2eb50bee17d81d50242009c4db801b2ede0e24b6a892b237624b44f483750b820dec6b498070c4e248c4d783ad0a32362c6c7984f1a690eb66cc8d9d309e34da1bdc77d28e206b465842fb83aa006c09083890eee009c4db85c1075a32341bd87df0fba150c30686eb155624b417d4aab803617044828b9d18110eb600d83890eee17044f498072ede0dec3d787df0fba150c496860d0dd624145ce8d6886ff189c1fc8c9482430754555812085df1124ad44121804e26dc0ea82ef075a0484c60801b0b820dfc3da4121804e048434c98e691cb1e2c3c78f48875b048401387010036075401382ef02420eb4c5b89b70b82630431387b50ff624b412d88f12b5211242a385110a6a239464e8ad999363294568c5d72e0d1c061fc8a0c875b0bbc52581d482430bbc01389b703aa048452598c100361704bfa86992e060dfe49688f12b52112464c8546824326dcc60862705de279401387ad136e075400d85c12ede27a452596d5125a23c448295a90892151c2a78511029e601c1f288d1235a248c5689107231608dc09094e90d5a0a748ad83ad052a0dfc43042ef804e26dc177870131825f74c5b83f30c4e2b645d187b50ff624ac12d91bb197e32ec66b8cae97471a6471c4701936e6304177802703aa006cc5b8701136e17043138ba3176e0bec3fd892d1256096c47891bb2b5211242a685110a6a23946528c9d1936335e2eb97b8976f009c5d1801b004e075438085c1176e0bea5d1c69917462832177c70103aa009c4db82ef31825dbcbee9703125a23c400d85c12b5211242a68c998eea5e6a4d7cd4d135e352c2eb8d5a85df26dcc60802703aa26dc380801b0b825dbcc0387af125a23c4ad484490a9a62dc1f581a505de33b41f442ef87d60694292801b2ede601c3d7892d11e256a4224957504aa189c48289e90f5a0f944f285c1235a0fa4c1282dd05de1af416f8483098602a40428ce4976f24b447895a9089215343ba890507d21f7416e86eb31f1283634c8cce8e0326dcc6086271932009c3d681d50e0214fc0a78785141a1fec12a825b137a14fc0a78785176d283634c953914e2283264cc02703aa1c04bee98b70a7e053c4db87852ede5c0c49591bb193229bc6de8d971b12370450685d72e8636d264cc02703aa26dcbb787ad0e025f74b81892d11e255d412a853f029e1e144f48bb7941a1ab400d97dd316e053c4f283eb034a3264284850305be47c414f82d525320fa2380c9b73182009c3d689b703aa006c1f298b7029e04dc4f2870107d6069464c850923e22edc64682fb05be24b443d8cd704aa0fa49108ce099af0e643b083771bcd2ede38083eb004e1eb44db83e52ede601c4f48dcd04aa0754c5b814f0036069464c85090a0647c41f4922125320b42380c01b03aa009c3d689b707ca27945db8c8d07d6071c47b85e30c1a1c02646c3f91379) (ReplayFast.packedGroup 6 0x257c54f965b14fe17143e6903b0fc119862e5816b12c1173e3ba947c8ac7158c47b85c913d21dd42e7456394c2174447b85c913d21dd4a3e83fb135510ce21985628b9f51f4b0b45639b0a2982219ca5d0f4e1e942e489e914c236243c4856f0b96173c3308a2b157e0ddcb0c87f9125621fc1db84330a26366c54844338662232c2b182410fe210cc9f9466194c236242b789e90f1236743d9892b10fe232c2b18da306ee0edc33085349b471e9c50e497f87f625fa6ceca610b9636242b785c90f5a01d403885592222297c2c38d9b8ed61dd42db8d998b561f346cbc6e11f95364e0c386029b1f198cb7749e3927e0ebc4f1961891ef298447b85d10b9a2a7a6c6c9730ba2257a6c4ca6114ea181c3cf8d8594ba174453c4d7b8aea483a6b8d5090f61356e0219549275d356607c80fd03311f9e3f3807c9aaf541c3d74d5591e22414a6b8d4bb1f2095416e83189a871b8c1b387549a7f01d403980710f522e643bd83ce9a6f0d0c2114d359a5a0bb4a294d2d8dba516a47cc79311f134a619494ee9a0b060468246b181661ac247fc5bb11fd269637489a49a4f1b94a494d1f81e2588a68dc6db2b41345e077942a84e71b9c1394d0f8b6e530a686c1232d91342e076963e9a1301a494a44c583c65082261c4c50f96130a683c663255e5762682c1e115d1340e430880300f6001c1494d01830e579c9018915002e0014a0c4cff80aa49221b2c49100350d5e1b2835701d133f621383652f8d33ee2c48ff099ef1e3c2b987ae99eb1e9439387dc99e7179430e4cf182224b3a676c2752401339e3ee833f0c560fb409881b299cb095432549278dbe249a671c71928c533862118cd78676550265dc229084d32c679c8e9a995f43248198183220d32a606980d50e5d329e07180e50e5d32963c18490993b024404b84c89933024c04b85b0992b0f2415583ce99230fcc4f44c7d8eea1ddc09a4c7b8dbe1184c1a4c098f06396a5dbc62d17471ea415197a8974318c422d864e973f1b7c2319834973b1dec3b983c8973720f43ff467f8cfe1dfa5ccc7a90d1526be23189ae84e718cc1398650972f076c0eb812529fd2e56030815a8c335a1430c4b8f93921d5a5b2d0b1203657fc8054b27812e2c9a5abc1a9028e07625a7cb4f22d242541809144969f2d3c17c8305211d2d3e84282fd22852cee2f985ae9653012cb664b27886e00ea592cad9216a40340c390a695d304640b84add86ce0c7a56ccad9202a06348724ad98302060c80e4ad181a22d3a555c797292d2a7689e9193083245da54bd17923121f448c641a7834e16b2525c7a913861dfa51cd7e52fbd2836097877e93db19443bd86310c660e944ecc1470075275651c8cc693970e141c3803a935f116c4d749c38716270a4e4c0d301aa1cca4e1c38d0075270680c855d207d26ee4dd8b670af63a524ddc5790aea2db24dbc3f31add26ce3c5964e935f05444a94819ae4a20624bdc5cb1df1254eacf83a5070a00ea47bcadd1596172c55a41498b8a46b401d81490a9123ce2e485d891bb02ccabf48d79c7638ac2ba8e3090333bb42eb8efa8fe763f45cc85d7171d1f5e7cf98a48f372e842e58b968ed301b440c47018f461bca37fc5c1272d1bce1c683c68d63171ca0940a7814e075a30cc78d1e8917664bd91048b231e0c36e91ca8a071e0caf944ab834a0fb2248c5c10f9907560538365063504860908ea0839338ac2b58e2b0af22d5a090ceb10ada2de2016c0270ace00b400d85c1044e186c5cd86210a0614242838121003655cc1138769084e10943bb877b26621f7419d872d123e0b2c34541218bea06b4c5b81d70ee202bc25d95cc805b009c2b3801b0b8200b41c4960d02421b84283862103921862090c0270ace00b40ea81210956124446b80271dc61e2c1c48567003617040a883a50a9e0954224951f1dbd12ae0138567005a0484b0681d50922105c5748cd3199e330c66285d7089912460138567005a1244ad6983289230484016841787122a5a17dc417237d0486013802d02426304013802d0242159c0ea82fb043e12442b583f91b1e34146c544918922189c34c8d051b023be412d8e7285f7009c01681213066159cad641218ace0754090821f040e0bec2b58579172e34145ca42fb85f63414248cef50ae62e1a17dcb8b0ae63be2090c56729d60bec2b394eb02410eb674f8b770ada3aba0eac38913ca006ca6f95d115ea0cfc4ec402d804e159c00d85c1005a1b842838e5b0c4218643b898b703930fac0e484c7286612448fe402d804e159c00d802d075a07544e584ab19a633343c58a0d0ace170431385d90f62512c49584490a8e14443f8859106ee326a255c0270ace00b40ea89cb0955176663e8c8f18f6100c34c982e8b2f0fe46b541d583aa00b410f802683ab00b40ea8026875b0eb42558cc30b2315cc58c44ab993e15cc1fc8b2e890f00bc67343ad8ace0e0c52582ef83aa087e660856b1985081e74d856b1d5507560ea856b07590756748857316cd00b60ea9833005a009c2b3801b0b824e5c10f84ab05de081c66642ef8b821dd43bb85490a8e09443cd4207803617042b387bd137a334c177877d28e2151c22b9815040d0bbe348801b0b824e5c17783eb034a121c128854f0d4a11241f487f311b912ae10f81d5004e1ac46e242ef8036170429188ff0956)))) (q (q (ReplayFast.packedGroup 6 0x170c2a74e238d56533a70ec72f27561cc270dd061215606e485a4d719ae21d0a70cc85910210e7e1cf84289c2f00fc9504e15a1c6064c0c391069c27384c0c9818721fd384e8088189205d38462de93fc9c1f047c0b84e0d823e0682704c84f117a13f26acc64d1ab1381e985834a9bf70c9c9414df98862135c2374dd783fa05f26eac08d011641c2434c23b05f221a2172d057208e413c17290509b9f0784975816e9b8f060482a4dc5811a0c8c17c92689b870c8c1a84dc1913a204a62dcc5b1616084c6084dbf985a30842e68c1e9b7b03f49ce4db9821208ca6dbc17d02f603446dac02123e1238e32e95db10ca238c34d4db1a87611bc6d6c013003224f255ac6df15691e7636c879c9b4f18b4b7e470989c21c226d1c06900d60eda6cec08505a1366e37183189b33126ca1a4d9391825a7a6c7d4552532108a6c4c78d26f91cae1a0872a9b0b133c27f4d5980c60a226a5c151249d34de0a894ae9a0f1b6c9cb4a898dea2a225cdc10904592bee69b97ac959707c4269941e8e1f473438786cc957f23f44a34ab586da1a9c3aa4ab1893a16aa553c1f1081228b254fc3dd19d92a462e1948e95135b1c541c8f114ff2464acb4a5f87da109c0f98cf0949f551495e96c685a75c641f186a9283646ac1694a2f87a24faa516c0ff09a649a2480c62711ea24046a58646944f1bbc21383432f59288e1b384268d6f5d1c35b4a2180c62c9a50bc593223d27e6192968e8a7323c4460864b072e14e2178c2f105ce006a4fac1f30126044494d49f380ce4c524f1c041023606dc07a89df83422e6c03d49ab83de1554574498f89ba4f024b7c095067a03a24b2c4d7086211b24afc11b03be0682410c041104125560f793948ff31b247fb479d8c5e1b3a2e7c70d0ea914762db967484830e5cb63416594ba09040b287f90b9e27a41bb89550f3a09040b28a6101c20374039807100de257c53a894b12b246e40b5892d125624d47ea901521ea21ec46088cb106e57a43ef8a590b9217b4a578561230e04dc28e851b22260e646ac8d5a92c3456c1d7917892bf15bc4c749558482162c0b287f98c0e17243ef45cf8b9e257c2e4860701ba03842f68a6112c2277c4aa8a2d237224b446095e914421e142db87f90f9925861eb95ea92bf09040b287de8b9f09042e795f1142d173e12083f32be2277a120c2410b9e210e3d6858a8cc318d469645cf94ea16865308d850c0d090607080dd0be60594530807100de198412085a10b9e210c4b788f79b1a181a421c571195d173e3e08ab08b4301c403785a112be15ec65745a180e201bc2b78caf1b1a4622120c66101c203742f98a6100ea01cc0388a7912c21e2c2e7924b125646ec42185d125aa405c8ce9165222a42a42d083310ab6363c08c81ed030605bc120939a9087258453c85cf249624b4460866101c203742f980cf00e201bc4fa896511ee52bc53f895f164a04f41168537036a1444421496580ea01cc038806f233a459488a904121ae26cc49f8d8f09be11cc08c81ed0306229490181708b9f173c4b0ca6114f225842e8860714e925864b08a610cc22ac430388f7295e29fc2bb896492c329e433080e101ba17cc038806f12c227d4558860711ee52bc53f895f027a429c59280dd019e01cc4af8233027a0f64867964321792586530807500e217443039017222a42a40c1896e8cc3038406e85f3005200743308ab512c226ac4b9815513c62bec30396a711ed278e55a80e101ba17cc53080712c3224d4b5388eb11ee405c6c99114935729842b8897292c300a400e815a8cc300a400e815b14ba26ac47b80e101ba17cc33080e101ba17cc80b860714c2033c038896112de15c488a816b030e28b497f913c92c301d403891092312155c8c046618f2a29842b7807322ca01c488a8075233a156c4f1901713e6061c07a81e112c215bc3ca893f066219824f9ca610ade1e5490749ab81c203742f9852300520074a3e8154931f15c44b7497f8eee62da421d47d131d19863d9893511d624ac465892d11b2146450291a90c02158404584cf2549059664881648ac7046428e8560851f0a3c333416582ca28ca219c4df0472341a0b2ca611b1210cc2b1866102ca2ad456589730a3246e4502892b033a232c91395df145d05964bf866101c203742b185f3086629846c487ad02ca162c4d54165882a1e244f991b9127e26cc49583351196297c2f091b9126a23ac92b892b11961464502856102ca210a4f9c777149e25824dac4830d9926ae03a807322ca46746c78aa70f52288c2d0893e92ff173c6c4466181c203742b185f313d21dd4a3e91348b4301cc0389165075e44522b1c76b0eee038406e85630bda19841f585a10f9919862b187891b1227a42e787b3126a23ac21980dd01c217b4330897f0dba0fe4b08497f94c21ddc06f802b07d20bd418589f88ff31ba41fc89b48cc31ddc3ba88ff0b520faa2e7ca610ade29722b1c7a5086627a46c487890ed61ddc53080dd005248dc4f7819d0fc2158c0d985cf0cc217145448a8313e629fa330c0e101be1f34360872d2c2a006a2e7c5750f6624b446088d92a4a2a7cb4f89608ac716e4330443393d229846c484330b9e158a330c76b0eea36622e7c7a70b9e585c4bf816b07f625322e7c7a70b92173c3308a230b96289a330c5c90f121e942e7876b0cc2) (q (ReplayFast.packedGroup 6 0x49d621e91d0a3cf4c9ca7c4db9a0aa0efc823469ba6ea416430781f71b7249d482d810926c6479c82f9381209a1a6c93951e7a3ce53942c55275a7665c642c552738cda419215dc239064a134403680ff09ea13bc831905d011e0aec82581e50bfa23b445984d109f90aee04784d100da0aec45392b124e24acc14881ef03d60ea4823941720910aee21882bb08de197c832513da0a603fc021807d0ffa227c26690dd20ce13d4277906320ba023c4b2855d208e5774824905703d244f2937c10907723ffc934c04324c1498e0bf9046a4a7107c82a42bb8862135c4b2846f24a6419c33182bb209d494e9299269208e07d493152698212155c2ae906120c64dd4307936323ea16142e294a4a4c704240bc95dd02fa4aa4010904907520cec19f834123a6414c82b9051209e417c07f823f24e5494e07284f520c615748238179004247ca34dc42d09a25fa492992450c86414c07f873d0d36197c827834124c611b493484ef20ba3614a3a966ea4d30424037934d01d2411c0fb96baa4c710b445088792cdd498607c807ca4bf0c9c82b469b8d3611ba929d37520b210b48338d290e6e414c15f8896a4735fa4084806f09a201b49298013003210c482e925f247213bc930865f209e0d0407481dd03ee418c82b85f923ca493a930c10900de134423985570aa6411c83181f52bba4aa466b90490682414c82b81e9209e03fcaf25253a4a6497e8338d29249d494e08484d1247211bc236865f0aae154c827904720c60d040fa84f5255148e6bf4810900de134445392b124e222dc929924520a648e49215253a56222dc26884f520c617e4921924fa0a649161649054a48703fc39e8500a47317e483181f701d20c8419f834120a2413c11f865f052548b617c834c912f196c81094f10d37225c34d4f3589da3cd2913c1f3209546768ce922581fe0ccc731520f89424162881c65d2302440a8cecfff23270b0c82a518fa0be19641929181102a13448c3d1ff20b54606001801127e945e632c81f709e201d4340904f064a5fa48bc934501d2417c0848fff22d645f604784cf102945e6340904f064a196419f871720a2023411f893d23d2417c8bbc4cf22d747fc82e4863a08e54144314d29a2d634a48b583290e7603fcb1e516b89a221dc45e927ea1bb414c19480ff1cc6413c86e90ed8556415286ed05306521cec07f904d008601f44028875069a0fd41a850a385724152336c2cf20a919a633686689cbf1e9c3ee870d1cbd41b637183631f3d406e896901b03164372834c18b0322064c8514301a0d20c0417c906ca0d341a417e90eca2d32754668516597e22e2a8a2d14522ca2f1409e8bbca2cb04e409d8c80a28b2c6c57f813f1629069e2dd81a6a287171c260513d864e27ca895c0f927123612891c5e327e144560e6910aa2271384476510f81da556a885c05902b94426030815ca2070ccc40a40db81b60c72872c1fd03f604d2871d2e909fd435e21b84648e0b0cbc38250b5835e5a2a61bc01708d92c2e5858c37027a2fa25f8d71f2dba2fc2858c2552cc9035e2f880d701d142ae3218e96a1531e54b75509f87ea0fdc5e143cd823e0f3284ac03908c942160a89084a11f0a8c16c50858b8a5f5a83dc097012a4ea2838c5130ad614da81fc6e5207d41be28a813b0a6d41061e9924e926f024404a89369c3741ec70d503f8b86117464e503b8dce5b6a06dc01f0062036a59dc0ff10d1036e1b1828881af036c06b809701262cea3aac3630ea940be36e93c4a0471ba48e550078eee1dec3425005a256061c8815003a00a408c80182f9200d408e17e8301204540ae3bb9694a04341343219058a03f22b4244501d8372085a80cc095012652b2494c929266e572a802d00520420c1481550178dca51ea808c6e50c9d3fe616a8085063d3fde2e1845d2c56349a2eed06f2b51132e26584c70892120ca5c4493892617742d54fe78dce528a7ebc095012e4ec2142c6e708c60a127eac3e70efd3e7e13a83189f33120c5ac4f938516199a7c3c7830f0e359434a8d669f0716a48fa4f8184720a52469c89f11a53dee83f801a9eef0d5cb844f758af22cba7b8c3971b11186e113861a9ed30bb4a6f4f67a8da35727b2c0ab063d3d8e26895d69ec307b45744f5f81f24c027adc57916ea1a645b74c3d9d2e1a6474e4bef987a04f45f74f598e361d527abc35b053e0b625d5c3f31c591fce66b87528f371fcc3cd8baa90bf0cc41d7885f052d3d563d483ce9ea35534a634f4f8b86341a7a6d15f22160ebc8be4f4b8c521bb434b950c9e930f74b294f4783ee07cc91b4ce1b1c23f0c67092389e8b0f9c91497bc9e870f8ca244ce199c2109279fc34312010476311811c9e731e149fc4f358886169424f4f3384f21b9c3284f2d8b8611742a34cd789ea335a794c1fb07d53c9e07b873d1b853c962fe82189e33019c07b832301953c1620c832726193c0670393069dfb1e1480f4efb8b9a441277cc11903c25eea77bc5b50b8206ca775c42f091657542284e878dba0bb41f683e90ef604c4b6586d29d071b9432b4e81824a04a42d64e7d8a0e4fda73ac095067e33c2739c331052d39a632f8db09ccf197c19892f49ccb1b2417a4e6389be5b0a730c045085e57e472ec0ed00f9394e0f180fd103d3946394872d09ea1f7a727c4e508fd390635396929c53) (ReplayFast.packedGroup 6 0xcc41de906524724a3c82580f512264fbc8f25239906249c42ea904f075e0ef483281dd0d1a59ec07b91e5a09a0b0482943bd8baa413c1de80f5209607d40f990472092415c1d791e5251e4bc49018007100601fa8f2c3bd01ea412c07b905301ca03442ed886520ce185ca0343bda3ca175482781dd077a416c32f8db123870cc482b43bd8baa413c8f281dd1f5e47fc82e808f2386176c83390572472411cbd38037077a415291cc331075e4a5c32c953ca38747fc82e91c320c647940729239260247ca91cc08f0baa413c4009197a32e415a8f2c0bd2386418c26e91e520b5470e2ea904f03ba07f40fb90472386415a913c0c90baa413c32f84dd052e418c0fe920f852a411a8f2c4d922d5470eb48904aa2071364a5e905c8bab07742ea910320960cac0f981f71ffe412483190570bb6022c833905505620aac829904d01ee0c9c021923923c9440e98685d503ba061c2ed80f5208e419c82a81f903fa0ae415582b120ae41248319065209a414c193808b0086440c8e191e5a0be479482d84dd13e547963408e4ea387019c26991e4a20717540c3904720aa0ac48299057064e07f483180f501ca03442fb85fd20be440c935893aa207019c0ee887310de2004aa39427241e41722ead3110baa399607d80f711c7412c1958ffe8bab4c7c0ee80e320aa0adc15c82ab1ffe41948268067262a440c402906310ea415c193954720ba175482381f520961064af1929f06a2414417b9067049a39922ead055056e415c1938fff262a201443a82b920ca440c831880100ce489c155904d263e20ec41488e32546419c82581f30baa53ec1a5964105f2416c8e190508bab07740fa81f3251e411c82494fb20ae10040b8808b03461754959531f8ffa4c54986435186520d4298ad31101ee0202913d0ed209a489c988528f83ea07cc823928f2091489e1728fff00860ea407b905505720efc8329047263e4a8c9139048a473134c4f9510383fa07dc82392a32095221e23890588bb7176c432d0612a0a064c0fa904a8bb74a0c432906500ce176c82581f503e607dc823904920c6415c4719055209e4cdc16593152205176e941886520ca41542ed87098572413a2edc0e5250621948328187208e41543dd80f503ba019c82b833503f2412404580cb110e207447081fd20c61f4491c87090d5e418c82481dd01ca162c2c485f72cee176c2c9905d093e10dc2929656a6ab4e6423c858b0b1210fc9a9c5bd0a9948e632c866308fe416a881c3350fa2022c0ee80e5103e24e4447855d0e0e4fec82d486583ba03940689239209e0ccc32e9103208e54140c3904b03e607dc824906320ae022c3e883af052e4a5c43280f9111e417c383861724d71cd42875103866607740fa904b01ea440a91cc06703ba238c91c904720ae07e40fa90492096022c07a88ed20aa21bc935528389be136c94153418aba11ca99bc0e501a21cd416590530e764d9482f5313830e4c361728ffe91c70b947ff88e3011641240f9904b030e4c32471cfff20ae0cd40ee88e3030e415482582b1055607dc829904d20c603dc02184e113e5238e7ff9057066a4c3482581f303ee412483184e12626010c82682a911c64c5607b9052a62707dc83184e1066a01a40ee929101ee4c469579052a61b4a8c985d0a320c94a8e957930b20ce3ffc07a905703ba038c8298f01075250a49514f019ffe415c20c832701ea43b482680431e020bdc17c9051049a470c8d582f520b61964364943120b94c2e7ff80f520ae4abc8298739127621cc876880125ff4c1c82652af85624152935c2b120a610641a8c73906a1238e04581dd11c64c0a91cc33520ad47ce9cc90589ccf03e44f948e380864aba44bc327066a414c833811309d24cc2399c4cf085e122a34dd059085a225a209c2b31a52414a195c01505cb0adc82a401591c6104c17290610d36418c9ba905911c6413c33690652fd20424037865f085a137423788a7256249c445b92ad20a20cfc00a904703ea4d3467884ef20be4174922905301fe1cf46c24015a09e19b4832865f05ca41849ba9059085a1a6c83184dd08de229c93888a52406005414ac3af20ad005614a801512a90b96471904f0cda4194bf4810900de4dd482c873320be13a497f905b085a0b94828833f20ae4d149a69063208e13741d78e6685cb413c336906525fe416c32f88e30e66417c9ba90592fd2042403782e501c6415c19592ad208e219445484710aa605f4aee9063075241249f2841524d50cae1d7933510ca22a42ab847085cb413c11f832b05ba13a46789345269a0b92399c8e30cda419491c8413a3e6416a172c1f3208e418c82b904905ca15541d7882f08261abc32c87cf0e654bfe8f988e3a6ea19b4832904f20ce4bfc8c988e2a5ff19b48328739249d238e826902111c54be682992f585964152240c481086a41628f9d1f3004a5e9a14cc1ed00d20ebc97a92b3258a4b2c00a8298a5eb003c00895faa5db0c8419c904f20ae08fc1d7882f853220bcae452eb8e765caa96fd2dd043528360968a0ca4f749ec03e52dd830e498a96ac55d24c54b062699310a55f4154155904ca54b464c82652a180de042c074529b83c60c9c4765295811a0cb4959528b817a031c26884cf09a6135482d905d20c6419c04b94bd19ae45e48295283a2d6416a93fc44123a1))) (q (ReplayFast.packedGroup 6 0x416c8ea9047022e00a4017801501d6238c074905f09ce138c831942d20b919ee33a905b23aa411c08b8029005e00d400a867b0e0e03ac4718e6520be414c19c9331102a4d1c15384e320ce418c1d482b520ba419432d942c8e0f067433d870723aa411c0f3808b0cea416c33f88e120ce415415c82b720ca3ffc32d87ea98fb139c30685ec91c3022c8ea904703ce19fc034819d0cf61c1c0659203103a223463e867520b6045c01a801506820a9c1d4838d258a255409a855720c614ac83084f5238617b43e7860f20ae0f2482584110562106482947078cea416c8ea9047005200bc01a8015099a137c26e84d120ce418c82f834119e24d1c15380e9071a043409a8fff0a56222c568467b8cf64c2a206c67520b64754823808b03ce045c33f92c50aae41842ae906300d220744468817107a1314206819f209610540da93608d0b19d482d91d5208e022c0f381170cfe4b142ab90610aba418c034881d111a205c41e93cb26ee06d4262841526c2412a33dc19d0cea416c8ea9047005200bc00a86910cf60d048f28685099a1344074905f07724084089810d20961ff48298fff10524c140c383a91e011a168ea8675033a1a4433d834123ca19648ea904703ce022c33a905b0cfe415415b87eb1ffd19ee63e90070d0a1de409a4675a3aa411c034867f1f5e4a8c960865925fe4c0482786810cea419c832867b2092022c0f39313103a21d44709057255e414c39c835108061c1a989d2c12602413c1508029005e005407588e301d2139482f467b826204cc33d5301a3aa411c14a92a285cb0b9482752ff806e133423c52f9a3aa411c01780150226415c99883af209d4bc633f91ab20a202344f952c1806e11f2951c03708fa4eec278906323aa411c26681ef09ca417c47181170cfe13ac82e808f258a01a440f88bd103a238493884f320ce196495190650cea0a5c82752a38e6e14042e88706a4e749cc03e528fa84a49ce0038290a4d7460494b5263a55e413a92fc83f259608fc922c3af0521437e732866321be4a92240c045090148e61958e631ffd489e24f85b90b594796014802f002a03ac47180e909d2417a8eac12b025a0faa341c4df08263ffc86e82b50fd6196c832467b8cf61a0c3bf51d3855e41328e1c01512aa05bc0b990630aae17cc830860f2626412a810d05f077204348258fff030e020233fd021255e19fa8b5c173240a2592889c38d02560faa33fd25f20a519e633c867ea043470c8274f7983ca4b02015c035002a498c32c802b053a413a015c89711c608dc018802b002a0ccc7bc808d011e414482e8337048e13ac82692a101d23ffc087904b0526061c94687fd260d3de619984d511c608dc49e489783da415a417c3330aba198c417488b8f9e412c0f083a901d60334829801500ee061c08a905520ae225c20c84111116200415592fe9b87135419a92b29273023c8b548658cbe0b3c832481586764b3a0c9c0f5032601ea2edc10d09ce176c82d832b209601bc00a866d20ca5fa4074924520a603ec40a8341067e415c827905103c6106432f92ad10c24b2c42688730436370c2fb926a902b419482d90670cb6414c037810d002a5fa4074881512de0ab41509051062e413417c8cca902b419482d90670cb61a245b845dba74210f421a84c3274200948e943bda4e2447200ac3bd20be0054267905d0bb6461a00ac0151ffe176c82d80e501a211e42eac02523e1005600a904b077a417c47185d5209e20540458003001e41240fc904720ae061cb469400902b0ef482f88e310ca175482781dd2386205200ac3bd20be238c43285d5209e077400a81f31ffe412482b808b06622052471c0f901fa238a432c6590bb6416c072847e8bb70ef482f85db208e07d482580fd09a207e4824808b03ba1754827806b20ae0cc447688b303fa418c2fe84fc8bb70ef482f84d10baa413c03581dd0bb6412c07e89390aba418c0fd9057209253ec19883af01164acc68492cb030e3ffc2ea904f01a24e044324939a0ae0ef482f85db2096134407e8d011ffe175482783310532197c93945db877a417c26885d5209e00540f981f71ffe4124831905701f2157449c43bd8bb6414c1de92451ffd176e07280d12226143c2df85d5209e0c942ed9065077a3ffc071934b23e24e048108e830046009401e904d04724754149885d10a6099417b82f920a20bd436d84c90d92419cc0c87391ef1475632c865f23a9444e1de8fff0656412c07d85d5209e0c942ed906500d6077406887352326413411c934b23e24084c1e802514ce444c439886f259623b414992270cb247568ea905aa227412c881c93b20ad340e82e865929792196b3d904c8bb70ef43368ffe877b415c1de90650bb64be23ddc43d2ba5176e2ed91e5208e07d482580f503f2412404581fd20c60ef483281dd01ca034420c87bb043617dc28785d5209e0cc403581dd0e6a1d2449d9067222621ba3ddc5db23ca411c0fa904b01ea07e4824808b03fa418c2ea904f066201ac0ee8847109a23b468184dd0cb2440c82d45dba3ca411c0fa904b01ea07e4824808b03fa418c2ea904f06620ef4832806b03ba039406885db10ca419c82a87490a1e1eec2fb935520b61374065884d0596414c20c81bb043147961de906501ca03448f285db10ca061c8339367209547962ea904f075e) (q (ReplayFast.packedGroup 6 0x5a4065904f0cea416c8ea90470cfe045c14c904b03c2340420688a31ffe21946e342998cea416c0d5906708ea418c1958fff23aa411c33f806902d205cc2718685112e4cba0d5c17308ea418c33a905b0196413c33184e302d24754823867f081a078491c904a82e705a4065904f0cea416c8ea90470cfe05cc0d590670cc60a6482b417381ce05a4065904f0cea416c8ea9047022e02e44718e6520be414c97c833b066e05cc83390511062198c1de41ab82d2032c82791d5208e19fc08b833f20ae41440f683af267505a6065904f08ea418c33a905b23aa411c00a855720c205a44718e6509c6417c82980e70c1a4be419d83370bda419c8288663223a4e2c0d54169a3aa411c44b90570cea416c8ea90470196413c034867f075e05a483386852566200496584110cbe4194b3d927307924132208c67f01964a5c82743c9858e3ffa0b4c1690196413c33a905b0cfe198c94b867520b6032c82786630dd611d483181a3209200dc014802f002a02340478a6d20a2417427685a9093e03a456886cb186905a6065904f08ea418c0d190490cea416c01b801501ce05a4046808f20a2417419f85a9093e419c2fa86cb0cc630d453641698196413c8ea904700d219fc95992cb02d2419c19f933520a105a633a905b0cfe198c14b40cb88ea418c065833d20a20d04833808d0cfe0ce48298e6523aa411c034905703da207c45881ab11da211c40e888d256620b40738117002a05a482584190792228c48a8dc7056e3ffa1e4c1ed0bda17d42fb87cf043605ac20841ab8346412433a905b0b1e16a4247905c82d3032c19e9051011a19fc19c90531cca4754823806920ae07b440f88b10682419c073847520c6068c824867520b605a42ab90610c1e20bc8fa905d0b1e123a0b4c32b1ffe032c19c90531cca4754823905703da0cf4828808d01ce034c23a90630346412433f8117002a228ca8293630c1e06ac2f640cb88ea418c0d19049026604c48ea90470cfe045c01a8faf09c6032c0b490670cf21a1415383a9112e4b120b4c67b08263ffc33a905b255e4372065c67b08ea418c27181a3209219d482d91d5208e19fc2ab90610e0e05a4065906708263ffc0c3904b0c1e20bc82e808f0d05032e8ea90470e0e05a40b5867b09ee11d483184e30346412409981310cea416c034867f022e00a40178035002a3ebc33c868509ea0a9c47680cb01d21ff490191c30f4e32541e4904d05620adc93781148e0f19ec23a906309c6068c824813302624754823867f022e00d47d787071ffe0cac82581e10826419c33c8685054e0ea468444138cea104c82d47078cea416c8ea90470cf611d483184e30cfe045c01a8769112e1c1a417c4ed1f051da623a90630346412400a808f0006417403d84ed0b52201c2f688bd0bee13f2383c0691a12207c98183a9115200241538659122119ee23a906309c6068c824867520b6475482380690cfe00a4017801520be4d14273904b01d207840868fff030e19ec2ab90610c1a17b42c785a920ba023c218901f102d19ee33a905b0cfe1da2271c029005e005407588e301d2139c82f447589c6413c33a905b005200bc00a867b08ea03ac4718e6520be414c40a833920ce1c1c32d82b520c911d682b882f0cea416c08b91d5208e19ec4aa8833115220b4271904f03de15740d19049026201a433f8035258a4a54009905108ea0cf432c8685054e419c1e487a70fa22ada417c67b0cea416c08b91d5208e255441988a909c6413c0f7855d0cfe0ac4829846d1cca004c962467b89c6413c8ea904703de19d482d855d0cfe0ea4957905320aa399415b82ab1ffe4134021807d100e4bc44f988a90cb245ea271c4e320ce19d482d91d5208e045c82b83af26324d744aa44e38cf6414c8ea904703de19d482d855d0cfe045c19d91e509c61a160d19049006e1a123f5c663081919ee73291d5208e07bc33a905b0aba068c824867f006e103433190670cf61a16046808f20a2417427786c90362127a33dd1d5208e19fc0f7867520b6157408b84e3852a4b12206d43b1b5a11d20d1d057081a414c33d904f23aa411c1d781a2881b138c833867b209e475482381e7011619d482d867f022e00a401780150676479420680e92542043c0898fff2096417c0c384d1052a3422206c4e320ce475482381e7011619d482d80690cfe133427784f5103e417483188a90862157423641a38346399433d904f081a19d482d91d5208e00a40178015099a1344074905f021a0ee47ff89132095068e73284e320ce19ec82791d5208e079c33a905b0cfe045c01b801501ce0cfc82b9051075e497c34281a309ba135c2c7906320ba127c39285f489c719ec82791d5208e138c8298e65052a1faa271c4e301ce19d482d867b209e198c8ea904703ce045c00a833720a2415c11f92ed075e20bc2ab89310fd6418c830885d11c620f482f94050345138e33a905b0cf6413c33191d5208e045c014802f002a238407588e301d2417c27384e320c624a482e48e18cea416c26f867b209e198c8ea904703ce022c034867f103a207c93888a90fd6238482990df2bb23ffc00c800708ea05ac94848e1a3aa411c33d904f20aa19d482d84df03ce19fc0458069103a49c433182bd2bb641323f5c67520b6137c8ea904703ce19fc045867b209e198c94b47078cea) (ReplayFast.packedGroup 6 0xcae11b833d20a20d04833802b1cca0b947ff90a320ca1ce4876904d257e0ccc359887320ba20040d5c4a1284e416206cc24500560b947ff8237067a41441a090670642039c06c80730196417435981ab284e4164031803b086a10ec82d86d50cb60a8476b423780e6005411b905f253a41741a8832b20b50d4611b905f00e600542728350865708dc82f8073002a0cac83184e706a35fa4074432b89ae023c11b905f00e600ac73282e51ffe0cac832813320ce0ca424789f30086474a195c02b05ca3ffc00a97e901d213a4833865b0652123c909423780e600ac1a182e51ffe005485197e901d20cac271905b1a52419c11b84f509de0a9c831905d0752123c6dc855d22d6259400288a9100e4982195c2e51ffe419401580cb002a0d4482d868109e213ac833906320ba0a8c0bf832b08e90d4632c84cd05ca3ffc015873d1cca0054694906709ea13bc38f906320ba4c8445392b110ea22dc92189410bee412c11984151e4e0d4c82882f724410cce191922c865707bc823402ba0a600ac2034295a25610bc93086ed0ffa224c2454265a5ba412a0b9c239008649841328859100900ae931802b2fd2005432e865f20ce416c19d937a805700ac0388073208e413c0b9832b052a28aa195c02b05ca3ffc039904f00e20d441d48299209a0af482a42999f02010c93d417380560b947ff8073209e01d482d807106a2411c34880cb002a415c69f8331082207b481e868d09a24b7482a905f2096107c961402b82e6419cbf482e51ffe0054015904f06660cac074829920ae0cdc82381ed075e4a0c935402b890205cc83397e905ca3ffc0658015266200ac82d82a305524134239817f06a100ae26683392fd2032c00a891f08ee417c279803d04960a9401544f385ca3ffc19c97e9002a247c82f873711c653f493044818902498a239c2e51ffe010c26680cb002a50c403e905d0ffa13b444f906308e64d046dc92d4890305cc83397e905ca3ffc00a833306564a64074905105324ab494687fd0902416c26f903c89030b947ff848100f90cae19997e905ca3ffc00a80e7099a0cac81e905b123e13c4275905f20c64174247917c86570b947ff833706a105cebf482e51ffe00540b9833b20be03a447184cd09e613bc27a905b20ba418c990808f256250c4021904d0552465c82742e5a49e464c33890672fd201bc2ed905f021a00542f684e501d24134172866d20ca1ce4190832b2096197411c8293259621cc8814671afd201bc2ed905f021a00542f684e501d23994195904b067e414482b8419232621a482645ed8bb6417c08697e90656412c037801520b617b4338906709d203a41a0833f209e414482b92ad259621ccaf192a48ce3416c2ed905f0cda419439c919326961a6a2f6c10d0cda4194bf4806f002a197c32d904f20ce0d0496745db85ca032c00a8177064a399433690650656412c0f085db20b6134473445db8656412c0f0832500d619b4832873d1cca24e48bb881d10ea440a1e4c4d126fd0aee82d904f0792413415d8d2920cd0f26192806d11c613340658015233a419c27784f520ba418c0478431091e36c440e88ed2566197c93887fd2562419423692d5075249cc1e442bb86860aec89e8ffe846f419c27a9063046e01b447184cd048a0934826905105f2123c43644e3a0a613ac82e84f120c613cc833848f08ea4c32247c1f120ad11d6033808f06521334975441389ee0c94732865922fa463c82e4411a08e07b443142e38c5e19520bbc179208d04ce82a90650e124194203905320aa0b3c7ff817720960cdc099904682ef11d483081111cca1d242748411082641443fe886702ee413c1a082e288eb04443a484e926c9104e1958fff019600542b3808102f254120bbc0cb251a4cd41d48177241d10461958fff02221d2427480151f5e025419f8e75269a01d4823905b2c424184a82855701024ce44b2905d2b8a1964250888685c70054039867112de0abc3969051209a1abc171440d886a574a203d2f520c90ef62df850e86a30d4482397e91cca414c471905f002a01dc14c891f20b603d482580eb077a4f94831855d16d10ef6732905301ea494c825435181ea412c732905311c6417c00a950524a64b0a14ccfff05320cde065801502f10a6607a904b1cca414c471905f002a411c82a841f05324b0ca8242999cca414c19c904f20ae0ebc19d90670cba0cdc82892ad251a1ff44309203017205bc002807e83570054039896f20a2201443a87fd1156019cbf480e926620d04829906720ae399439c84db28720d44203870482e7044c40a40bda0963ffc0c3817320ae02f4063807303471a348274173afd200540b9833b268d05ce8258fff20a605a40c380bd018e133400a80e90266413c82b841902e60ea444581a30bee18346e7821b20c2001442588010325068e26680150be505ce7ff8169030e3c020b4c341209e04ce4899056819700547d7802f005200dc8ea90470cea416c0d19049026204cc06584cd09be137426b84d120ce418c82e905f0b52127c362877f0fb2475cb36904b0c1a0b7c830834106760624827905320ae176c4898ffe8197068c82491d5208e19fc08b8029005e005423a906302d205cc0d590670d0a13d407480cb20be0ee49a7810d2096414c7ff81872c91032e0b9847520c606ac833868509c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c32a432b8a321662172c4490577120c35842a18eee1dd40a89627074a11246724295a8fa0a5447f42978c4e14d214acf292ffd0a4636e82ed0da5099668d8457007618f4179824d89364f72057c28102a60e92015c0af005646b422b9626848b1b6c374801a847f041c05a41a383e65624092976883431ba446e41778dce09e46d3416989a607c4476400989a603cc2c981a1108a2104458880f0912002404e413386761d2c1b9411581fa4fa206cd5312a7259f477240cb80ba2c9a05ec7290e6213bc369402b812200aa01ecfb1219100ae05797e2802b1b6ca1140058cfe0014067801500564a2c1dc402b802a0b9405e8005022a00ac82e803d230d00ae19b904705ca136c26c802a817b00540638337208e001407582e51ffe044c087905f209602f40c3904f0d1a415a05ec03d20b6134c26a906320ce1a049d9403d866e411c00282e509a2137c26e905f077200ae83380bd20c5005619b9047000a03ac1728fff20ae07b400a9053021e412c0c381a32622005600280eb05ca3ffc0338337208e415c0f680d925664b2c47687fd002a413c1d7928e802b00ac19b904720ae07b41728fff00ce001407580d911da1ff400a9059026600f4021904d048a001406980cf019a0b947ff80cb054e196401d8b27086a4174909905a82670cdc823905703da0b947ff8067000a03ac06c88ed0ffa05da00ac2e51ffe011400a40d98056415c19b9047000a033c065808d011e000c008905120ba036482682471442416400a87fd251a4914876904e802b001407582e51ffe032c00a81ab00f60ee413240d980560cdc8239057000a03648258133209e0ebcb3d928d0ffa49ba099c00520ae00ac06c904b07720b947ff800301d6415415c90650e7a01f44028875265103661728fff01164124047905d001e000c19b904703da001407580cb002a061c20c940d260e06d43fe88032d962224414884d20c6245496f85d1081d00ae19b904720ae07b400280eb019e0b947ff80cb075200ac82780d9011a023c007905120ba093409990591442413411f83b92096061c0b4423f81960234828824d011e417400280cf144241340459049001e000c1d48337208e07b407580d505ca3ffc27b92af022a05a4a8281770ffa20a49cc905b12aa418c11bc60f105d05de1728fff000a03ac03e416982de49f4983413381b2003c00183a9066e411c0f6800501d60b947ff813320a6043c82581872aa601ea099c0d9001e0ea419b904703da00141728fff02660ee482581872a9605ba099c00501d641540998807117a0ae4832873d09fd04ce17281ab1ffd03661d48337208e07b400280eb05ca3ffc03388ed0ffa04cc06c81ab20b104ce00280eb05ca3ffc033905f0772044c82584c520a5036619b904703da0b947ff800501d6033c06680cb1f5e41541dd83c101b2413402189f281b309148f3402b866e411c82b81ed000a03ac1728fff0d1a0ea419b904720ae07b400280eb01aa0b947ff818720960ee40879053005641649cc905b047e000c00893ed284900ae02281ab13e61ff4008928d05210016002905b02ee00ac278848f20c500ae0bb802b112e411a015c16920be04cc002905b00ea00ac06c904f064a0b947ff80cb002a05fc1d482370ffa4a3499a8291052e41440038659012a52f423d80e920ba416419f829520cd08de0b4905f000a416c1728fff035647ca0bbc133000a416c01580d9209e0c941728fff1cca05dc82c804513e646040478d0282ef001482d8435000a416c23c800520b613ac82e808f08fa19640bb41ab808a49820b4c00520b606ac0b4905d011e08dc0bbc17720ad08de002905b0cb2393a0bbc1330056036482783251cca032c00a8177252d06ae82b84e5002a07c40f1906320964ecc8f48611110a17ca0b4c005230d04ce01580d9209e0c9473282e51ffe0cdc099841120ad04ce19b9047099a001482d807500560b947ff80152506419c099906309a6136482f905d253a52f40b4871726ca412a099d28320ce0cdc82380c7000a416c0158e6505ca04cc82f80bd22f254f2099c2e51ffe031c002905b0056036482784cf20ba104ca5e40058196005409980c7000904ce11b905f05ca3ffc0158e6501b2413c1928133207900160bc80048267198c32f813320cd001611b905f00560364827832505ca3ffc7329047035619641509067207a484c26e905d20c602f415d9057075e39cc430928d24061ff4ae1800528490aee11b905f0c22155c868882f20c2167c0ec936285430b947ff802b01b2413c1928e651cc506ae823802b01b2413c19282e51ffe399403381ab20ce198c26f87eb14da24f494b88ed000e05acb1241aba08e08dc82f802b01b2413c19282e51ffe0054099865f14da27e490991b120ba418c05e82a120a24ab494687fd03550a865358e74846f119c01580d9209e0c941728fff1cca005491282bb09a2419c11b9051012a0cfc0748071208e225c4a5823f80ce23b495989f3265e1ff49658007010205ac1484237a0ae0364827823f011a13441728fff00560c9473280670196005411b92b325960a440bbc3af02ed08de065801503da05da06cc02b06860b947ff82370682419c195905f01b2437482d40d9a14608dc015833d20a20c8473282e51ffe419419982a1209a52f406c433380860be411d932500f9) (q (ReplayFast.packedGroup 6 0x225a861c5c50a9d424e09d90709eff321c2ba8c809b535e147bf97211f21283e0498a0e9b235ff46d48d9081e303c484b80ff212503c607880f322e1430623290b18dca50ba851c82b10f2114283ed19b0e7645d2705c78f1c1541e626784fd25d2027a835c5bd0a9d41a68d6854c88a714cc0268452a0cf1dfc295c52b0a5200ea832d18d0e7645ca831c4d50e761402830c6a90fc90be63d8892d120a2e6c17c86b890d31e343768ad31e9636245cd893310d21fd407f873e9e971e347a5505f852213bc696505d868642c282dce3920b30fcc6b550578af6340282ac3fb1b5d12fe176935a83b712fc0ed5053812a5afa828c08b2645413e2aa8dc6a09b0344072850e9b535d5c6d4504b8b9a172c7585049a43e6114a415047a36a46f4baa503181b21ab48c5502198fe407e1fd8bc2967b001486082fd21852c3e20f8b0f027e2cf280ec4d525d5406e9028dc6a027010407a818d00f5403e04683232565402e089850e92a728e4764857116ed252e4a9894a90b33bdc999896487a321f41e88858a00f16fc283875b098e04147d7479d85da1e72802c77d0a4a149c28f945e9fff28e47574fdf8eee1dec3434faf898e59842604f9989360052347c8310d1d3e5679687791a4d36064828f989aff15d4ab54c638e3a508a61fcc630aea30fa5f8c27906c62fbec1e8f19096e0c7a5c4cbf122ca30fc09c8d8096fb08248349008967f00dc012815c966709ac13b803a8827104c5be813f16652c465888bef027604e46bf4b1197122c4409f8b3e9b635dbc6b6432d86620cb48a64ba99b6239bc62e8209174d2d8e5d48b63041e2c3a7c7cb03180a084c6104f8984f23f7a7c1c5190bae157a705c7910f16382a7c0c3f31ad13d661f98d5e9e4f1124b2b4dcf83be373a690c8a31a4124a6349892890bb077c42e4f198dbe553a3cac7952d2d3c060468f188e1f1b5c387402d8c7e00b2013c63f004d3bde26b90da99cb16f4672493d822624f2342c5bf0d093b5e26893c09d671ba4a6d4133822604ca6cac5c31b29124e2da84929cfb1b8473e4e8d87ae51226cdc3671b35397601f8e5c8ff313bc3fc49ab830a26aa4c7c553131d257e0db895e8c331eb430c4add8dc62b72739c5b728d51ace0e386b29cd31b649ed4dd581123752466c56d119933fe0378cfe84870e0c12145e18f2a178248ac021268518663c58618875b24541d649758bd225d21c5c38b2e45399621a843f0a99398e7518ebf0ba23aca70ad1ff27ce131a1ddc5a90775383e02f92489b9f03bc80e4dc783ce383a39bc73709fd37062d491fc9b730cfc36494509b6336c41058213182536c6bac8b608c0315ecb8592568b2b18042ca84f70906450a6d6d2310f69369e37597b49ae7170c8f64d298dc63ce2690d023003534263be87750fbe169c1f54d0387ae225a262c16b0989260e37483e713065f62680d2e32c31158e289878f0aea1ecc6bd892d125624d446088cb11d641c490b85610ac6180402681e10302050407e882325ed33962c08548995f1ba479c4b9baa161ec259cc5c124652c2e1e795dd07d52afe8ff9368956f11248074a9385465c7230dc5c10c3528be2b98a9294575bd42d54a2182765ac483849e38b7e41f24b7c6e11c210836373835f041925568d583e892a7254c7c686f91f21254e37786f51f11252e7c78f970dda3e524a0d0052061061e897910d030e40e249ec4e9280d24e601291d092631a9c79949298c4a5d0c55f961c8a5b1bbc29695a8923f348439f4915922a15cc2bc8e90922b2d9c2b58b688fe71fcc3ad47d78fae628c74a49138b86151a41ec54310810c0641e830120d524461e9815891cf043c11948e385e6094a470c6a92835237689290f3030e40921eac3d527d5234e2c087c49157236447381c30c05229e12a8e8e91471b6c8e5489790b21f7a171c6d905c5223626884fe9117012c2278dc10139093612687791b3122262b79618910f4dc49d443afa282451c1d790ee90cf1a64774486586d610a2431c57314b921860f082168e8f1d1c3e6418f831e4e4242ec18d13c52166212842319ae1f72420c0612e92119241ec099060243ac18290fa9063110423c482f804600d40ab482181a641e240fc14d028e231a40acb0b102a04ec09f8b38902b2e0c09c8d788fd71bbcc7c476989ba17ec2a9846d11a615f239cc7a50fbd1c260c78dbd24f24e42383c11b10411c1626c95008dab0f84a6646d3a8de0a0c19946cb8506254a362c12503651ace09281f303651a6e1ee95888d1b1b6c87446858ed647b2341c49b27b11a0632d855e8c7b18f4126467f910a17aa33dc6dd05da0c7233ccef70f9919d6478887b2b56191a140c14d050119c637182772e5d19b60a6949e8cab1c343ee45ed8a4a2e8a2edc35b1eb1167e38586608b331b8c1b3875a89e71c449df44ebaae2194a271c45f2cad13163da8195106e24d2247c1372941120613a8cf888f71ba418f4475870228bc1e892d908450a06140949e88e70b5412a87fa887700dc0128154883f107c09d813d17d9107e61d81391af9104e2088c31027235ca208c13b027a2f8a207c09709da54fa203c5cb1d190f060f98b9a877707ecc6c43b9995e0ee4852819120250ee60c5818520150e1e1b3842286a718d431786ac86a3506c96982b508450cf670a901a866f0e1c0a394a08667) (ReplayFast.packedGroup 6 0x89c038806f0b120cf230aca8914d51316216844e873f15cc26240f180ea037c4c3835f152103861af8c8c80eb29d407880e100ea1854519839f10c5185606f92b702c903c60708029003a0554078816481c301d406f807100de0f743e880e1256e10a430b861514de0ee44a883fd1299185603a80e101be0f7421486170f0e477c30a92b700de01cc16880dd096a153c2a3839d191e0faa070c07501c2218eafe93fe81c301d453a886314c21a4406f84f701c2033c28789c50d46080452c8aa10c1129662ba8a58954323a449795af14d52976141831e92df1b6ca48486381be01cc03783dd05b11c4e12a8d888d3728b439f407594ba01d4078c0f1073f27a406f8713084d03c634d80de80eb29d403a886312b101d652e80df00ea5aa4567842280eb29744b78aa104aa037c03a807300de00a400e8ab9159e05541cf87d104fa183c48e8a6522e645fc819918522b603c4747832509a240f2567c0df00520074abc4ab9826e037c0a892b713d20f5c50e91b524a25b82550c0df00e601bc014801d05a20f7496b815494bb037c52e83dd02c92a461fe89bc94bb108c06f496f94ea28cc4b7813714de2984888807300de296452e82d90f1e4434a6a4a6f81be00a400e92b702ad28ce06f8a5907ba25644f496b314b925be038806f12b216241dc495da97e006a345c68b07491f4606f807300de0d7c8b5471381be089c89a46f194b2297406f80cf00ea01c40378029003a056c4f48165223a0ee409e822726c6431a352c22702a91a2e3be96868c3b0544b13437f8dda388214cc69722e9037e519912b06fe605c1f080df0c3a037c14c8a6b302e0dfc1e98a1d07c229d42b391b514e224b447887870b1217143e6868b0dca2992345c1510b8a5b1c55082550892517c3be854c8c3b16244b7858a8beb1b9c79c429986fe0a64567447384ea517a14cca5d01be159c03a807300de586449987f505321a243758c9114f21c4c3d28a712bde1a2c532862318ee1a641a18472877b084c68042998d4629c434880df0ace28ccb0c89330fea1eb406e80cf0b12162c3c285bd05320ef439f8e2109ee26f430e902304550ef614c837f0cb21a8c53886f114ca1eb406f85890d22159c5199619125646ec49688f100ea01cc37595b114f21bbc1de8a6f0fa218d48e087a907ca0fdc1508986877b28cc0398071282228741c48f54853319643788a650d4629c407080dd0b920a6437583bd14f217d42268f9914dd0ef6375969885331eb406f858b0b1216f43c286a314e21a442b38a332c3224cc3fa8e2123da26f206fc37f146603840678a9116fa037c34882cb14e229ac16286a5053213dc1de8a5d0f1e35c41a389bd0dd211eca478ad88d4b1a9453a42999522037c378829914b91bc634f8a6a85330a6406f837f059629bc1628ab92cca26f214cc0df0d220dfc3c787b1125a23c41658a9100ea01cc037895914ca15ccaba944b05321bc483e842d08de10cc454902722c6201c0d542999572037c348837f0f6224b448282cb14ca26f416298f905ba4daa06fcb7d152201d4039807100de32cc34486eb01be30d43d295ef12ba25645388a5d14de29942b9878f0d32373488b916720862e6c0b580f7053125766598b7d01be584c53a40dfa1ee29d41bf90f701be01d4039868901c238743d483e50eea34fc52e85730ad62574a1f91649a7f324453c4cb3952229aa5beca9119662df43898a6a99671a8c5354b7d95222df453c8a9114ea25645358863192301cc03a86890dd628cc8238d3f14392df691a8a6a95b327a44ac8a3301ba033c038806f005200745be4a9195220dfc567ca3314ea0f846484a9195222b645388a651f1232cc13c8ace99671a5c039806f2d260b546598a6e9f130dfc16582c514ca1e3434b87b1157226f4373892d120a0c6416e98092cca29ba659c34322e92b6656c892d12b246e452e4ad9952228cc4608ad914ca32cc36f8f8923b662e256cca9119662b644ac4cb38d4e299256ccad90dc2296470880dd019e01d40398a612bea08cc2bd91292272197c89f4ad988922b64b07962e95b315e406e80cf00e201bc530823315b25c3a548ccb312b2605c54890df14e1439e2b982090989437e1bf83d30d2a437c06e80cf00e201bc52c85790dc24eb4a07822b1649437e50e8a3300e229742b9816b07ee445c88c89870e8a3ce25bec22b130e055409c8b7d16492a461bf8cb312b20f4c50e8a71152229642bc90e721bd2a463708a9099672b4c49688f10c7e1eb432c807300de1cd4b63825521da0d0c65950df80ea01cc03890df21e943b639a8ad312661fd434a863f0f5a196463b86eb12b21ab443190eca2eb1e343768b9a88f702cc23d5171817201ea8b5c27505a1459651983f71299432e30795f6a18f4294863855d219525864b09106a28f0544b13913d8efa0e8a897c13720e144ae1fb8986a23b01c40378b6512b1444652e856b14b14436348960686ff28cc1bf8c90a20716040b2437f946648041f989e904ea0dfa87bc0e101be01d403987a121ed43ee34c8791173543be371948ea1db01d4039919ea1d7144cb0550e98dda1cfa61ac07500e618d438e8c34a1bf198c88846458c4a1a4c32250dd8ae6492a053c223014d3f26030985299131b74a43948c98ab31547e48c88991f148c8db4bd397a60fec64750dbafd2))) (q (ReplayFast.packedGroup 6 0x749c94b21803a4d1a576c01d245503a600e80e88077007401d4ad9803a46b251bc3f7184123a6363801511d23d647d88a3715b12a8661583fb1ad928de690877115ea1b5455085130dc20fcc68196f891d3005437093ad14ea1b1c7d880150dc24eb43c387cd0b7228dc4748ec916ee3af4107906f248262c2474cc35144223a45b68b6b041e62c251bcc2b1f1e30846c48c1e8dab1e9c43e960d30721f72363c0150daa38cc3638c050e262bb2363ca370d8d28ce2e09669297e009a36ac6d516422b6236ac0150daa170459084870d8f1b1cb178a330ed6195401646c7803a17042ef897f12ea1b1a590c0150e271e1cb1746d59522005452c85c121de548200ac0151c561b5453c8713313e1ee2389ce971d3a3a7c34c8fb10f6a24b447883f5198202cc4b98e9b0b9e19ec3898e9892e756a4aba844904aa25ca36ac0150daa38ac53cc3f718351b5600a8e2b0daa1ee61f98d5c8dab00542e08e970f0e2ae200ac01514f21ee460286d515d91ee63dc8015118b1e0469047b994f238cc00a8c8d164238cc3c098b516a634fc602813b238a1b6c7168e372ad2231447a87b92ae934fe7198c8d8f02170455c46d58daa2df253cca79191a2b62659c13f02762cba646ca7916fa1b5400a4a79802a1e0469080150f02170455c83f307ea359466486d587061b5233cc6791a5906ee13a8481293e2dbcc418de0802b00546468d3f1f6216e46c68acf14f22cd465983f71c6206ec7174cb3870630d45be88db0f1e144c6148c21183e32cc977819d291936367d88ed31c663a9c7608c231d6a083c6c4d8b1186a23a269fc5bf002932362e38015802a323269bc3f7185132ce34c87af125a557c71b8c9187ee309a544ca911c6500565448245002a38b41f993ad1abd0056544824519223ec400a8e3b07e64eb46b640158a2609143c78d370706005401680b31a7e3b1cb968cb29a7f1a643d7892d2e5a557c7624d37a0b61a643d78d031a8e38c453282109a070fccc5c8a651ac500562898245002a38e476383f5199e02cc176972d29be46d46f34015870630d446d83930f1e144c0da86990f5e355c496813711e252ac1d2844904aa5b1c3fd86231a0600541fa8e311c6a158c38e85cb0d1a38ba00accc719961c7400a868d090646a46624d038166438482f900b097d32ce8dc8b7499233ec47198ea71d820914769851307ea3324059972d2c312a265448c8d966a1e1c8f68b7c986b1e3c2b5944296fb427c60283fd19552cd656c8b21980a2bb61fd8d4695b30fcc4c54acf9c760fdc6154a89803a2a2455c87710ed6279457a862b05be1624112c01d04492ae68f688a300592ac671d8aa187e635b2544ca891c652a461fb8c2295130fcc6b2878723da548247bc6ab11ed29e67168a7587ee3072538c6db093616e4be6921e94df18943cc8b2093eb007405994dd21c21ac44fa81d894cb02ccb964a0d8f4e28324b5c6990f5e486c49982010fea109c1a18c7689470d9c370870d14ca1d5c3e684a312d529ae1fd8d6494cb1dac32a4a6181661ac40ec84832f3d25b638686e112da128c3a94a5987e63592519c5070dc202cc0d08363239a5554a1948ab8b8e341a0ddc5cb115655ac92388bf03764a1a455c1bf1156549250ec35f08f5283600e8d0288eb1e9c23a49e98dd202cc18e49d98fea3cfc3a049bd9bce1a646f449879c721a6471d4973a1c21ac423d81132ee525b636b870d12d71b343b9865487a300743d383d08d831b043e649698f060ee222fc2ed28a60a42132c01d04ca117c68d4961965623fa4acc52312a706b46cc49519a6e0544865494d826e527a47bc5852c25218e1fa8cce8fa300742958ab100751bc65ee825b18451a961c8838302a919e600e93708c2b2004457460787f630722e7c71d0cc116d614080dc8b430074576443987761b321dcc5b926910e3e4a98ffe83b71c3432a87730d19059636b85ce81e31f7c3b58775246e06c40d785b50b56365c33c40e185d6171c05980df0872110ca0940df803a5f8a06ec01d1f6651f4175852a80eb07cc0e3822a80e70074048910b007646b4038c457122501be00e814d13b100a65068178803b037c039807500e6037c1f180e112b2037406f807100de00a400e83b90d4a0cf2070c0dd00e616040ed40dd80e6037c0b2807587be480406f807307c601d2067c693151101d603a807301e2033c06e807101c201bc1c7833d0772054411685bd291e1f143e087752992193434887a123d6095437080df14f2299430a8a70871f037c03a80f100e6037406785812b120544116842481c303c403980e10b02298430385c91f863632070c07323d6038447b8a6081c3037c03987c50d221f043d0877523d603c412a94c90c9a388c070407581e2037c0398029003a059488187c100ea1dd411381552d0d03c606f807303b603c459a80df0052007411381572b1103c6039858523d603c20edc6f112b103c62d0807281c3037c4b5897312d22a244b6407581be4994039c0df01e21f443c285c500e6089c3e680e100ea05440ed914680eb01d406f40e181be0f7403ac9e901c201d2039c0df00ea0d7c03983dd071e26f2039c95914c229d42bd807100e60f1450e858b00e601c44b047d194ea03c4038806f0052007451987d10b1a256419e83b9038e5a2c0ad47d192b203c453a8a3301be) (q (ReplayFast.packedGroup 6 0xdc491d402b919223a200ac02b2afa00525e0ccc907fa308a5a7cd6714d70fe4665495d9a521e142e2895c93133e645f3471d8dc64ffa30dc3fb165d00ae5a7802b06031e7c1f18fc2823b0c040c59002805704740158c29169e0fec2ef8d6a823b1c741fd8989165e04746d88d6d119200543c2861b0e7217243008d6310d316f48f6461b969e04746d88d6d1ace186c12a841506be21a4b328d6893132d3c01585de8f7339443ee45df8bbe3f4238ec02b023a5b9c6158b4f0e3a2f741fc8bc314d630943d2873919ea1f742e486eb09ea26246158a0d06be109c7a380e904522f043dc4a6b882a3a3c12a886906be5994613471d80560474b73898918562d3c1e88bf50f221ec4496890528aa5a2c16e94ed14d61e943ee86eb0e3a63e46134a6b97ea5b9c35691ab07ba3d3208eced30056308c5358ed10056308c53480150f0a3384496890507fa33241c19455015e0b7417682eb1d9e2b64c048ecd0f4a1f7408e877e99c32dbc8dc8ea6983b0fec6b54bc198562c0c2bd8c20969f00ac00a87851ae62df21a0c0d3068247c416a4b3d81aa0394115496b834a0d5a420c223043a47d480281ad07d900ae42097e9002a17143c290231a422ae41138cc9005623de1fc8d6491af179439687e090bf17943ef4841802a17143c28841157238ca420c0150b8a1e1455c9521195e0052015c38302a25154a2f9659048e00aa3edcd6d165e15cc6af47c79da62dbc2b98ea68e8b1a645ba857b1d8d097612e8cc68d1f0a74af0461b9ada3a3c6b345ed8ef217b2011c7790efa1a3a00ac0152fd2008c1f18ce0834732cc5e04023804600543a282250346186a3a2c0231d223a7c74b8e9d0d3200545b383ad19ee24d447581a31d2a210460d83fd04160fec66098b11aba3acc749461b98363f4446b41a38046005407881a311ee076e6ae83fb1835008e00a861b00463d1c9364023802a186c3ed885f044a05642c18fb106da109c1009207045a040c08880d30e8a17248fa81db00461d642cc875b0fb24084be387c71e8a2cf45888cb31a01008e00a861b06da594c3ed885f0b063ec411282c515ba4084be38b4f07760bd4011803908ca130a3a2c7db002a186c112836d084e08b406988850212044408197e9141a594c42f93590fc248dc4f7806523561d142cc945105a91d16162874515ba0bd401a96390365217e1128fd0905f20bc1d246c786e21b1a3edc0150c365fa41b684270452088467187dd0ed658ba112c22506da5fa421397b70fb608744bf8ce30fb91f6ebf484272f6e0874671885f31161f843b984e70e1e3dea112d7e9044e109c1ae858904491b1e5768ce30fb5186e30d8fb10d8d217ebdf87de8f7330a46108bf50f2225aa363c0150c36210481e8aa10d8e40f400a861b10825fa442f8423084a225c087877723c608b47b383eb035e1ee242fc6c7002a186c420903d02b21634bf48415141a3d9c82985b912ea05f442f8cb317ba3074b598b0290bf436486790a70d5a0ae40f6865910be42f2680cc211a0230727e5cd091f9616aa829d03d002a186c42087b90d5a478c16587390fba5f9c21346c78d8e3b4a81ec61b002a3f44420cd21048a1e1c3b8876b07d22bd43ef87dd200a088cbdb811301523eec4209658a04f359480bc3fb18453f461ee81a30846109485a836b04593d9e6d886991d5a5acc5ba46c78c3616347608ea716de1b1c6b28b21abd21fde3fb88888d8f0054bf483d12d165774363461b875a186a474cbdd07f22f0a3dcc58902b223a465990d88c37005430d801511ee16fc3dc80f12fd216240ac88e919663f448e286db2f8e2c8486c80d90e7233d42f2941505be08a43104b218d5a478c39c87dd0bca299691481b307225ef2474cc2b17ba307460f8b030f1e596a30dc5bf2fd21a148f6835f0fbe1dc421385e30bca18ac11480e8844b186c474822491ef5fa411385c1084e0d642c4861b0c4223a62f28b208f7300542efc1a301e3177c07841a3ad160f740d184248d8f3a9c6f08b6f02d60f748834015802a1ee42b398c90d8d08962e082248d8f1ee436380151f621c4c7b348d787f635723dcc6c71c561ee446b86c71c561e1c6908a7891af00543638e971c561ee47158787146629e2363c8d70d8e23da46bc8e9202e351c898801511d21b1c71d88d7202e1b846a38e311a421dc47168af50a261b541fc8cab14ca5f5280bc8e90d8e235c71d80150f0e1b8469087cd0b7238bc6028b7d09022d4c6e491b50fee41ba805c01b16f923a636388e911ef23dc00a401d803a41a2802c01d20a5283e00e8a0e9fff0074833452b803a14aa7e1c01d21b5383e00e8e0e9f3300748024b33803a2cca670c01d19c1225e00e88968fe700743f94983803a260a1b7c01d06dd221e00e88868d97007436546d3803a1b4a207c01d081d231e00e88c6903f007440f44f3803a13ca015c01d00553e3e00e929c819700740654f89803a479a7bbc01d1eed292e00e8a4a9e7f0074a3740d7803a035a73ac01d1ce9387600e982286af00741ab4cf1803a33c26c7c01d1b1d338e00e8ce299af007466b4a5f803a297a4f6c01d13d92c9e00e8b26829300740a449cb803a272a4d7c01d135d0b7e00e82de938700744e1451f803a147a6ccc01d2fb1365e00e97ec9b1b007480b4d89803a550269fc01d286d340e00e9344991b) (ReplayFast.packedGroup 6 0x1bac63091428cd340641c18787241a0f7413d826d04aa3a3c34d8ad90f8e162c1c786688f8f30941fe8cca8d370e0c90683dd0b061a6c37587c72316219c4ea47c785821f1c8b4886787fa3d123e3d065230919a68c59185058219a4832475f844e17043c5862109ee4b5c1a18d708e431e2c5cd834325ad1c7e3af871f185206ec1fd8a9f1ad51c7e0dd82fb089a005446489330ebe1c7c3748cf5184e0fec54f8d688e3f11343af801505f6232449987f503761f1c43382ed0dba198481786eb0e3e1c849e38c7709320d0c1f4898307d9219e54f8863984a0fec6b347c792661fd449688f10dea5b1c82e8c768ebf32bc00a82fb119224b422681bb0ebe3a745308e9d120a23c4a5584490d621ba405984830f8e3b642558edf2aea510412a96fa8f8f3a3c92a82550cf63b7a3afc01505f6232449987f5125a11340dd87c71f6206ec17d844d002a232449689330fea1f1c20a875f10c612ac49689330fea1f1c1af8a9f10f623c44b9847b1d3635a45b982552e7112ae81784aa90c70054356835f10c65a04394858d234d218e17695988f8f1e2cab985c1044e289c96b834318ee35c437a84f70c42159c43184ab0f8e3a6a431ce990f8f4314a55475f9bce286c50f8f5b18ee46fc2ec86798e7e0c9c07f8aca889b113417d81bb14d21e2c3af8cc907f20ff46b28c2307060f74906958916de09ec136813702a23a5c5f392e524963ad433c85bb035a14aca45475f8ebe308c1fd8a9f1ac91d7e1af8ed10ebe1f1c92544ab8dba0bb433081d509551d7e495875f23763b3c3778862889b3b4417d81bb002a23242268d65125646ec49987f507f60fe46118cc90ebe3b3c37787410686218e96b8ec10f2a3a9a3afca690dba0bb40ea875f1d9a1d8633084ab8e3e1c8425580e88ebf24ac8dd89330fea5d0cbd585c909ee3eccb548d011d691a6e1ee8afa889b0bec76881bb089a33241fe8c230a723b3c00d8227144d19e61c198f318e23ad229cc7871145113600a82fb119224ac8dd89330fea37847688a6714c61e2c0dd841505ee515c76786ef298e61243a08aa70e7d0bee0dd80151daa219c17d8d6f1dce37ac464892d11e21e441fd8c2d07f2334c29c8edd089a0fe466987612392547caba81370c4611247718d2d0e4219062e389f48a735b1c226c25514390bee00a8867119224b447882fb185a0e0c76a81bb07fa334ca2a82ed1dc6102e3af95748813126414842fb802a1e1c76a82a18b8e2ae20ddc1bb166a06ec15082fb1c66261c71c8b7d25c224b4482945505ba0bb43f58e3685f706ec54882fb07ee5b9a17dc2fb03760a8469b8403237e1bac37a86ef07ea0fdc5e18c250cc2309a150c1bb002a30b41fb8e3c837706ec15086410a720a840dd89b705f61e4433c8e39146a28c46a383f9195625442058409089a218c71b444d87f24b8449987f50dde113434d90fa90c71b7479c4539854206ec4db82fb0a72262461e8699130e218c9258a618ad63ab24c4c1ad25c224b448288631a8e0fe4655896107da120c16e82ed288238da4a8d2e1125646ec8df9545298e1bac71a86611c6d218e49591bb28221724595947c8a7314e4320cdb107e6261a29cc79125c224b446c86791c7238bc7158d470a2a0ddc1fc8539124632ac224864114c21d8233cd05925c224ac8dd97550dd6100c3c8961b298e0fcc33c923e8ecb060477c46799ace19846b442a1b1e606ec4db97e905f619e42e2815105421a644c38f991d76100c2a48567127e175c75642a1870619e4a2f825502a206ecbf482fb0f220a843b28e38854326dc1c1867928be09540a8958903765fa417d879105423aec3b2d51f08923e64b1342a1a5c224ac8dd94110bae3ab4970892b10fe46ec49688f104aa05443c8961b2a3e0a848e484490c461d94b139219058a149414597a91d5119e61c181bb136e19e434c8ebb17ce492c1958eac8cf30e0c0dd89b705f64b8433c8e2f065638b233cd2e1125646ec49688f12fd25d5437589511d763a744c4949f04aa55d476f886307060a0433c4989826e057c5ba4951925646ecbaa86eb08061e44b0d94c712a23adc75c8661166125463c88403125646eca6397550dd65044bf485d707ea330c1c182811d5619e6a4681a90cf106ee7198a59136e0bec7198403002a5fa40dd85c502a2254475a8b57131224fa5abc5d71d4d06ee7198e97037663cc75a41bb87ea06ec66449b785f61e4400a8ed51dce219c71e8b57136e171477397e907060544a2f82552a3e11247cc854c96af38f44db8ea1119224cc4968e3d2fd22d5cc798ebe96af0fd4669828101661ba47b386eb1ef6171c5ab86791dc53dee28a83832abe15e45bc4f678fea31dc4ec8343097e3b8a4dec3f717e9254629196a70706254414a42fb802a37ac6f38de1137a1e2c6e483f5192e3d6c17d8b9a9eb71bac37a86ef1bc619846f24f4d8e16526a6ebcdd7220d3d16a408c1a9d4b141cb234e939cc617342eb8ea49ca342147cc4d7382a242147cc96869a5302cc2e381d69a0317347604cf79f32152267ac6ef13b129c690f904914e21de4274868c99c716fcae04ce19bb215e45a14a61826e29822cac5cd0b2929862e38a6097cf3d6c61e48e9937a3782433c0151daa219c77348c98f624b843c88dea8cab0e2479444398e1a1b5c32a93590eee1dcc21c83ea86e3)))) (q (q (ReplayFast.packedGroup 6 0x33e2107cc5b0412083c5d242b7afd21a4432b865108c63cfa156c9d5077a302436f87830d22210c51c8acb206a31ec590822f14a20e3415683d312222cc415b8b252bba05d409783bf07861dfc31782c905aa09e43ad850b0a0a02d42f98e1b141230146df8a9c85930d6c1b182f507e10ade36f82c323e20adc16486572d26272450e42ad855a0ef434886df206a31ec8898a50855b0ef434886df1812210c5658b21045e2cac13e815916622d9415683c496632c0c5978b6924b62d9a528d7e90d222942595c3bd0dbe1a445ce8650964331ec34883d706da2ad4a5a84e90a1647c47ab8421141e577a57dd033219206348964acb88ba53147964a5180763cfc22c9604941316e45044a4b8a1614140744a3386da52d2152d7a9054a292a4eac3bd122b3dcc316869110bf11645d143cb8f4e217a1dec3cb14a21e1472d8915077a29442de878507962b2cb0a8680922b0ef4528878507961a6c48a86951d522dc42b98a328d031a044ea4a6194c23bc42b98b8294c315e42b58b9294a30f2c1de87ad0b121fca4d0c3f31c69245634d8695159638d41fb8c248957298437085071342401a1dec0150779105e37595d0877b2b2c57d8a511cd60ef448a8417095529461de8afb1596294473f83f718d2105cc7f4a51877a2bec5988915082e0fcc6c38b370ba2084c82b491596622bec1f995b509021a061fb83f517990ef657d8ec115f62b2c1de8bb31cfe3c6c1f98f41237236cc4969041118252521decafb14a22cac59083bd1702245477743bd8f5a2bec5958a511642161c1f98b990ba21a041de8b3697332e446c3821307a60fdc896824318852c865658b5d1c8a39545908d510d030f4c3404b579cfe0fdc63446818a2617443c69589026e30d4a6a8945117e1e54465868095232a447d74b3195f62b2c7194b2b95f61a6c5658e771b561204a9b4b1f87ee3112585c3fd196d2bee34d8695159638d47618edd16e215ec10983f72496309449a838911d652c4c5b8eb695972b041e54ab9afd21a446a1871701d208845114aa781a203542f84a9181a2612a544c7850a461dfa525c78515b2292a538d4a71285299e224921694c70bac18c47f782a61fda530c6e120ed28c60a588c68fe75fa434886e10a0e5b643f98ea4944f1e2c2e6921c943b1d649a582d49437018cc1b469b85461ea434d4a0980ca16aa4facf751ab9275660783fd196926f61fb8e38936f1a64b2586992e750f2e3d680d90b2e0f2c3d6875f1b620f2c34c899987e638e24b9c87d09ea57424b7c5d10ac524562e883bc91d33e146be43cb87961eb406c48898bae1e3c8dd88cb220a196c7c147f7829600ea1e5c59715121eb41e580d88e3f5dac6bb43cb87962c7c3af98c68d370e2458543cb87963dbc34b8f6d0d36165c735469b87963dbc34b8f6d0ebe12ae1f98d9e87970f2c34d84ab2082054478b8137175e1c7c79e475f8f520e041e9874585460f1a390c4f51eed1a6e3d680d9079636bc2cb98e9079712ac34d8697208204dc0a883cb1e263cec34b8bad0e3f1fdcab443cb87a60f2a34dc4ab318e1a5c2cb83892c1a0fac7a9819d140a3cea2cbc3d7189d12ae2cb8c67095612041fe8d148957165c2554169864e05a22cbc597184519264cc8c0e8b2f1a5c2cb83d309020f2c1fe8d108b2f1a5c2ca83d7189e0fec6d5459587ee0fec6a843cba40209ec240878707125fa434887a905460f2c48a85a1118e11045cc456f82460f2a2b2d7e91419146e2e8856f136512ae82a8c66889b37241f98d30881726f46e442fb881611340dd85951b621a6417d83b787f2333a17dc40b11d211340dd82fb0b2a36c434c85971ffa1a6434d8e9d01b212ac6d486270d323b1c1bb878b16ea1d148e78535125a24ac47891bb10fe232c2888ec71d5a5f440b585d10f2a146c2248565076e10cc324469b8d32036450483fb185212ac6d486270a6a144c75645978376102c1af844d0b2a36c434c92d71ff9165634c8ead07ba562454f8ccf0b2a3b1c09b8889125a23041fe94d51852054474e4595953e25bc34c8ccf005a2542205c71f089a0bec0dd840b0b2e1654015801b004e159c3af45978b2e333a2cac40b002a0bec464871f089a06ec2ca802b0b8a1e149a44595805624d4475892d0e421654aac45e187f260aa2cac8d913761b6c2f083f91aba52ac2248a711ac214542ca45e1937633042f0869b29551c8639086eb0db6472c91187710d1a25cc1fc8d610656357a4b9ccc50656330a2f0c78b18fe2c64660965b1989102e00a88c9125a23c422681bb070617844b9840b1dbd25ce2f0801505f6232438f844d005a261c4b9498987060f741f581af1b1e21961148864930f24b448298890fd525ce66683fd184d25661c1920d07ba219e13d864b87d65624311c12502ad178600a82fb119224d4475892b119624b4478871f089a188c6f38ccf10ce3a745ba895107061714a2f815112b2095475d864b0892153c75685670bc1219e530886692a30ff461448678db65244763987529563aec34dc44914e1188e31186698db64ffa311c69b0376005417d88c912661fd438f844d0f160e0c90682552392188c1ee86db2922005433484f70e7e1bac34691dd0b1a26ec74991888d3706ec00a82fb119224cc3fa844d0f161b6c80c8383241a0f7412a95892a3e3234224966b0932) (q (ReplayFast.packedGroup 6 0x746f186971bcd0a7e74c86971d39057e00e815f0f5a0a7c1cc82fa89d7254466743cf87ea38ca1e1cc2d07fa334a1dec6e927fd0ede3d297c701e21f7c3ee81fb14c90ade4d782b6874b116c1c287f687331a44156c62d05590a7eabe815f82be05dc0af829f04fa057c34890b086f71ecc49688c10dca4044a6d84492ca23aea152c27d21610a7e0af829793fa00aa13fcbd310be2452121c0e306f505d61fd8bbe82bf005400e87ad05f61eb40af85670fe63ec20afc01d02ea1b8c0af8ed51d4e37841218e33080624fc2e485d71d6a0fdc5428c2284875fa43488d430b321bac38b851b14463b041108cf082bf05d4371801d0d22090c0af827f1d420a5c715427f803a05d4121815f04fe3ac47718e3d06c6144c31385351ade0fdc13a847b185909fe00e81750486057c3d68e0b04fe0e4c3c385890f6624ac8dd829f036a63ccb348e93282238b42b18e30853f1ecc49591bb125a230414f8a752ea20fdc3f98c20853f38b4602909316a509fe00e815f0dc61a4413f8297a08e1bac3aa427f9c5a351c71b8513052d057e6f58dd91bb611341c18275074a2d0c09b8a2102be2fd4c798ddc848700740ba8e0b2fd21a441b38d430b321bac38b87b3125a2414121827f053e3a6a13fc2a51d623b8c54f85130c4e14d46b74243803a0a946f5417584fe05d41218681071b1c4c00d424382ea27141ee824312b10cfe49c91f082eb09fc86a827f06da05d462a427f804e09fc4ac8b7c854b492c49a88eb125a24141b197e90d22350c2cc86eb0e2a1c5c27b8a2314be080408882dd0c122ae4c7c8ec4853f63e416e8a5e84ff009c015426f87f2407a0bad2d70035052669d8dd0803b5fa434883bd0f0600743d38175029218bc36c8e691742118c4e1877f206a2b620a4c175077a1e0c13786e729960ef40ba82c904de1a4413c86e70cae118c5d082731d1a1eb4bf4858b02922cd2137c01d04de0e3419f426f82ea0ef414f826f2fd209fc56c87830d220eda14fc38d077a05d400e8691054a0a7a1c6c3bd02ea0b2400e87ad2fd21a4436f8b9f09d62e8481a858b0aca05245ff4175803a1e9c1de87832fd21a440ba862f0db25a4c734903507320e343bf812f19290e663c1887a82eb0ef4164817486df1a5c6674341abba325214fc7a70fbe1f743dc833b053e0d040108a1b25f60f3a108d67f16e905d61e183bd003a15940ba850b04f208420bac3bd003a142cae88719073209bc13f87a706de29441c681751929142e28583c3003a0cfe3d387b90fba0cfca6f450b803a1e9c3ef83bd0dbe574438c86912c6a1dec3bc9035073231ec528864f21ca0dbebf4869106de142a327c3bd18120562275c3cb0f4e5fa43488399224613ac074421184220e2a2f6c459202114363728650878700741de97b50e4e05dc1e1945129bd0f0e00e83bd0d221e9c15183c3307d0d5e1ab8cba878718b41e1450b949652d21e7c6530ef61e9c1e7829f0f7113ae1b7850d296911de34b8e3487331c6cae842ad88ba404200ec01d07320ab41de87830d220b24285838a876f2b1c5db438b9ad61a5c6b342b784fa13aa00ec38b056e1a5c1c98399077a1a4400e845b176e3aa476e90dd125646ec43183b70c5e3ccc53543b79dba5a0cbd78476803b0e2c15b8697077a1a44734801d076e3aa476e96830ae626cc2eb8477ac1a3ada1dbc3bd0d2239a4444401d877a0adc34b839307320ab400e438b93aa0ada00ec8630d2239a43c197e90f5218b415197b50bda2e8c152864f2bda32a4653838b006e009423b87cb01d2007419d91fb2556423a15bc2ad077a1a4415b862f1e660eda42fc39307f22f4a15bca9d07320ab415b8edf1d5a3b9c37c857321ba26cc49685c90bae241475d8e7309063e6a15bc2ad10be0e641de83fb18da0fe468e86e704f2577c0d482b68ecf149c3b3485f87320ef43c186910a1718b42f68ac717450e661cc885f14ba142c47283bc8a17217c1cc850b14b92226156899c90bf0ef41568a1d07330ef434888890d2e2b2c530862f2d263ccc12a885f0c320e641fc8cdc90bf0ef4348885f14c32b2c44486970a16186453087b3125646ec5908f1d1e423bc437797af1dfe58345844b2194c218643d9892d1182596c7548eb7212658346124acb9112275634b83bd0d220fe44ea862f1e66239466549d5855a0ef43d6967f133b1a443d4862d05465ed4bd48ca7006e56da1ccc13d0af20e62444c3bd0d2222243178f33055a0eda472c69110bf39a4317885e91130ab447283bd0d222a7428588890af20fe41fd965b13aa31b4b068f5c91130ab42858729153a0e4c78f8f2b1e465ca477a91b90a3615cc4958f0d136622242e48f03133a392c1fb960d187526761eb948502b2107c4ce4a9d855a2dd2285c2ad077a1e0c31682a32f6a0e242854a5d8d2e0ef41648d66943b0b246b54a09871253a24eac78d0f6624b448288c1027a44ec1cc844904aa195c32986e70ef634aca748d2293930fe41fd801b179d24561fe8bec90f70e247c4476784fe09bc01d43998f6624b4460887b0ece0e62488c6e714b913aebf486910ca613ac421c6310c661fda285c7a9194e00a47aa42a58c5a1ea4bf48691307e118c22d82a489571fdc36542ad877a1b7c3488bf1077a0ab460489150d221e0c2df94bf09550f0e22c97a8877f01bc82042c984fa) (ReplayFast.packedGroup 6 0x16dc29381250b421eb4249858b08ae151a0cdca9f01bb0374155900a832f2c041fe8b1682cf162c68740dd855628e413a949f026e0e0c0bb82f705560e4c0af87b5125a23c44608905057a06d423980dd11ca17741ff95a92aea215c224804f04c208ec15d944081bb0e0c24082bd08e6057c13a87b5126a23ac41b892d1182527c09b8177055603740b3907117023c2428f8df282cf40645c88f371112380a06ec275293e406415e8383103e0a7403782ab0f5a1204239858702be48043da893511d624b446088f126de04dc3c380dd0f1e41c40b195a902ce37c45a28213243662c42e485b51bdd059e22487b5125a2304838892b2376059c5bf975117161e943bf84430d61059e3da8935106e05ac1cf8197222e106c03b82cb1c25058e0af8f0b1bee147c5c240dd84ea527c80c82bd07061204239828102be1ed449a88eb125a230409b82ab1d56058c7008ded168e35fc71f80dd1bfd058e13a87b5125a23c4ad48905289e55d4a4f90190706207c14e806f085611cc460813702c655acc798ea282c71e4402787b5126a23ac41b892b10fe3bb453e8b7b0426486c3048195033603e4269816702c6399c6ad87e7080208f41d942bd82be09d43da892d1182527c09b848105560af42b08e2d20e2301c7218dcb16aa082c1cf45dd9cde3924a6a8e588ac323041fb8a7520e230cc5fb8b050a3f084c1cf436f987241c462342bd84ea0e0c80c817705561e1c0af80af2b3e1a3c463877f0f4a0af42b0836f1cd6303c72a8b5d0a3e2d5a2b0c15f1cde304c7448b611cb2147e2e88600857b1e1c1c1901904ea02bc347959f118e1dfc3d2815f0f6a24ac8dd848102ee0aac1fb82bd06de31645fd8c432ea22d5a1b7d01904ea0e0c057959f118e1e1c347877f0f121eb42ee84490b16244a15ecbfd188e31ccba88c5c85572624155856705de35cc5be42ab8ebe0e0c4c487870cb2057cb17851f054a0dbc01689af105e206cbe98e451caa2d746e887af0a2605ac4958d57119604dc8418561293e562423384dd07d60b1415582c3057a53b487c89c113f2440240dc3f519b62c8c6508ceb236a1e440b588630a2624ac68c88cb13390dbe152898906de1a02152c69f05490dbe4c487872c5e24244d0851f0ebe0e0c0af89b32fa61ebc6e6898704aa0dbca4f893f07d6049440d81b293670fd41fb8bc7177e2f148da85132f65147e1c1901913663e64a2f81511b2a0fac0d4851e936726245be49af82be26ccbe98e791c9239644d787ae93670fd46518cef1a26337c8da89af8d3e18b4496987b1182299a4d0c9a119720ff460949a187ea0fdc5e840238eea008a4c4c7872c5e05dc24082fb8f5a0bea1b0c6e901560d82249c4931311138e13d8061074d11de8428476870b0e143fb84e313952676c4e873892a31bbc53f486790ce480249fcf290e7124e63d2852707ba1e1c90683a30efe09ec518452787ba1df429385250b41094e16e8252922b61dc723482f975e39ec78b8f3d23720fd44968d15118209d44a69568853b0a7441740dd8b920372444c2131111239672a90711c89222630181950b9205ac2da8eef2ad63cba43dc94d20e1218e377904690bf05ec9b785272d0d20be17582528d1f1a3c56c481b8f4a2aba3f9cf7f07fa2f7c2ba8be48f8f34e42ba8d328f6731d41fd8af08eab2c7c72b468f85d61a3a397c4e90e5d19c62c9885c8c9302b433845958b2a1922393c1af0e3616bc3be8f288e3706bc2d8464f80ca16ba1c5c78d07150dee09e8b5086df0dbc1bd45658aca2f3c1fa8c108acb0fdc5854563870653a223bc15119ed0e6623b827b04da0e6228dc3f91ad113ae01390d488ef0e841d3814d13950e6603789cb07450dbe1fb836e86f730641fe8cbe86df0fd45eb42b787064804a2883e8853f0e14417422587f63e2a108c3f9177d057e3d697e90d22057c112851b01b20e643c882b70dce09cc79991db0ef618c42248211294204dc3fb829f0af2496215bc15f0a360e643c882250f5a036434884eb04220adc14f857908ee1a5c1b783f51c7249743bd837a88ef11dc66542b784fa5fa415b44779db2158c1fa84768ac71eb4c3f80d889d7146c2b1869709d5158e0af87c68a3708943c3815f0a36158c37083648ac708942b1815f0a361a4413e96350ef649745be4563844a057c28d87c70d2a2f0228dc01d0d22142e371906d04ea0d8c8d58ff887171e3c3c88e04844b00743d682250a360bec1c585f50a150e2e28d815f0ac60e2a285c15f0a36142c1fd838a8a37057c348851b1ace1a546b2865302be146c6b386951aca0894bd2802a8a3708943c2851b0b8a58542b2451b8d2200ac329815f10c61a5480b422582be00743d6851b044a0bec1c5827907f6142c23d835f0c9e1a5c4cc464f82be2682112c51b02be193c1128d670d2a30246b242259812057c3d6869106c608944d086953189193e28d86e302be1a44431869506c6193c813471784f211ea38ac783204508966a18599044a13a440d95988ca71b8c5f8464f84f22fba28dc15f0056006c28d8f870716359c24886950dbe359228dc51b02be1eb42b2829f0af208422b2c15f0056006c2e097a3169e1a54c65451b82be146c7c3838b1ace1a546b286df06ca00aa28dc15f0a36158e53583f906dd146e015801b0b82009cbd198ca8a17309434b8c288733))) (q (ReplayFast.packedGroup 6 0x23045b08e591cf2424c0138c128293057c78a8b851c923bcc78e94d704aa009ca4f8c39026e439a056c06b1d560a7403580a301ba3a6c0af838b0f5e02b449640ffa38a527ca4a8ba6815b09d4460887a8147057c03587b5125a35a414e82aa80d70a740af80ff00d6028c06e838b0f5e24b446080ad04fa052417c8dd8829302b40af80a301ba0e2c3d7892d120a01ac373814903310816165847a8333378c6f3829930120d0c16e8f9e82931a9c28540ad82be028c06e838b0f5e24b403582fb029202b420541498dc60d8c6f180151bc2355437c8dea814701ac14e87ad0b1203fc0af83e50f6a462c49987f501461a7c35381491bc6325c1bf8de682931eb42c4815f23161a7c353827902be1ed449988fd07161b2c6f140a3853a01ac05182ff0f5a16241f28239015b009c6f040a382be0a7403582fb0f5a16241f2918b0d461b8c1b1838b08c609546e6814880d703fc0af82050146037405683f519962c64661806b199d02b611e86e7014609f40cc8791015a476c32884490ef6123c92c40ad81fe0fdc0cc82050146037411e80ad236a24b446082690dce09f4165831905ba21ec6248f4b0ea902b63c880ac84d309f41d38ab7296502b613e826304d20b2c0564263ab2a1b9c13140ad866e244405682bb0892253492c4269874e52cc09b844924b1098e328877b04c5028e102819901fe46d449987f511fa1e4414e87ad0b12057c1f2918b047a1a7c051815921922c3c40a837f0da64512051d8c3053a1eb42c480ff07ca08f431f827922920bdc0da87ad07ca16241f980b3213201240518e1904d108f617d8205847a2df411e838d040908f610280dd01fe46d428586a7047a0fdc4968905002a30b42b18c24847b081413a8199236a24b446098f3293e04dc838956b1d4508160cc829d0f5a16240af83e523161a9c11c820509d508e60ac90c9034732cc0d18bdc840b0a743d6858902be0f948c586a71fe219242e3874d21c2435c0d0419981fe46d449987f5053a1eb42c4815f047a03740cc8205051a05ac14386fd058a0b3c16582b90d5a08e48d983f50516337211cc39305ee1b9c7cf82dd11a243c487f90f5202a08e4192913701ee214442a928d10e60a4c7a5834c833303fc14e8281033208f41c68281847a03743c380ff236a24ac8dd829d0a161a9cb178e911d2a5d4400a8ea0847b03fc8da89330fea23f43c8829d0f5a16240af83e506720d241408159047a432481888150da60a2a140c29d050241ca145c37f19810a0614e80ff0f5a0f9419c858902be462c8da893311fa1e44140869f04f20a2a1a4c7ad0b122e1c1438ef4851723a41f9828b1af10a0614e87ad02be0f948da892d120a23c4140834886730a743d6858902be0f948c586a7263a057c3d683e506920ce401343498f5a16245c082871ddd0ce68da892d120a23c4140871e85f30fd4a4f912f19350a9e3d28d3c851f0ce415342059dea3bc41bf8f4b0532081466a428d97062e1c1bf8f4b05322c6c102c2dd068609d49b5419987ee0fd45e2406b82d646d449a883712661fd447e87910c520a3c332837f1e961bb414c90e90cce0d24035828d10da0b84102886b073e0664400804124c103fe6e4829d0f5a057c2c480ff01ba0f948c586a30d3e0bea07fce2d16a60a74be9815f0f5e24ac17c87ad0b1205ac14386fd058a0d2c356863f1c6a0e4cbe987af12661fd447e8e3901fe527c9b790f086971a9c1a546fda22e05f49b78db703ea4364821818d227d0d2e3d7892d120a38ac2898e35189a0dd400a94e91c790be63d6858907ca0a1c5aa8b5f165a144c37e42878fce36dc5174263850e27b207fc629051e3d2c376829921d208ec17c80ff069621c413147e7945e05f49b781f515f51d7e353983c8e3b0fdc5ec461d9ca2187237ec629140d1bee1fb83f515fd199631486fb08d61992147c6290dfa0a3a365c28b1bcd0a7614e86cb318617143d68e5102a2602c2a482fb0e26162a383c2fb1c721b4e13c828a8d9732bc14e468f84aa118e18c831f23563672221c27d062f349c81f88431fed0a765be871d0539084e60a821318bd0a763d6844307ca0bec14e838b232a314c13c815f0f5e24cc47e87b3051718a47a586ed05320b743338343062e0a2c6ce444385f609e4329845b08c6110c2a28fe68ca7567c15d83330ef602ba318d5950dce2e84139865708c612aa1c2c77d07091826353865286e31b841b8460181fe418a1d9c0fd07650af607e82bc8bdb16d46c645dd802a3b522dac6310bd916562928d94839f073c2a0815886a30f641a84561afd2297a28fc03f1a1513ee194901c879b07a41e6447381c6339a221d5950d95106e0c8870687ff03ec94d411583ca0452004c1eb00110996ab38264876713449e142bd83ca3c9215dd5950da50ab6bf48e1c85570fcc7248b611b263962140c6272b520a04aba429d847a171414e97a30f0a0a7411e87ad03360f940af86a32316162cb3484ea853b090c34f82ac8503112412a826193d22e3435842438f5a06ea11ec19b047a1eb41f2815f0b12462c351869f037508f60cd8bff03361eb40af8177232a1ed449688f10b2a55d4ad4824304aa11242c586e90b8638a44898d0f193a10ec11e42438f0a21a211ec68f00b25d9a0cdc19b01ba13ec06e9019033625641ee9589070648041f582430d8a) (q (ReplayFast.packedGroup 6 0x65c07383530f821dd4ac490190501039e1c19589240209ec07381970b020d4a0cbc3832b12480413d83532b124064900826d032e09ec56c828180e21fda0ddc1bb159d065e2c48383299a03640cb80e70b7a0e0ca6680d90f0e0a04a5f832e85030e0c17c920104f609f413694cd01ce03641f5832505022502192d589029616f480c88210c1e1acc3e882b6850306ec71d8de908063ba2073d01919da039c1c1886681cf03641a4822f01ce0e0c15b82f901a60c94140833d032d0a061c182b701a60c941ad828112aa0b64355858a865f010ca9140e786920e0c9009589056e09b413d814b0fee034c07180e715b202d4197850f00e2150c24b84c285030a043d0858a86b31aac3e24349a40209ec1c183a306920d4e0ab834d824a0faa0cbc6fb032d0d261a486d727fd0d26900826d04f60a6431d8ad90f0e0e0c3bf803715b20d242db849d0e361f442f984f52cd50d2601b832f01c603941a487a10e6259aa1a4c58b00e10cde07180d106e50cbe0d983ea85f353b41f542c1841e2d7a15dc49927b90aae47896c6855362842d6424b9c3e1ec20cdd38123e2014c1d3418784d2061a0a9c7871a4103663c380d907ba521469040d987ba256406c832506d6042421440d992b255f49008423055209b412584e302a6066c06c89590f0e0aac80c8299006e10d415d83830bbe1eac7c442bb8f0e40ac34483a30a8a1b04a2a424ba402108c136827b01b22564125809709320a62155c2a90515092e95c80d904962562145d5df050757741e2424b8db611020cdc19b12b20be480c82ba8337480406c815306a6256413e86ad20320aec4ac826d04f6406414c80370a4e0b0406c87870b1616f4a478865085211349b18221073a1f44362824b088e1b0c1f7415392b23d3c06cd2011e9240644ac80d905f20aea06cc95903360364a6490190a4d036654f819b12b216f4226828b0b020d24155827d02a6036419b415392b209b40cd85bd089a054c80c829905560a0c29f839d153e24e423182d906b20d348ff832e88c709b4231839d055210a41f784930d65118e17a80d301c6039c6c7433785f60cdc7704349850625640cd85bd089a2a7c14582ab04fa16041a4834ba3fe130a1a4c4750bee0d241a580d90e5209a48d191a12332428482284d10096575a1a4d22129bd0aae0cd861708490a2e95c92d0833748044ac957d0336118c155827d01b21ab4145419b953e066c23197970691118e155858a851700541c78729234e09a614582688533272c14c444da27a1532220c5c30991062e8ad818b21e5107e73389f301da425a205c2fb16ed0f7e1ef865d0cbe460a1efd1550cb6458205ec0bd0d9d0e960308464873f00dc0128156871b19cc418437f81a6038c116434d8c6e1a24899844686970e043d483c6869330ac1fe8cd0849719cc220824b10610d1e7498e6320963b2a002c041007e0012145d68305150ce607a821a866f3b9400a8ed31dd2130c3778d8112a10cbe9ab84c2864b4e048f88153074d0bfe377891e85f3150cac442bb8b86149c489854908ae052c1c285a0853b12d49ff42818f0e40641c19589053a0a02155ca9f07be108c1ac82b6853b1dec31b863905331fdc1d1428d8fae3abc6158e9f1d922ddc6f4820b2b2204ec41c428bae6a3b9a143c3a10746017c8f742838582108a140c53f0efd09a6b7f8ee2847b1e841f0979884732b4430f4209802a35ba103c91d016a142431041c987f6302a06dc6e3012a024406d831a83331b948e24149a89e2d64a20832f308101ae01c836316661b8c531404380d6010c103806b03322d84021856702920fdc5864199833201ac64881c8833301ac02185791d36010c0358567033235a41f981c980d638da0a4c1991f0101ae0a4806b08150526021806b19c2010c2b3806b03321132035c06b02920bbc021414980d62df40e4814900d6010c2b3819907ea0fcc58a41c980d6052458b80430ace0fe45968199032d05260218567029206640358b7c8293010c2b9806b0f5a330c1fc87da80d707240a4806b07ee2c0a0e4cb5302930524021857900d629e40a481c90085052611c80430412159c0a486e705065654318868b0ca60e940a9845b074212ac1658a62829308e42de8149041108e6021857b00d628dc021857b1c61082659a806b8f5a010c2b3806b03320eb20a4c787029106662e2847682c70fcc6ba406b808601ac3d683f30fb50526b0a82fa80d72d4c02181c9008615ec3d683e50f22057c0a4827902ee01ac3d8893311fa1c1c71a41498f0a38c4b3482fa81ff082410940dda3fa0192056d0e1164e0682051c327145901f6587841f170d01ae1f283630dc6118a021c04300d63792021c06b0086626c02180a3015a01ac14e8e372f1a09f40af87ad02d6162414386fd0d4e0b2c6668edf293e0d1c9b790fe8087028c056827d02be03741c5806b0f5e24b4460829d0dce058c0218e59293e04dcab58f3102921e1caf94043853a01ac05180dd02be0e2c3d780ad04fa1b9c0b1892d11821e1c3d6858901fe0bdc0af839302d60a1c37e82cb059e0ae4468901521e243fc87a80f7008644dc42987ff00f9058e3c3815f170a3924779949f026e058c1cf8209092230e20a4c3f7188d02b614e806b014603740af838b0f5e24b447880ad029206644d08027317906660af87af125a) (ReplayFast.packedGroup 6 0xd6e1dc876f0eda0d6a1b2c1b729610d6e34694830dd623ca0c3cd9b030e2b721abd017004e35921a9c3fb16250d3636b86a31e990d061fc83408693320c1fe8be086830fec5eb406b843e0fe44fa4031806201aa15dc63b057501c62928070867b13d4420432f8d2a3dc2124c027049101ce02c8072864b03f47bc420f882a083a070c09501c10c5e049898285f3009c01542ef84a20fe41fd8bc8840b08141fc9716840b08145eb42db86ae03a216ac2ed1d0e27ba0c3c2e714463d1c69f8719030e41fa164cc871906281464242b78ad643aa152d6650cf6024414f428d8f0a0a3214fc2ed08be0fb469a84ef12d50a6677d8fbf144d0a3e77d86eb1a690a3636e94ca84731eb411c428795da108a141c093012e16ba140c0f320f109f637589b484f714ecb28841108262c1a0d2c38929be48840d2427583ea0f12138c6f325f60f12136c7a7112d098e36c8ca484a73dacb288f2a84a332141fe8be284230fec1084243884e481c7a38d3e847b08f45f24225844a5a9211ec3fd07f6321a11cc5e122d108161fd8c9283af45248ad918502e640ca0ddc6912d26057a0d3cf3f1ffd054e7eb8152830f13a427387e082a71c9439180e882a31b5caaa40e381c630bc28c8c3081c714542898c40815f02bc1d082710531020e3488e6902bd00ce07180e511ad009e041802730fa00ca041c0270f460e041f083c707aa0abc3f2406f85be47da013c0830592120401380d90f0e01bc451815080df009c041848100dd0546016951c8107020c019c0150065020e13e92012caa09440a88083040a006a0a8d6550886009c1464083ad26098c00d406f81b201ba013c083004e036424080430dba00cc13a878721de1c341b1896d0eae58a418f408381b2009c24080830485051e2f481a68107009c06c848100861b7449b827505025a4c22c8461139653341658911097a3f9a013c0270592009c13e80d900863f5c14096930c5e116423089cb2402527c15c88e3069a00ea013c18701060e040a8920104da5ba4ac483eb024a406413d803b004e397c3c386e10e260d940a385b9092e14ac0a985aa830f19a43d680270e2605440c38083003a161c7d8918b07020abc0d2c28307d5065e0cb907a833700ec24e8886830f0544900402782a2020c0138d4b030d009e01380d905dd009e041838102a206940a88027240209540418d4b003a03640cd402781060e040a88027034b1ea43a2402781060e040a881a5074209b412a9041026e036480c83bf03ae007411c8027316e06ec49688c1051d08e600e82d70c321ebc49688c1051e23c432394d70ec6230429b891483af1e9c1a095de83775694ad78f7c834b020c1c08151034a0a8c1439460834b0364041801d02a2480412a819b83361e342b2419b83ae1eba0cbc7791931020e06c808282a303641e9808380861e1c0cd803308720bea019c197010609d4019836308f5020e0cb80d901060f84a2b8150832f061c6568032830f03645be414787d65ba4362406f84720fd40d24033854a020c1f080d9056e010c0198e8b1f2e389c7c8894b1f1a5d543148943120a611ca2a403381b20adc021808307c23ba404183e1032e0a94019827d0cda4064a4f81471e7e0e0c3c394f3037608f40c3806e8377036404183e1006609f415b901905aa065c336949f028e3cfc15294f30086252c16d81bb04fa19b480c949f028e3cfc1c180d9008617b43c987d5128e1fd44a1890504fa0f8434882b91c42349422c980904a601ba0ddc403304d065e16a80d9056e010c04183e1032e00cc13e949f070606ec030845d06a508f61759454837700cc13e8317056e0364021808307c20a9416a838312aa06ec17c8403047906ee019827d053e527c1c182b723b61b9c1f5862300a606ea17cc03304fa527c04182b701b20f8415282d507061a4416582f9122201641a942f98086252c16d9545128e1fd47108cd085b7010ca9742a5854a00ca16ac0d9056e010c04183e11c750ade0198251850209f4a4f838304a201841c18fd707d6049422c803a85572cec3a0425185e60fa20ebc92d12121a04155856483770b54be583e8834b305c1fe8cbc830f1eac993415180862b3a0a6d4bd270e1b32019c2b704ea527c15b827504a2061c0dd85c10f0e05440a68147074a00e4019847b0dd202cc056835523be075c0d282de84a30adc13a949f037603640418187056e515c021839b0c3a17041f0825131e6102c7748de91d3e3af475785d711990ade04183e101b20beca91423d87ee30020ddc0d901060f840c3878703762b3a11ccbd507ee32f20ddc043033716fc9a4418781060f8406c87871a4206ea0a9d4031521020e0a9871304720e0c900958901060be4128827d299a1e1c11e82b701a6066c1508b6f0e52061a11ec539010508e604180d9047a0e0cb0192012b125334a2e936f04a208e402182b701a60eb42c49381004e0cf45d8423982a608f4041960307065174ac4825120320e6416b936f0b12102c19e819b2da208e216bc1ad0b7614a424e85b0851f5824ab598d682a7054c041428184fa0b8a132c0d301aa1cc211ac03f2bad065e1fb8c7882970b6c14782d681cf1b6c11a408381ce066c041814b0706192a0a5c0e70336021406880d307064804ac483eb07d25334136814b0366099417a40e787064804ac4826d04f6))))) (q (q (q (ReplayFast.packedGroup 6 0xe64056815f0d2a0d345a740ad815a1e141508032815b00cc2e380ad02ce1ba4ab0946723da1dc457a862b0fbe1c843ee40ad8c7e1eb401980df02ce05140c385c7090e087437480b306be5c04acc825504ee09ac0d081bf119224b447888c12aea35a433a81371c4a07640d481ad05e202b43208d030e5e11242c689bb2a3e2a5c12941bf81661ba4b80835f05ee10540da82c50586408c7f78fad1fea3ef41938e1683430e1c16285991cea350a0c3c5c7090e088c10e86e901660d7cb80959905d203a424a86b1034233c4b3590b6828b00cc0b380b30b8e1ba40a24175853e12fa0b3c16701be006c01941678732037c01986db2446171ca5f87710e6a1abc0da87ad06da08e4387858d1fe23fec7f682c505720b3c7f08fe51f56147c07b8fb9257e02a47f482f106b649b20a2cb972e01037e1cc8b410065032606480de81c71b8c17681d48067009c0718145006626da0a2c033008605142cf8bfe828b038c34a80330f65038e019804301c62ffc2e78145114e1eca0a2c2ed0cf602c4078c2bb0559038e019804301c603c4ba787910f6224cc3fa8bff18a60bb415d81450e820d0ca2c831707d905165ff86eb0dea19843d940f181e20fec01983f317e503c6019871d1a5d038e019804301c60b5407180f10066010c3c285c305da0aec69a945907da1d1c18b40f1828a00cc07880e30086167c70f87b1125a24d447581752e9e00cc70f87b1125646ec1f9804303920a3c0b3417591b223040198a011316353c6a48d4d06ca2f6a0b3c3fb18190516019804306e6038a078c0330086038c2df82ed04065852071c03317fd032617982ac8067009c019815f00565fa4176945905760e446cc80b1166619ea019c02700660ef4064403381c60fe4019878f0f22326a019c0e3028a00cc06483f90c4e1eb43d8944b239224b422483fb072a248c0b38bc70a322f22071c0330192051435782990f5a0814be3819d300e1ec4a25892d089223640b3823d06924bbc17740338192170c3c291ed01c603243c281450d5e55f41db80f12f8e0e2c01986c5191e3c9ca2540e385320812064c14501c605d40df818701921ba431381490f22070c8e4414987f62fda064c2f70c4e08443c883770f624724a25892d1256097c12c844b120a248c43f944f0a2a145c6d187e9029221ac45784890192136c17086b884231ba431383fb17f215d43fd81c384aa0d7cb80842706fe090a0c3c1bf0dd205d4071814504221e440c387b1038624cc6be89d90dda1bacb4c8d78830f1e443d6818704aa55d447a893330561eba0e1c6e90c4e1ec48e4892d1266095446088d906d6087c11282510dd61f743f087770ed617241f587cd1af606742dc81c32a4a53546c142518f6224b448289330c4e276435c82dd07d20dd415b8d8a844b36944ec86eb0dda1f743d28da0843f1ec449987f517ca2fb44ec832f0dda2fa2108c6e90c4e1f1c3da89330ff609541b58d4113b21bac37682a70fb906fe0a281bf044a189c108879106ee0fec1fc82b7178d05d60718145053208140ba973d0dd20bdc313829904521e441fd89a9135a30fc8e487b1289614d412f8259125a24cc22585150a2e0d7c48287e90292446c4804175853235ba071c25101e25fa412b825101e206fc0a2862707f2087c1fd87b516b605d4071892d072a1e44491425184a206fe14c81be84af1a143ef84730bca178c16d41bf8c7e08220a2c1450dd24ffc0a281bf04ae0a64164952b04fe0fec62e8c3917fa31bc2ba87910f6a24b449988c10fea0be4197c7390f4a17243ee8d7b0dd60804b5c874084ff0a64164952b110a09fc49688c107f60be6635832f06dd0b2637482990b7e1a143e68de50ee21e443d883fb125a31cc46c87df01e20fac2e48c5101c6290213fccb10f69095e16a825185325c6a114c3fb180506fe0a28d69037e0e620a8c6e90b7e05443e641bf8532128c6b741518ee251620a2c1450cd22faa0a2c29902a208a40a2820517d60fe436d83fb044a2f2c2ba87b51b5a24b422488c111b20be412885151afe5fac197848318c62f3a0a2c22902a20a646b48145177a324c6408c870aea1ed46d6892d0892230417c8c851afe06fc164414584521fcc14c8151045235a410286db0f6a24b449988c111b21fd41fe823d04fe08944be8bd912f252ac3c8844905f22f8c28a8d7f2fd6120c6318c8b0c4a3a3c491825706060df43a18145115e1cca17cd7e90b7225d47e5921f1a360ee42f381070ee21dac31580e884530a6417c8341040a5fa41148d5286830fe417cc2991ad255ec10282298b7e4d243b587710db60fac1f4862b0fbe1f740fd94150d920b7c114806f0982598c21341518532054417c8e4d053210e41a042f99ad210e41e1415185f23934abb829902a20d0217cd577053235a46b781518a0e0be40a882210d8d0be64f185070b7e1c340a88cf30bc60dc41ae80e885334b84496829905f224cc478957504aa0e641b5c6e906ce366c56e890105ce02ac375907f1a86141425c874d0ee2288c1adca0f07d50a6601382991ad20fec6138299804e0e64015835b06d61b6c1b393ff25c224ac8dd829907f6307c1478c2085334b8449591bb0f5a60ac6b082991ac509f677d827d2b390e6631f82fa86e7126c22f4251af0209421b5c5bf26921dc4a2c802a86cb15d46bf83652ab9) (q (ReplayFast.packedGroup 6 0xf4158831a80fb009c0ac822f12aa052c1f2820f04f601f40b980ff16c5083e0ac822f102a05cc10782c084f70a8c22487bd0ace0b74c048907118609ec98e42a382b208bc9738ba902e742b485990af02e640220ebc35f062d06661de86a90f06075c0cc858283af05dc0eb862f0d521824373878306620a8c39487cd2caa16e47d885eb068e4692151c1d70ee61c5430481770f0647b42dc847305450cc60eb87730dd61f740bb81d70c5e182413441d784f21b9c3c1833303ae0c5a197c07d162220547a592e6863742e4869900d02e642f218bc7cd097a0c7a0ebc7830dce09e419996551a4e1f3425982b5059609e416686a905ee18fc0eb41538e62054c39641d78b063ec40eb42ff85ce0c6a155d4c7128e1fd48668f5105560bfa0cdc1b103350c0e1fd8c2a85f30fcc0138d6885e3203c1fc8d1685df10bc38291c701390ba62a18b9485cb359c3498d6485c314f423242b388ce0b8416682b3057e0f7c8a5915f08664642170d0390cb6198c81b82b520490b6e41d93ce807b163401e42d58712279401381a480df58e40378aa685930fd41fc8dc901b234c2161c68f019d0ae66b79791041106560ca8ee5058638e406c82c905720bea164c7830592265461442cfaf6a010a164c3fb1ad603644de4195832a30a41648d37032b0654768878105410b2671c80d918390b1635487c48587009c82c419596ea0b0c0ca8223133106560ca82c91bce0b1477381951d8e3a74c0f80ac832b0b5474e82cf015a0b14773819520c2379a0cac56d027a05ac6c98835110206545558201084a38e216ac2cf0d52234a167c0271ad60f8c4cc42a385461ee2164c3fb18523ce42fa86d900350b160138d6b0f3e005435495a3133109b61ec826c8587009c6b542b9802a3b9c6b5878b07f200743d88ccf125a241415c8ed91ed2282476f42b98b2e416a056c0ad05710a8e2c882d4847f1b7c1b68ab51e3240d42ed816505ea1582056c60707e638b40568ea707f208fc661425b80865e4c7a540bd87c60e1a056c485015a3aac1f98e2d017a0ab47a18eae817b0a8c31f80151d6242a47548389017a3abc34a986d0f6102f6151863f002a3ac48548ea90c4a41d43d183db1d5a1a4c1c486f929d2241cb5088fb1f2502b65d5863f002a3ac41518ea9015a3abc1f182bb1d5a033c12a825b198602f4b3242bb87c6594a056c393015a0fe47b48cc285470aec15142b9804e357a151c2b905463abc34d82fa85470ae400a8eb11d4e0a8c375870b1d560aec757878b02be0ab43d8892d120a5e4cc7c42b982ee330c0138c9e85470a8c31a80271abe34b424242a3804e357c15d8eaf05460ae4753817709090ae6755863f0c4e005415c8eb085470aec757815f1d56009c6af825505863a9c00a825b1d62330c97089330dd20a8c3518cf51d590a8e7558eaf02be0b0c75380151d621ba415682a30f521a1c3448fdf0eda49fc67a87531d590b0e316869f0a190aeeb8c8e2d004e3d6215cc15f2dbd0ade0af9878855f34c412d8c96800b001403d4213927e329a107cc5b041e082c73640ff8426082c07f8e70855b037c0214247848e009c14441bf837e5d0a148d48d0ef60a4205ec2ed0dba0d54a2980bc8423144c3c985d10ad21e541088b1d128625144a488c1119e23aca6a855f0c0601344908469214503c631782ed134a03c2154c29f0f7e59c213ec92d125623648dd827c854f19bca9e429f899e46ba14dc8932ce10a66414889f0aba137461b9640851f011403d8f5f01ea449a145c47f08fa03542ea4285887605544e1856e84e31e8c3e0425389d21cc20d2c3d7034a0a2a121c7a704e221f20d2c25304861e0c0d2899502b109ae22e8e8284a7090c47083d7034a16241d690c9051e0a1412186e50f06471415188150f1a00741eb918b0d4e1ebc49591bb055e0ad414d829904da40ec0588253171209ac295918d29321ca214cd14922e60c0c8a2428f91c20eb42c483d716220a1650694852c1a09aa11fc35f0e2d06961eb8243047e16f47f381a4847f23842c5823e84eb16ec154426b8bd646243cd8d91027a2064783897b1e2108763ba821c84870f5c212826b07ae088412187a905462a4c3798178848709ac13a83d72892088c96d836d2062090c1d6427fa2aa13748ae42758446162413583d72892090a135c2230b160e3c1eb85972ca640c212bc01d237d094e03e8b890dea2052128c779050a2b620d2c7830f9a1b640d242438b7a1e143e686db034908fe0388f950ece3cb210fc21f084908f629682e50d6d08e600a8e3c843f09d410f42258d26535c37a8a4f11f223bc478833123762464ba1873f0e82174c516422387120d420a7c5c5029e3f24b13421f8e02603a10ec77d078d08465388794840b334c12d8d6e83b3174449441c980b608fa0e1d1ff1c2a13220dfd2bd0c8906a6af08546806300c401d41a18e9e131a0b3c771092101ae019806b01660e6406f804306c612fa064c6db2e0a0684064406b82ce037c02186db1c22037c01387ad0066010c0b383e500d61b6c67d849083431b6c22b849922850206987808082cf0e640b3895d0065061e01398c282cf009c11c80df0f5a009c1f2858d1fe200cc2e39349008505169798e5c81c71b6c2e396f512a5037e01380ad815a057cbf486910066037c1cc8d4301c613cc10e8a2281bf) (ReplayFast.packedGroup 6 0x484416b801a84cb034406980d51a7e421c0839159019a36248a78109204a000c16f890d221e202413288930c1e48241dd82e98b1e0ba2132c26503150b7e001877b0eee1df47f182fd05bd0ba6b38915685bf3f548a642c1a6124092135c1b5004e0572132c38929d908f6013812705d1044e40388bd053e0cba086c4cf22ad008e08990ba801b1b1488f4003801a45540119087000601b4083915909a2454408491250216453c044810722b203ac19381e307fe4c6c404873d021a457a001c023210e00348aa8003204a08d406680d501a644946c4914f1cba1ffc4058307121908d68439025007e041c8ac84d101d608d440688af116e13f42fb92090b1e03ac0689637013a3bdc11e4023800604040819025224a008c984800d22aa1ff40819125020a453c083915909a201b4107d151028b10641ff84211469039e0819125020a453c0809025020e45648aa84d100da03ac06a80d3008a40a403d86590ffa201c4008893117a039c39a873b22c21cb48a886af03c64a54399914d0d92455a073c10722b2040c8928105229e134403680eb1b0a14048ab85f70776447c04582c08047449418d9024801b000c06a8fe3001a008c8438101020a0b62011cfe301aa000c006915f2746041c8ac80eb0046453c087810b204a0514107916101ce52f4c5691570fb2361439a91e0841f135439b40e7820e02640018fe30cee039c2614145a24a22dc45a8801101609ac10740e78b4a3cd407392088047000c08391591fc60354006915f06861cf49d98831032a19f43ac400d871a4eca001c10722b2035406880d31fc6457426980030bfa44940848d3f021e4094843914f001a45540a282a708fe008c3354145820e4564075915f1cba1cf4a7e400da2ba00348ab80d101a6035408391590bfa449469f9087011204248128067021e453c269814505ee0c1417e9141229a36e4a2891610d5e0ca439d84fb2d9e174c9c788ba828b034406980d5020e45642fe91251a7e421c084902500bb0514486400d820e45642fe9125021e453c06880d301aa34fc8438109204a134c218800d121a203440492b1112625942e58488801b034c17b830505fa45048a694510d5e122c1a488ae800745740019155001a421c02e912502120cc202ec08900da041c8ac84d301d6017408a935080bb0174812810b0682453a02ec10722b2134c075805d046b01dc10080d110020b7a02ec8b709f90036001915500da45740839159020a040c8a79125001a455c047805d22c20ca439d832480bb0404812810722b2457411a805d22a508d626980452bad01768ab808f020644940f28105229e0404812806d020e456406a80d300ba453419187ef064a196439a82650e5a4ec400a405d80ba455c0819125020a453c080810722b208d4199830d2706091a199d02524d2450211ac08f00da041c8ac84d305821ff2006c235100e22f4083915909a6003211ac101204a041c8ac84ad0665000e8ae823500050d264008e5c84d701dc068834927a508d6083915909a6034411a88b7116a20044058341229e0414087810b210e4494812963704d64f4a1a4d3a511b90d061939150866706ac8a94235820e4564006c0eb09f9000e083915922ba134c0069087020204140819025229e000c11a829f22ad000e8128067224a041c8ac84d301d622cc001905111ba577488f400380ce22dc4598801022a000c03d4235820e4564300924322c21eec8af400d820e45648ae84d3001a4494084823520490cc6812803f020e456426995d6801b0224083915922ba134c0698331112604540338001001a4094085914f23fe455c140848b05ee0c1417e86af228251448a64331820e45640759350865f47fc8ab42c780d243ca11ed0bb0226455a088c2a3102d043668f82c72281041e083810d210e409411e811127a50ac68a993a322a9044e0da81b9223e0494b2641118226453c0839087021a40941589161047a1ffc4058111063b443c68f82f705fa45046dc914c8223455c088831d22a904463fe810d204a019c0839087011204448928113229e135c160431da2ae0ac48b0810d204a041c843811305b210343a4866f22a6099473083178c7e005211ec10d204a044489280d104790ac60869025020e421c01f8111224a03ac18b915d056201ec18dc8dd031a4bf485d42b18636455426f831722ba044c8a78329021a40940338107210e0224088912501d61ff415888ed03be447a18dc31722ba044c8a78329021a40940338107210e00fc0889125063647fc8ab84db256a447c15893d2862f044c8a7810d204a019c08390870222449406884e103ca573c40083168637043408880d501a24ef446e4317a04a449416fd3d3047b23740c6823c85631ff4089914f021a40940338107210e0224088912505620b061ff91508563034406980cd09b6455c2d482df24110a8e0ef81e104f7447c139d5dd21e509ae46e823da74a42ea107d6372175075e892902511ba063494090ba8347189c05984cb09ee08f20ccca4b2c7105ce12a8e4082971ca48c84139835a322209ac1fd280503fe0d18b67183604e46ae407d967a2084507934d026900f63c186e704f2066474181d708c23ccc3b9877b04d65a4c13987150c1205dc01382f70c7e1f34b2a8361062e16e425984bd063a0b740ac91f100fa41847d8858d065e))) (q (ReplayFast.packedGroup 6 0x124879818100ad0126aee804880af4aac85d404980064094000804900ad01de00080579b6a4bec8ae90bb000256cc8a9804d223e06dc1009381010a47c48a0908703a6009407782ef22ae015c8af82cd229e3c148a84057a2824bec8a9864302f205ec072821d244e0b8c611404980064094006c0012555000e001800d07d5008e0138158801b01dc10095dd11b9001e013815a800701dc100818d217623741c4936e8003033406880030eee015c8928001210e0404812800d036a001c0c681d721760e0402c8284800f00048438101204a04148a7800722ba015c892810722b203ac02480232299012603381e509a6403c014c8012611008e0009087020240940338105229e001c8ae8057224a079408391590bfa134c001877b0eee1df40758fe31faa447c8a8808b083237ea006c0010046421a000c00722ba015c892810722b217f426980eb011213f445a88b31172202c426800d057a02740008049007e04548a09025057e453c1a280a0801b01e485d8057224a00a406881b50372003203cc10722b2001c8ae8057224a17f426980eb008e0704a3f809c80af001c8ae80d501a2034c69f810f210e453c02b90bb00f220fc04d82df223e07ac0de811b033d026e03c880d01a2034c06a8d3f210e0424812803f01d6027a03cc0572176034406980d51a7e421c0849025000620049e9818300ba43ca02bc029000e4574359911f03d6034406980d51a7e421c0448109204a00fc087914f020e4564003915d09a60d0420f40298b1e00a402b911f00f2421c0dc81bd224a42ec084810f0136017c168409b8006163c0148057223e01e484381bd2176049c003851d04d501e600380030b1e015c28e911f005206d40819125036e42ec09383832215015e0839159000e4574269800301a245441f3838903e2453402b9087020204140819025229e449478085fd083221340eb833880af000c01481b507ce45340469151065a001c8ae81f100ae409408480cb2249015e0839159000e4574269803f1ccd00a60839159000e457400180eb0046421c0448029224a04240879025229e019c01f805700ba43cc03c8e0d223e0b7c04d915102d2202203cc349107d017609696c880af001c8ae81f122a100a68a8800722ba079408391590bfa080400180eb01a200a410b82bd0832453c085826511b900a6003915d020e45642fe84d301d63822011c10722b2001c8ae84d3020204140819025229e4494033915108320af40a28846800f041c8ac805d224a0a8c003915301524094124828f008a1ffc4058023165201e2011c00722a6041c02e80a9049240941478803109a449415180eb0046421c082914f005248242fb8057043500a6011908700ba4494098911f036e42ec02c8003024e001c8a980a90492039c0839025051e1ff4449802922b203342c7967122ae10f44e581548263001c8a9810700ba02a41249025051e1ff4449802900064564068813103665b2c1744023800e454c083805d01520924812828f0ffa224c01491250006456406881b90046447c8ab81310366163cb3840a98052017489280030202421c05480cb838242ec02986a48153042c014805d058100a6003805d020e00a405481012aca3eea054c1b5000e454c02e91250546041c8ac9025049201149f1807980f2421c082914f00af10648a84029836a041c8ac8029204a09249f180a9210d00a60da800722a6000c02e912505461dec3bb810722b203ac0688fe3021604048a7908700962ca416f880f1022213443a915108320c9c10c834f09f200a416392cc800f000c02e9125020e456407580cb204a042c0808057229e421c003915b2746455403684d1049e0bf411e90bb03a6011c16f809b041e202217ec05d224a032c81280570202421c003915b049e042c160d14f224a4544210932c849f000c0da81b90382447c85d83830a863ed2003c0cb204a0404843810b229e000c02e91250546041c8ac80eb01a217fc12781b90046447c8ab82df099e0a041f38001000e21b48a6424f849e032c812805d224a0a8c08391591b7a213c45e82fd058210d41d9915485fb041c8ac824f00ba44941518dbd1092202c06590250202421c075809c8583040484380030eee1df40668fe30092011c8a090bb024e33fa127c05d224a000c3bd877701a23f8c0c4802921e5008e0e08022846b217488f40cb80ba449417e90f303c201dc12480670006041c8ac80eb274645542688235020a453c9848801201e453412782c1011e022c8ab911f0262032a160d15100ee017489293a322aa08d4082914f020e4564268824900ce0ffc3fe82c085fb000c0688265825a0e240bf424980ba000c3bd877701a23f8c01488dc80bb000c3bd877701a23f8c084902500ba454c124802921e6062c0c1860f262e42ea124c05d22a6033406a80d31b12453c0688d3f210e042481293d30ffe202c01f80030eee1df407580cd1fc6443c68f809d05ee0b7c8a081b5223e018c12481bd1b32116c1c18b3f2175017606680d501a636248a780d11a7e421c084902500061ddc3be810722b203ac7f18265223e01749f1910f037a0bdc18290bb2282049c02f8e0f049210ac31f960080bb034406980d51a7e421c0849025019a36248a780030ef61ddc3be8fe3005243cc0c581830c1e42ec904812700ba0bdc18291411c1e) (q (ReplayFast.packedGroup 6 0x12b408684fc800f01d48928007204a002407681b50bee000c9e98109100501d600381b5038e447c03a8d0d21e501d616d902501da2024a814007800e01d2072c1e110c2155c072884680974584194914e800f001c07680ef204a4a9c892400780120004003915b020e43cc955804b036a17dc001902527c6456430b8100820f001c8ad804b001206d42fb80030002048c97d915d255640949f191590c2e44940f293b8800f112400485c10ace041c879810b021e4094003885f043a151a087d11f001217dc00193d3100621346e78d0d2249042e0e39125009606d400485f7000602744078109909a0a8c10b4107809606d400485f70006041c0e38100820f447c02581b519d20272080d125276e218207bd3d301da4f7a073c0272215039644f882908da005c0b840078246014c00340d5a04a000c99f40c58aaa02b2004c0c500121f5c8ad40cd896a12cc02e40c58012161200fc129024e10d47f1801e813f009c8844009800600245b6400d8aaa0312004c0cd22aa003421a800922b2027c8ad85f9018b4e848ae400d801a40940049159013e456c066915522a6343c06280d18006044c7af40cd813e02a68ad80a9015903162ff85f9224a48548ae40a98aa6155c8ae92fd21e5027e00491590a86454c297800300024aac81280451ebe1ffc43c84c5089e4554217832e8043000c2f5879b22b90026004802122aa0a747f189130eea1df493f4021801201c48ad809f1a1e008204fc09f224a00248ad852f0006128422e9157086202a400a8769026a4572054c4a122ae117404f91250012456c29790f30aae10c400180150ed2259442c915d114a163c27385f1240607ec6e3911e813f002414e915b0006454c68790d10d6634348ae911f21e6155480d898e801314bc00196d10a8640948a980450012027c8aa84c5113a201c9e9807b210e03dc188914e813f13940544009a2a65b448128009224900868e89155015a155c2a990f322ba07f46dd400981ea0114001807b0ffe21e4262844f22aa10ac8e840038006449401090250012027a054d57d26bd00260019125000200248ac8617015208b47f1822f004240940fa90f3030642ec06c81cf279a413205cc027034a05f2054c003224a00248ac8fe3015100860049159000644940008fe30042028e9c080a30153185c69040a38c2e08b4117904d088a162a010d15b00124564001912500025b448f890bb0042061404d4079a3e200840bc405d9fc61f32004c00900f2000c892800100ba58ca004c0790012000c8928fe300ba033481280d5000201e4001912500ba08ac05180b9018a10547f18009019a0bdc3e683150626453c703833280bb01748aa8003224a07d487981f701524572051c0a300f2002400191251fc60884066902501a2035648e96e5217600840c1817921e503467f1800900f2033481280f9082a01748aa84d100da0c543e69141061e0c4c06840cda3da216a051c07900ba4554036800900064494000822d045e07740f981f7082a447c8ae91510116033442d93d505ee028c8a740cd800644940008079045a07d487980091fc640940c190bb23da247203cc0090006449400081cd03a242ec03c902503060644879915b03ea033411980d502fa087410f854d0b0d03567f1938481a3453c6e2914c819b00240019125039a42ec03c90250bee010402e8f6322a901e6042800880bb0024042800909ee000c8928fe3204a01e402e90bb123a1ba4068818b133e0332068c059039a4de406c920a819b247402c81cd26d2150449292b927910176812807922a6000c892818321e607d402e96c9006e577488f817d043a47fc9de847d015a455c27894f522ba16cc00a85931d7e17441544079801200667f19644801300648a9800901ca4e6403c90f30006449400481f722ba4554054c55d015901d68a98055800256ca004c07921e6000c89280a90032454c02a807921e6421c0019125000256cc812818321760184066822b11ce01d40da860f223e457408f800922ae10dc6cb40cd800200648a9807921e656cc81281832176150c06694850045033602a8003224a01e48798fe3000200648a995b3204a060c85d915103da01a484380f3045a06d40e394e1223e047c066915d09a600249449157229a1b0c185801a819b03cc0448001274645542689289229a40148b083352526540a065d5b3204902a68ad818b030a409495390ba80f3015405490250006449484381f502f200bc024800100f102a6001912503ea05e4017817d2bba34340008027034a47e202ac01922a60004ad98054814303cc871809c80ab000c892902500aa027e8ad818b0322343485d40558032454c16c82d10c9a018c8128027210e000c89280011fc620f485d818321e607d402a915509a201e601f92610ffe202c079809d2bae06d42fb822c80ab10d402e82e1003d00668438019204a06ac3ff880b16520ff4486401f8cd611f200cd08700ae007c012805500a6450485d807922be190c0258003224a000456a8049013e215444c966f0032115204fc0f30006449440688b7165213f40da81bd0bee0f0488f409bad9243ca03cc04b01e60b348a78d1f101a204c44c88bd2d9e4584ae9915509a2597c26284fd22b614bc2fb858480af00048f8404989aa134c8b08cd722b9006600c813d04cd000e0008003204a) (ReplayFast.packedGroup 6 0x12848ac801701e607040de9125223e4dd481280050ffa014c8798299046e4572029c12b2d9100a60149087008f12c4257805c8053456c00390bb0132011c014912501de0704066801722ba014c88f84a122a614cc02b90f30eca17dc1dd40578b5202a2029c029224a001c85d81c1002e015c41180708053456c00390bb018e40940768029223e06f420d8053002d00a60638483005245742d490d101a9031e8ff80c722a6128406a40c7a2aa456c03c90f30aae001c85d81190006039c07b80d522ba031c9e091e922be137c3a4916080f300040fa8078818f45542168007217614cc03680470112000c00081190aae039c8ae81f701ee4f0423880c707be2ba43f69005105620cc8a6887911aa08ec2298e8f0afd03de4509277038a4e42073c9ab240a263a06ac0072176071400b40cd800e42ec023915b000603bc0f281c10bf64ee2014d02501da455c8ad80cd22b217e481284d30006001c85d80410051034600390bb03ea07e411a9124819b3f8c25240cba7ce4552062c0cd002d028600180f680ab47fc8aa4017a2b203cc00390bb008e000c00b93e12049005e02a8016813b001c85d8047013a0f348a84017a2b2454c594880d1046000c00390bb008e026400b8531018a0504050834b22a90286594880d11324ac4404808900da02842168ed7079211443f1879904b21a4c1bc92ba818b001c85d8119023609ea00bcb29101a208c07980471116005c0a140a189a20282057c67f276501ce30b8073224902a6b2c8c56813f001c85d81c1008e13dc00190f302320784040809f1046050c29796372c5a20242fb85691126456c2c18a951dee45548ec86a11c9d027e00390bb101a58da040c007217604640e0804700063414415920324ee0bc40a04061894e0184843880d101e202c04480ef104620b4426809f223e49d4040409f81de001c85d81c100e6000cb1d9630810302040fd85a918f902068aa806d000e42ec001800122ba09fc0f2803f102e2ba419090f303f23e3a039c0030bee183410b81e522b901c600390bb036e046c001915b2722014a030c0072176129c02fd637210d015e00390bb107e4dca029c4a122a5012607d933c807f1574139400d80020034ad9800d086a11e42669159204a03e400390bb008217dc0018029a74e01ea011c0072176000c0fe81f703f643cc892911f036e2182006c00d22a617dc8ac80d1204a1624ac6828a803f3d7c987829e801b454c8ad800721760026299800316cd001e0048007003e008c8798123001a45640149679204a01240739086805316f46868620801b00fc8aa84e508f200fc8aa800d003e001c004843f29920e7a011c0290012007c00681292992001c0114029807e4554006801f000e00247f18057223e00a402f902500a6009c0ae85bd0a8e1dd43be927f0c3e13c4418405fa24a00348a9801f22b6001c00485f7000600040228803109a373c843809100b2312c0ab815500e20e140574029801a454c00f8007001200047f1805f22ba07dc308860b22b2018481280490052421c26a8c4b22c2338c18a9005222a06a4039406180a6009c0aa405f80ae447c00f915b000e00242fb80030aaa413c41988d50afa14bc011405780ae457400f80c522b5015e006801f000e002491494c902b2055c02f9200808b01140c9400d801216fc0069155007f007c054400d80c2000404f800d27ce4562006c03f210e0034024c00327a6201c45e8803109a1ffc40580ed000e00242fb84fd09a61354267915d22c2455cb658097063a447c8a78dcf0092449201fc003096e456401f902501f2020402b403f896e007c00492a70c41003621a8061003e456c0018001022e048c09290f3223e079c01f9087001a05c441988bd00ae027e8f8902480af12dc8ac80090bee03e403a403f886a048c8798125223e079c08b801f22b600242fb8003001a05c441692031096200c6e79125254e4f4c812401f8012015c00f803f22a601842a1932b0b7e1b940e1403f813e000400492ab204a007c843803f01da17dc00180d522b2185c309860d224a45740f280cb22ae13642178101223e042419c810b020f041c457410b882a455c0038fe30912163c36291510832453c3a783368213000c425810790024f4a080c1b905dd035602b80012556409401484cf065d027e04f9157019747fc02b409f813e456417b800100124aac812801f210e00fc2fb8280813f00247f1940a803f000400480071fc6312c374801f2812456200fc0090002001c2df8c4b00ae13dc00f8543157d007e27b80090002001c2df8c4b00ae2afc065800700b2015c21a809f1772007c86040cb8012000400385bf18963f8c18a40578002002495590250bee455402b915909a203e427e80d5116d015e02b9153000e12dc843854300c20024306915d0c2e449430980030c46055c250911f1d02455c0dc8593160d015e0048617224a18348ae81e500024aac81280f504fe455403685f70006011403d87fd1006200414c884d21e60ce4091936f02f2256c1e59151256610145bc4029801217dc0018f5f261e46ba003c02922a6001c84381cd224a072c88f81df001206d42fb800300ae409402280f52591015e003908700b2015a014c007210e12dc00080cb000e421c0e691250396447c0ef80090bee000c0da915901fa085c014884a80eb)))) (q (q (ReplayFast.packedGroup 6 0x3600581e5000e42ec0018045001a00fc84396372c5a203440585cb105a008c682915521e613940fc93bc801b00148ab800d22a6001c85d800b09b20124843803f9fc600fa024c42f2c6e471c244403f89764f5a011c023000a455c00584d903ca023c036803f102d01160029157001a454c217800b000e42ec88f859312be21144588704807f03bc07a9087006f02148124023804640940568001006e0cfc8aa40378016001c01f855d00a9008e00680370176001c85d9153009a002c001807b10062134011915523a210fc022807326a606d401380fe808b16542c240238006001c85d804d017601ec3fe8321000a455c26c800108ce40a414c865921e60d048a78045004613a43a5825302a60052011d16107be1bdc8af802303290116002915703f2285c0684037a2a6002c00390bb0006456c2fd853316da41ac5b340238ea21d24025400d801a43cc00580230102017a011c55d019500360029157001613640f2808f000e42ec001934b204a010407a800d223e07e4981809300020c8407484e922c20cd48a8400da04a001c85d800522ae19c4005c00522ae457400584d722aa00349d19152801b0034002915722b6001c85d8023204a01040c987ff10f214cc217844e80474574006800522ae002c26b9155099e456426d916122b6001c85d93a322a614cc01181fd2766474415387c3006e152c8af8e9f003a05fa011c0072176456c299800321e6046404287b7210d002e022916122a2078c006915b22ba00148ab808f000e42ec000800b204a010407a819300ba1ffc401832d101621348028077004607ec84385ff223e45640db841b096e454a005c04522c24544006915b22ba00148ab800721760004028800b00920c9c196914f200a0afc0fd9141223e046c0db8069059a4d2c8af91530c8610bc0c78453113a209a034c00721764574022916100024544028800b00920cb480281fb223e06dc08d81fd21e6078c006915b000645642ff870901ca0ac2005c00d22b6457400390bb00d2002c03690f322aa4e8c8a9853300e90146077807080934574022916109ea45440f1800d22b600148ab808f000e42ec0008817103a23b44058875108e01dc843809100a201240da81b7016a447c17b81fb01d20cec94f914e8093078c0029157011e23b44238003250a01246de85f7229e24f48ac407783c6001c85d80030382025c68b8049042a0bdc8a78415026501760338076808b017484380072176070402280c522a501de933819280bb01148a99151066a00348ad915d27464554036805d096e456202ec00522ae023c07e85ff00ba394a022c00d22b6001c85d8533008a01a400590f300eb00148ab842f000e42ec0268003089e225444d8893104a12240a1858f036a06dc62b911e808b00148ab808f001a456c8a881e3066a01148128007217614cc224807501fa03bc07d9159210e453c16684bb22be0afc25c91410cae153c8554075800a455c04781e3066a10bc00390bb0a6601349598899089d011603380f524ce011202fc4b7210d017645e8074808f24ec1ff886e801b457400390bb0006011c03b9025008203d403d87ff1016003425b805e801b000c00390bb22ba01dc812804101ea01ec40388bd0ffa20ec006915522b2025c843809d21e6078404c81fb00b902768ae8097210e456400691550006001c85d8077204a010407a807b0ffa201c45e81fd05460266048800522ae135c218889f08de01b4047800111da0c8407484f522c21bdc27f4097800e42ec0e0801680ef0004ad98047800a455c00691550862135c8a9807708de025c04c804701ea03ec8a7893d0565011e04c84e7000a455c006915509ae10c48a98097008e21244158007217601b4047800300020a8c40b8321014243cc08c816f013a024407481fb22a2447c20092c6813b000404c84e70006001c85d9153009a00148ab800d22aa135c2188097008e1ffc03d902500da023c15188170642028487990870382027404f40a183fa4aa204cc00522ae00348aa84d70862454c04b8047116a01dc237806d011e456407e8d8502221cd432c800721760134002915706421bdc8b084f50e5a1cc435780150c7e3baa04bd153000a455c006915509ae001c85d80030bee18348ac80fd003e13f481288b5101658dc0384077800a455c00691550862135c45092b1116e011c2fb860d22b203f427e404790f222b400390bb009a00148ab80470911018643c88ad2ce2011e228858f0c7e00542f5400da76613c423c8001000e00a42ca800d2b1a160a014c4f10c1a143c23c93b3015e16e473286a10b0500160239087000a449400390bb0382005c030802880bb4dcc88f405580ee43ca002c05d210e129c8ac8055000600148a98099204a3d7c40388bd0ffa227c40080f900ce0f2405090f300a607d488f808b012e07a48a8409789a2025c00092b3064203a427791610dee2232050c4d10052026c001800522a602648128f5f0ffa20a440080f900ce0004b20915d0c1e0eec207911f0642022c0f392b28137001c85d81170232026a04cc05d00e30214843405d9fc600040038029000a42ec02e911f037a005c051902522a60134050405d800a454c01480072176000c02990f3023208dc8ae91ff22aa09fc02bd6410aba20cc45493c0800b00a400390bb000612b484391ff22aa) (q (ReplayFast.packedGroup 6 0x12c1af82c3009901a6034806f00e73d0c038c03916a501be0138a3d165d01a601b8b770d5e0fcc1fc8b53163200ec0268e8d055900ee1fc8b190e2a00ec58140658d4e28ca02cc059040d0186113833c80bf0a844fe804c80bb1644026405780ae01341c989fd04de3a3459a4057809a014c38a82c9192d014e1fd8bf480a30074970404d809a33241e7804d1992036447b404d809a01447198053017a3b4a029c04d00a238cc1b386e314d2177402b815f25c20d5c79c8e9700ba1dc402f805325ae3b0202fcc71316e3ad202ece5b0099015e1b39665097e016ca2c877b08123662026c0551bc20144026405380a6177202ac0511c6603646b2901700a238cc1d482fb1da61e0406c8d6507f2408c66440538ba202b2028c02714b1013616a8e3280970d7c106827905a501264ab814a808f595400a4045b10a6142020c00701b900fe1fc80368077009c30d403987e600de0138b2e80630b5406f402fa6da109a011c0271ad900862df97a2800f1b8400385b9035a5c52003c0230b721b84a4780210062126c0178969048e001c57980368063008c2dc86e1291e00840188007007200ec6e097148077008401880230b721b84a47800727fe00de3708037216e130201cc5b90dc2523c0328a2a806f1b8485b81c9099100c62dc97a28047008437085b900461e0c4b489270d4e31ec3bc877b0ee618cc0128c99034e06c41f8402f8dc216e424d8197049a18f434193dd0da2066c0d787790e2213cc52585ab014a01ba011c6e100461812014c105171d008e011849b0b721b84b8a85a90f9a1e1c032402585ea5f2c7e940238dc216e43e680950dc216e43b787710ed61c6c2d58023004a58e2011c76f0b7216ac38d876b0ee2025401180258a0e292c315940280471dbc47f87850f0e50d40d8910b0042216c2dc80950dc21cd42c78faf0982034c0758105020602943ab875b081a008c35782f3007610ac0128029005e019c8098fc51f9a3f1c7e78327011e133c0f1931a805f3ea47d08fa31f4e3e9404784cf00da011a014c7fd100a224c43a848d1fd624ec7f940259f823e747ed8fdd0082498430a848c80471e1484a82f480431b842dc802100461c9cbd18eb301b60d8c012831f063202ac173900514961d5a012c0230dc216e43e697a31d66036c393820305ce0c340cc402380421b842dc85a92e29008601085b90b460a0c2d5876f0a52008c0588030804716e439386e12c72068417f8a4a80430dcc0138064803f1bbc2e386e90345006637782aa802f0b9c1f6400d8dca140a005c51504f9001e01c80250511000e005800319b2001c7a18e4280173c3c00580171e12037c0064017800633640138d750e2a08c2005c00b001b001c721400b9e1e000c66c8f6915823c2c20a801d07522a1c5458f0d00163c4497082b70dde24cc2ec82570fea19e2005c00319b22a341e895d112e61e9c6ba83fb18660e2431587b904263dda004c6a7047d001e0138162800b16ec09c4003804e05b2000c00d001644940038001003211e421f801f22b2000c8ae81f70c2200a4010822c8007001c85d8009204a0104001807f015a00148ab84d9002e454c217800721760024812804100061ff43ff889310f21144244863f0bae00545bc401f800a455c00b9153085e001c85d8009204a010400180f91ebe007cb0087fd0ffe17dc31f889300c20054b38904b22b9006600b915300124094006800522ae000c27284f122b245747af801f015a1ff42e5829a802f003421a847909e24574bd3800b224a00148ab8003002e57749b6821d223e16cc2c98b6a802f00349f39159001a13c48ae90f303de002481280f922c2019c0029157011e005c4008dc322a1005e004902501f2001c85d8041000601ea004c009001644940029375010a130a004c00b224a00047f180a3001a4f9c00684e50016449400490f303ea4ef2004c009000e42ec8ad91530a6600148ab842f009a0034272800b224a5fa42278895105226ac8ae81f727a20a1c8f44009800e430c85d915b0012454a006c0170016449400681f5000e0004b64802f025e04b405c807c802f002c892800d03ea00148ab80072176000c0da8017204a010401196c90136014c097817d223e0064307861722ba45640f5859301f2277a011d15b0016449400681f5000e05f410e827102c20eb2010d15b000e05843eb4019848609d401040178016449403c800da2aa002c892800121e6003400c855d0aae45748ad9363036a0214005912500023f8c84380a3002d00668aa800522ae43cc4b280072176000c45292031ec24542006d0f322aa00148ab80072176000c8128041003200344b240198032409487991550aba155c8ae915b0016449430781f7000e42ec020800522ae455421884d7000600dc8ac80f900f61ff4403889f112622f46fc8ef70916008c27f4037a2aa002c892800522ae000c868858f096e3bdc08390868033001c85d9025008243cc08c800522ae455426b800b224a000c8a98057003245742ab915b0c1e00dc8ac90d10b1e3bdc457880100fd00de005912503ee00148ab84d700063d7c07c87fd100e40a444988bd0e6659c46c280238dda163cc469160803301349e0800d914a22a4901880722e22ba2005c00d012e421c005801922a5002e0068097210e002c8ac85fd000a455c001801f006d) (ReplayFast.packedGroup 6 0x55d4a5b944e80f3000c03c8035948e01ac01a8f69137101e60298055130a1644b5e4045804e26c2001c079008a000c01381fe80f30fec0018045061101de01389f080eb261402ac3fb00a501160228055000601141f98a52808b0114462407387e627ea038c3f307ea26c2037c3f5149101a61fa89dc80c350f4547405987e6280a029c02713cd011601380588007011402980d900b2011402980d900c227ac00180d90ace01a2036c3fb12ed01a63c096a315ae01a44a784a912c501a609e947900c70fec4c94061808a014c001858101b227fc4f84059ad461bfa029c06115ca1e0c02c80450116023c56b8ac900a6237c2cd85191565014e022806115ca008457b805315de023c046890b291251a4c048afd0dd65a64536406180b2014c5778045289e242c0308e111535014e02989a700c60ff44ed406382a20112030c053134e0114045808f11be0feca1e8a1115921e1c56b405380aa011496b835f00c101160298063008a25c40318053008a2b240138a112d4601a454d806d04163ce44d3406d80a6018c0228ac9011e101c5594069827a15dca3c4045804e01a401b806d13d65a8c1fd806f011e01141118a1e80df2a0479c899080db5a8c001856728f201b4597813b2eba25f2036c08f011650f446d88c30006159ca3c8781308604fc690894e80d327ec3c083fb1a42264a031c05315b62aec55180030ace022c111806914521e7c3ef85c900c501a656f822314522a8c00185670116175c031cbbb12cd014e02980590b724e5a02dc08f0112426c8444059804e5a8a029c05b15de009c02c89a70b76014c045808f003606b400b80a700c62bdcb0a864f0ee23f6479484ed01ad018e0d68afd0116022439a86ef016625841f687f92101016e0138a1100b2269c04382d7035a0fe44ed82ed054a52346ea805b1b3101861fc89da80b30fec02ac0271421014e0298055004e342402c89a7035a23fc4bf947d028e0fb43ee900500c21b2467e405987f6284202ac05500af009c4f54055804e5a8c3c080872be60fec1368efd130226344a7879f0fbe1724917899080a7009c56d8d6300a60fec4cb40538f02009cb5195f2808f29540238a44809728148d4819d09060a4201ac031006a009c02583eb071201aa025c2f700960fe46b183172fd2006c029819d30062814ba040538a460b5c0d68295029e3662025c027062e00c417b972700620ff41fc8d6305ee0fd4c01896f20e500d601382f717fd00be1fb897c80070f8c3e286ab004e00bc9268d31005e2cbc01791eb1ade014c056816b032a00bc92680571ac6521402580030f821dd4067825500aa534c01a936d2992056485240578ba201a202ad4850055014e3e286a9009900be0178359032900d6a5d86e9097a5c02017c04b0f8a1a440178449006a1bd402980570e6a1f14354805480af00d4017844900961f1434886f500ae014e5418644806b014c00191eb249a00d405680371d9605ac2b8910726de432201ac03500a6000c8f5924d21924dbc5bc910702d602b201ad485005e0e4c3e087750f8a47ac02c8063024233940aa8685006a356202cc7c10eea1f1416294852f2e014c8f5924d024216f40378ce50d0a01642129485254e01b48d582b506a60474669406d8e6a0e4c1d7820500a9014e8f5924d1bd500be8f5924d005e37ac056924d005e01b46ef948500a501b600187c10eea4934a6c89131bb100be025802f0f8a1aa43e0807100061a443c486f506ee0134056862503b21744c2a806d08d211ac0df8943128a251c4a494d90cea248c44187f511d6097c2a8855b0e82180c22783b5068608040a28894805f1f043ba80710bee1ddc8f5924d015a0fec1fc8c2d005e334a038c7c10eee1dd492682c506ee47ac056807107f60fe46108cc7005f0d7c14a802f00e501c6056839300961f043ba94852992076c02683930a260fec53786f10d0a2f0a025d44900e2012cbcb83fb07f227244558bce80e3012c3e09797290a0fec1fc8685179d01be926885e8097009cbcb8d6680071f043bb81370746000cbcb8d6700e2000c3e08777026e0e8cbcb8781102a521445590231391000e02587c10eee04dc1d1877500064e7c6ae40038f8a1aa4711804b026e1f043ba91eb082a01bc9cf80031d42296c52b8195009a0fe41cb822480e717ac01b83472b1501be09b87c10eea5a1ca42877700dd01a62b88068809701cc09e804b23d62de2039c04b0f821ddc09b83a30571012e02594850a5e1f043bb813700df0e8c07f404b815a012c09e80368097012c3e08777026e0e8c9268d630ad21744597816b00d3375c8c4404ba49a012c0378069027e2fd2034c04b00e201bc9268148809701c49268dd9290a0d64039806f00d2493409e8b4700962d22039c07100de5e5c9268df5027a2d2a038c7c10eea04dc9cf406f826e49343e08777074634c2034d1eb0f821ddc09b83a3249a351411491eb0f821ddc09b83a3249a35143ba816106f637f2025c13d249a2d342e897430dea250c4788241042100fe3498194807700dc2b980ac807300743d8403780e201a45b98039009a18bc01b819501b22cbc4988a3c807301bc01c8b5300e600c45bb4037806e00fc5bb803b009a0fcc0188b52807f01c401f8223168500fe038803f06022de201fc3a900e201a45b983e32e322dc401f8b190dba))) (q (ReplayFast.packedGroup 6 0x1b8c00b8a850605005e012877d004206b42dd88ff002e029c2078d28804b62dc010c0d9154100760138ab0802701ac0264011804e2cd2007c015007a00540138296801b0da47b24009803a00ea001c0030449001e0018520800b0bb43b0400380120fd40018005125a003401c878f139a00347b48006801b001449680070006003c00687910f621a5c53680350022173c4df401194f600240068005002200d44a180072eaa1bac3ce8012802300d4007800300120034002892d0f221ec434b8a6d0d32250c00389d10b9e19847db8ae6801f003c006c009004e0032007c005128624b44408007000600243c887b10042100cbaa94110dd6003c32e8025305a1e741fa8044801f00144968009000646d44488881000e1abc05b8011001e030c05f80c10e06243c447882d259621dc14983b10aaa05c40c4963d083900960018005125a1e443d8888115a61974c1680288043000c002892d004229b4569804d000e03c4b57805680430024003841500422be401385cf0d69008600380090b3e2214034400d87e62782002c027004a00cc00688d9000e002400180270042358c017800513ee012c4fd4021851a001a006c00d0042236400380030116023c044808d287a010c0208abd004e014c1fd82ed00d6264c00e80b32b324244165908a80870084047808b11b250f438a804100c60162020c373000d0086010800907ea0114047808b11b250f44e7800707f6038c4bb4013804e004a01ac3f5001100864e383f900ed003600483f300ed001e003800302be0084006944e80430be40044007801210540038ae100de274c01387152329001e001815f000e0036483892f0075001e010800300121054021804114da001c01a94691b4e2b9a003c003001210540218021008229b43d4808b011e001c5718af90c5a014449688d90712003456294a915590036001800d15122ab44d18a99004e496c6b540078006002420a804300420104536808f011a01543ae8039125a236400380470dd61aea02cc02713f5001e045808f15ce001c55e94a915490156047808d0d79011e0018009082a0b3a020c08f011a0152010c0470f060104536807d125a24140018009011a00841fa8f4b2d5a01b43e640218042023c0468aeb00ab18a435e40218006002420a8043004e008443e95d10caa1bac36a9195011e023403a4047808229b403e892d120a000c00484150086023c0468ae10c52105c35f404180fa24b4004802700b2000c00484150086577c0018009082a010c1c494f50a222364013808b011e01042e485a70b3a01ca020c0030012105443e804280670fcc004402580e20022009c3f313610026019800300620134013800900f200cc00186a700ca2ad4023801302be0074041834d094217bc25b8a6d0e56016a009c033156a019427486df0d4e40d401e8013011e02342da8ac10082127c012916e808f1a9c001808f011206ec3af84a1096e4272014c027140500260018009005200e439a82fb0006002401487b10d2e29b401389eb02ee5aba014c0030f1e1e4451280030f1a29b42cb80328027000c023801305f6009c3c196a32479004e0098ac10065004e01980130dbe023c044808d0d4e00f40329035005201040129091094e45ba020c009000600cc1b6834d02ca092a014cab500ca000c35386df02be06ec041862f069a1cac0a684b714da126c02d4013800600cc06f804c801300cc02a80090026001c49688d90006022c047957d1582037c0308abc8027000c0188ae28013009c4968079007a23646048009000e19a4b5a805280131e0c36f87cd0006302400480410026057c047808900521a9c84e40298dbe12e425e8e8506ba284a009c00302be1b7c31f80b70026022c0478089011a44848b7908d0d3a216c25c902d000e12f40148c5722da312c87e9601030642fa020c7c9008101e650589d707f61c544d140758c521afa029c08b011e014a02ac033008e0152036c8d900da16e4561406d8116023c2cd851915510156496805500da000c06f808700ea2b8403c80b302e901e64cd802707f6280a03ac055125a01b4013807501e235a203ac055125a01b438a80f12d6d01b600180df120a023c04694890d7a6024a34876314da1bacb4c8ae7004e2854373878311b2022c047859b159a0fecaf989ac80ab000c06f892d120a023c046807529126024a348a6d0dd60154b4c8ae680ab036402a89b113fa01b202ac3fd07f2015203ac07513a6009c28d40758006037c03a89d1125a2364045808f12d2273ca1e9783138d01d61fc80270006037c50183fd00ab27f44be405393e250f44fd404785aa00ce02996bd006601d201ac003011e0234b4480508067011c496890511b200cc01a8a4d0006021c045808f07123da4a6f960d1492096c1758a43289e29b4a1e8a4714760944a7a4047800600cc00e87b10f1e28fa019c0532d7a000c0218033148e16441fd89848067000c50c8791008600d4526808b011e00cc34c87b1125a23640028a430b36146451f4035800600d40108a4700d6009c4f3803500aa261402386d707f226e40b39458808f00d40108a470bee000c524944f120e24bc0288046806b000c03c807b02e600d203dca4900fa24b4482944f010101e600180791492057c03d8081948e01544c2807f8e2a006a03ec00302be00ee01d87b480f7) (q (ReplayFast.packedGroup 5 0x600880012eba000a002c18700060f8c002804d0d52036400180010f0200ac2488f392e6100160c3800301b21e04150802a8003009c00080030f02017c59a40018dd2000400180d90f9600146838d68800b1f2c00180011a0e5e1a000c0d900060004b8c83e3000a0654a2486e5009a0b9401f8a6a800300040ca80058576000a000c0010e6a1abc06c8005002a08241fc86e919a5001600183e32e326134354879f04d20122000c7350d5e000c3778001009a5c641f186a90091000600080d900065c646b383f91e86332a000c6270dde1f3c39a86af05aa036420a80030cb21e4c394800507c63d0c067804912a2108c15788f1120a0d0c16682b52b52566cc7c874120720004027823b1236245c03383ab11f6240c8dd961d000e1f4c2ac8858800b1e4c00c40038006001401380090dae1b7436c82fb05aa630a004c00b000a3da400480050016164400980028017009c001800d0f16002400298c3006201347eb862f04c6003c1fc8cc7002e33142e6801b2496487400584f70192330200dc009000a009cc61800300620134131825c802f002401398c3000600c4281804c801f002401398c3000600c402687832be600340048027318600140018031009a098cbfc924b0c5e358c7eb8d61144e002c27b80c91ab900360138009000a0034c61859104120fcc11c400d80120014001800f1ade0fe4018805d19a500260138003000a2cd401582ed006208340264005804e006c00b800518ca35a2002c003004e006c00b802b000a0ab459a94df05ce0b74aef8009125a2414478815f2b5255d43f59441089209540ca84830dc200345118e7d240e283a00dc003000a0ab431f8015004e08241f983f904723a346694017800600141568009125a2414478815f002e189cad4957508920954130802c802f000c00282ad001258341c48eb9065602b2002c04d004e001401e801b00550016b2a804c8007008cb7180d91ada0c0c00b8195003a3b240108015009a3ba40018ee10036189c12280b3003e59f41af97012b3209dc16e80e1000a165c6e98de8800b17242e6947d1d79000e01080151dd2013400b8195003a3b2406c8d6d14ee29ccc18841505ee0bb415286dd03aa095400280031db5008606c8d6d00423b842c8983080430074357807e803b4b5c06c8d6d06be60c200bc0171582007200bc023004a37a401080151dd21e5c00b8ebd06ee5b8c0148e9f0a2a1fc445f83fb185600dcc2190011d92159c2838b38804b0094010804d0c4e1894770859f1db500a601286e31e720c0a012ccd1004a621a010c6090042009606c8bb480431824a914017804660c401183931562) (ReplayFast.packedGroup 0 0x40028f430005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41035 : (runProg 6 (evenMask 217) (s41035,get4 s41035 0) p41035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h93 h95 h100 h102 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,Z6715,(R u1 Z3 1)⟩,⟨Z758,Z4290,Z758,Z758⟩,⟨Z1558,Z4964,Z1558,Z1558⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5474 u107 107),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3574,Z6931,(R (R Z166 u20 20) u36 36)⟩,⟨Z907,(R Z4555 u107 107),Z907,Z907⟩,⟨(R Z1817 u107 107),Z5198,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2658,Z5643,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z361 71),Z3800,Z7246,(R u71 Z361 71)⟩,⟨Z1082,(R Z4738 u76 76),Z1082,Z1082⟩,⟨(R Z2055 u36 36),Z5290,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2840,Z5764,Z2840,Z2840⟩⟩,⟨⟨Z547,Z4063,(R Z7751 u28 28),Z547⟩,⟨(R u121 Z1265 121),(R Z4862 u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2280,Z5381,Z2280,Z2280⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5859,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3413,Z6794,(R u65 Z21 65)⟩,⟨Z794,Z4330,Z794,Z794⟩,⟨(R (R Z1653 u94 94) u95 95),(R (R Z4995 u36 36) u100 100),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R Z2506 u128 128),Z5503,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R Z271 u38 38),Z3644,Z7036,(R Z271 u38 38)⟩,⟨(R u84 Z950 84),(R Z4594 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1951 102),Z5216,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2697,(R (R Z5671 u36 36) u100 100),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z401 1),Z3833,Z7337,(R u1 Z401 1)⟩,⟨Z1129,(R Z4777 u76 76),Z1129,Z1129⟩,⟨(R u57 Z2102 57),Z5306,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2864,Z5782,Z2864,Z2864⟩⟩,⟨⟨Z621,Z4110,Z7832,Z621⟩,⟨(R Z1336 u94 94),(R Z4882 u76 76),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2325,Z5398,Z2325,Z2325⟩,⟨(R u121 Z3046 121),Z5986,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3446,Z6878,(R u1 Z37 1)⟩,⟨(R u1 Z825 1),Z4437,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1701 65),(R Z5021 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2570,Z5609,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z309 7),Z3708,Z7114,(R u7 Z309 7)⟩,⟨(R u84 Z1009 84),Z4634,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u102 Z1971 102),(R (R Z5248 u36 36) u100 100),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2749,(R (R Z5687 u36 36) u100 100),Z2749,Z2749⟩⟩,⟨⟨Z461,Z3881,(R Z7491 u28 28),Z461⟩,⟨(R u71 Z1174 71),(R Z4798 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2175,Z5324,Z2175,Z2175⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z5806 u107 107),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4208 u36 36) u100 100),Z663,Z663⟩,⟨Z1376,Z4924,Z1376,Z1376⟩,⟨(R u126 Z2390 126),Z5414,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3120 u128 128),Z6110,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,Z6897,(R u65 Z70 65)⟩,⟨(R Z885 u20 20),(R (R Z4486 u36 36) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1757 102),Z5040,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2629,Z5626,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z329 71),Z3754,Z7195,(R u71 Z329 71)⟩,⟨(R Z1044 u29 29),Z4679,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1997 7),Z5274,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z5703 u36 36) u100 100),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z493,(R Z4018 u76 76),(R Z7596 u28 28),Z493⟩,⟨(R u84 Z1220 84),(R Z4834 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2212,(R (R Z5355 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u57 Z2941 57),Z5831,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4255,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1435 84),(R Z4943 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2431,(R (R Z5448 u36 36) u100 100),Z2431,Z2431⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z6386,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3372,Z6733,(R u1 Z7 1)⟩,⟨Z770,Z4301,Z770,Z770⟩,⟨Z1571,(R Z4982 u107 107),Z1571,Z1571⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5479 u107 107),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3606,Z6965,(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,Z4562,Z915,Z915⟩,⟨(R Z1893 u38 38),Z5202,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2662,Z5649,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z365 71),Z3806,(R Z7254 u28 28),(R u71 Z365 71)⟩,⟨Z1105,(R Z4744 u76 76),Z1105,Z1105⟩,⟨(R u102 Z2071 102),Z5294,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2851,Z5768,Z2851,Z2851⟩⟩,⟨⟨Z553,(R (R Z4076 u36 36) u100 100),(R Z7763 u28 28),Z553⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4866 u76 76),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5386 u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3018,Z5864,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3422,Z6815,(R u65 Z25 65)⟩,⟨Z804,Z4343,Z804,Z804⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z4999 u36 36) u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z5507,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u102 Z288 102),Z3651,Z7050,(R u102 Z288 102)⟩,⟨(R u84 Z997 84),(R Z4607 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1955 102),Z5221,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u84 Z2707 84),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u65 Z422 65),Z3854,Z7419,(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),(R Z4782 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z5310,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2872,Z5786,Z2872,Z2872⟩⟩,⟨⟨(R u93 Z631 93),Z4117,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1341,(R Z4886 u76 76),Z1341,Z1341⟩,⟨Z2336,Z5402,Z2336,Z2336⟩,⟨(R u121 Z3059 121),Z6010,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3470,Z6885,(R u1 Z41 1)⟩,⟨(R u65 Z845 65),Z4455,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5026 u107 107),Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),Z5613,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3715,(R Z7133 u28 28),(R u7 Z316 7)⟩,⟨(R u84 Z1013 84),Z4643,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1975 102),(R (R Z5252 u36 36) u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2761,(R (R Z5691 u36 36) u100 100),Z2761,Z2761⟩⟩,⟨⟨Z473,Z3885,(R Z7527 u28 28),Z473⟩,⟨Z1202,(R Z4806 u76 76),Z1202,Z1202⟩,⟨Z2185,Z5342,Z2185,Z2185⟩,⟨Z2910,(R Z5815 u107 107),Z2910,Z2910⟩⟩,⟨⟨Z680,(R Z4217 u107 107),Z680,Z680⟩,⟨(R Z1390 u95 95),Z4929,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2401,(R (R Z5431 u36 36) u100 100),Z2401,Z2401⟩,⟨(R u126 Z3205 126),Z6138,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3519,Z6903,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z890 u20 20),(R (R Z4492 u36 36) u100 100),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1779,Z5046,Z1779,Z1779⟩,⟨Z2640,Z5631,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z333 71),Z3760,Z7200,(R u71 Z333 71)⟩,⟨Z1053,Z4702,Z1053,Z1053⟩,⟨(R u71 Z2013 71),(R Z5278 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z5707 u36 36) u100 100),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z500,(R Z4026 u76 76),Z7639,Z500⟩,⟨Z1224,(R (R (R (R Z4840 u36 36) u76 76) u100 100) u107 107),Z1224,Z1224⟩,⟨Z2243,(R (R Z5359 u36 36) u100 100),Z2243,Z2243⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5835,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4266 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z4947,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2443,(R (R Z5452 u36 36) u100 100),Z2443,Z2443⟩,⟨Z3321,Z6478,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3378,Z6753,(R u1 Z13 1)⟩,⟨Z776,Z4307,Z776,Z776⟩,⟨Z1578,Z4986,Z1578,Z1578⟩,⟨Z2489,Z5486,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3615,Z6980,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z938 u20 20),Z4570,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1898 102),Z5206,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2666,(R (R (R Z5663 u36 36) u100 100) u107 107),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z369 71),Z3823,Z7274,(R u71 Z369 71)⟩,⟨Z1114,(R Z4749 u76 76),Z1114,Z1114⟩,⟨Z2083,Z5298,Z2083,Z2083⟩,⟨Z2855,Z5773,Z2855,Z2855⟩⟩,⟨⟨Z561,(R Z4087 u107 107),(R Z7768 u28 28),Z561⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z4870 u76 76) u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2306,Z5390,Z2306,Z2306⟩,⟨(R u57 Z3022 57),Z5869,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3428,(R (R Z6839 u28 28) u95 95),(R u65 Z29 65)⟩,⟨Z808,(R (R Z4421 u36 36) u100 100),Z808,Z808⟩,⟨(R u1 Z1672 1),Z5013,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R (R Z5591 u36 36) u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u102 Z292 102),Z3670,(R Z7072 u28 28),(R u102 Z292 102)⟩,⟨(R u84 Z1001 84),(R Z4614 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1960 102),Z5239,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2731,(R (R (R Z5679 u36 36) u100 100) u107 107),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z430 65),Z3861,(R Z7458 u95 95),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R (R Z4790 u76 76) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,(R (R Z5315 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2876,(R Z5792 u107 107),Z2876,Z2876⟩⟩,⟨⟨(R u93 Z644 93),Z4191,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1362 u28 28),(R Z4892 u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2346 u125 125),Z5406,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6034,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,Z6889,(R u65 Z62 65)⟩,⟨(R u65 Z856 65),Z4462,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5032,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2608,(R Z5617 u107 107),Z2608,Z2608⟩⟩,⟨⟨(R u71 Z320 71),Z3722,Z7155,(R u71 Z320 71)⟩,⟨(R u84 Z1017 84),Z4658,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1984 7),(R (R Z5256 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2769 u125 125),(R (R Z5695 u36 36) u100 100),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z485,(R Z3982 u76 76),(R (R Z7588 u28 28) u95 95),Z485⟩,⟨(R Z1207 u20 20),(R Z4812 u76 76),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2191,Z5346,Z2191,Z2191⟩,⟨Z2923,Z5822,Z2923,Z2923⟩⟩,⟨⟨Z693,Z4231,Z693,Z693⟩,⟨Z1421,Z4933,Z1421,Z1421⟩,⟨Z2407,Z5437,Z2407,Z2407⟩,⟨Z3231,Z6154,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3546,Z6920,(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,(R (R Z4502 u36 36) u100 100),Z895,Z895⟩,⟨(R Z1789 u36 36),Z5052,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2646,Z5635,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z337 7),Z3776,Z7211,(R u7 Z337 7)⟩,⟨(R u93 Z1064 93),Z4718,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2021 71),(R Z5282 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2828,(R Z5756 u107 107),Z2828,Z2828⟩⟩,⟨⟨Z515,(R Z4043 u76 76),(R Z7692 u28 28),Z515⟩,⟨Z1228,(R (R (R Z4844 u36 36) u76 76) u100 100),Z1228,Z1228⟩,⟨Z2249,(R Z5373 u107 107),Z2249,Z2249⟩,⟨(R u121 Z2953 121),Z5841,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4275,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z4951,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨Z2451,Z5466,Z2451,Z2451⟩,⟨Z3327,(R Z6554 u28 28),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3385,Z6762,(R u1 Z17 1)⟩,⟨Z782,Z4319,Z782,Z782⟩,⟨Z1614,Z4990,Z1614,Z1614⟩,⟨(R Z2501 u128 128),Z5497,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z247,Z3635,(R Z6997 u28 28),Z247⟩,⟨Z943,Z4579,Z943,Z943⟩,⟨(R u102 Z1903 102),Z5212,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2677,(R (R Z5667 u36 36) u100 100),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z389 1),Z3827,Z7289,(R u1 Z389 1)⟩,⟨(R Z1124 u94 94),(R (R (R Z4772 u36 36) u76 76) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),Z5302,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2859,Z5777,Z2859,Z2859⟩⟩,⟨⟨(R Z571 u28 28),Z4098,Z7817,(R Z571 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4876 u76 76),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5394,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u57 Z3032 57),Z5958,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3439,(R Z6847 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z4429,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5017,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R (R Z5595 u36 36) u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3692,Z7091,(R u7 Z304 7)⟩,⟨(R u84 Z1005 84),Z4622,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u102 Z1965 102),Z5243,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5683 u36 36) u100 100),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z452,Z3866,Z7470,Z452⟩,⟨(R u71 Z1161 71),(R Z4794 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5320,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2885,(R Z5799 u107 107),Z2885,Z2885⟩⟩,⟨⟨Z654,Z4203,Z654,Z654⟩,⟨(R Z1366 u28 28),(R Z4901 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5410,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3107,Z6086,Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,Z6893,(R u65 Z66 65)⟩,⟨Z873,(R (R Z4474 u36 36) u100 100),Z873,Z873⟩,⟨(R u102 Z1744 102),Z5036,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2613,(R Z5621 u107 107),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z325 71),Z3735,Z7168,(R u71 Z325 71)⟩,⟨(R u84 Z1021 84),Z4666,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1992 7),Z5270,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2803 126),(R (R Z5699 u36 36) u100 100),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4002 u36 36) u76 76) u100 100),(R Z7592 u28 28),(R Z489 u76 76)⟩,⟨(R u84 Z1213 84),(R Z4830 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2200,Z5350,Z2200,Z2200⟩,⟨(R Z2929 u128 128),Z5826,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R Z703 u94 94),Z4246,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1427,Z4937,Z1427,Z1427⟩,⟨Z2415,(R (R Z5444 u36 36) u100 100),Z2415,Z2415⟩,⟨Z3254,Z6270,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3559,Z6927,(R Z162 u20 20)⟩,⟨(R u84 Z903 84),(R (R Z4510 u36 36) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5056,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2652,Z5639,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z341 7),Z3784,Z7225,(R u7 Z341 7)⟩,⟨Z1077,Z4727,Z1077,Z1077⟩,⟨Z2038,Z5286,Z2038,Z2038⟩,⟨Z2836,(R Z5760 u107 107),Z2836,Z2836⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4057,(R (R Z7737 u28 28) u95 95),(R (R Z541 u76 76) u107 107)⟩,⟨(R u57 Z1244 57),(R (R (R Z4848 u36 36) u76 76) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2258,Z5377,Z2258,Z2258⟩,⟨(R u121 Z2961 121),Z5854,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4281,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z4959,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2459,Z5470,Z2459,Z2459⟩,⟨Z3339,Z6690,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,Z6717,(R u1 Z4 1)⟩,⟨Z762,Z4291,Z762,Z762⟩,⟨Z1560,Z4965,Z1560,Z1560⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5475 u107 107),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u84 Z179 84),Z3575,Z6942,(R u84 Z179 84)⟩,⟨Z908,Z4558,Z908,Z908⟩,⟨Z1871,(R Z5199 u107 107),Z1871,Z1871⟩,⟨Z2659,Z5645,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z362 71),Z3801,(R (R Z7248 u28 28) u95 95),(R u71 Z362 71)⟩,⟨(R u30 Z1087 30),(R (R (R Z4739 u36 36) u76 76) u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u102 Z2058 102),Z5291,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2848,Z5765,Z2848,Z2848⟩⟩,⟨⟨Z548,Z4070,(R Z7753 u28 28),Z548⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z4863 u76 76),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5382 u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5860,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3415,Z6795,(R u65 Z22 65)⟩,⟨Z798,(R Z4334 u107 107),Z798,Z798⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z4996 u36 36) u100 100),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2507,Z5504,Z2507,Z2507⟩⟩,⟨⟨(R Z272 u38 38),Z3645,Z7038,(R Z272 u38 38)⟩,⟨(R u84 Z952 84),(R Z4595 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1952 102),Z5218,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u84 Z2699 84),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u65 Z415 65),Z3835,(R Z7358 u28 28),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R Z4778 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z5307,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2865,Z5783,Z2865,Z2865⟩⟩,⟨⟨(R Z625 u29 29),Z4111,Z7848,(R Z625 u29 29)⟩,⟨(R Z1337 u94 94),(R Z4883 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2330,Z5399,Z2330,Z2330⟩,⟨(R u121 Z3048 121),(R Z5994 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3447,Z6879,(R u1 Z38 1)⟩,⟨(R u1 Z827 1),Z4439,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),(R Z5023 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z5610,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z310 7),Z3710,Z7124,(R u7 Z310 7)⟩,⟨(R u84 Z1010 84),Z4635,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1972 102),(R (R (R Z5249 u36 36) u100 100) u107 107),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2755,(R (R Z5688 u36 36) u100 100),Z2755,Z2755⟩⟩,⟨⟨Z462,Z3882,Z7508,Z462⟩,⟨Z1182,(R (R (R Z4801 u36 36) u76 76) u100 100),Z1182,Z1182⟩,⟨Z2177,Z5325,Z2177,Z2177⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z5808 u107 107),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z664 30),Z4213,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1377,(R (R Z4925 u36 36) u100 100),Z1377,Z1377⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5415,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3121,Z6118,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,Z6898,(R u65 Z71 65)⟩,⟨(R Z886 u20 20),(R (R Z4489 u36 36) u100 100),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1758,Z5041,Z1758,Z1758⟩,⟨Z2632,Z5628,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z330 71),Z3756,Z7197,(R u71 Z330 71)⟩,⟨Z1046,Z4683,Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z5275,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2813 126),(R (R Z5704 u36 36) u100 100),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z496,(R Z4019 u76 76),Z7623,Z496⟩,⟨(R u84 Z1221 84),(R Z4835 u76 76),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2213,(R (R Z5356 u36 36) u100 100),Z2213,Z2213⟩,⟨(R u57 Z2945 57),Z5832,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4261,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1438 84),Z4944,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2435,(R (R Z5449 u36 36) u100 100),Z2435,Z2435⟩,⟨Z3317,(R Z6410 u28 28),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R Z6738 u28 28),(R u1 Z9 1)⟩,⟨Z771,Z4303,Z771,Z771⟩,⟨Z1572,Z4983,Z1572,Z1572⟩,⟨Z2484,(R Z5480 u107 107),Z2484,Z2484⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3609,(R Z6972 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,Z4563,Z917,Z917⟩,⟨(R Z1894 u38 38),Z5203,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2663,Z5650,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z366 71),Z3808,(R Z7255 u28 28),(R u71 Z366 71)⟩,⟨Z1106,(R Z4746 u76 76),Z1106,Z1106⟩,⟨(R u102 Z2072 102),Z5295,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2852,Z5770,Z2852,Z2852⟩⟩,⟨⟨Z555,Z4082,(R Z7764 u28 28),Z555⟩,⟨(R u121 Z1276 121),(R Z4867 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5387 u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u57 Z3019 57),Z5865,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3424,Z6818,(R u65 Z26 65)⟩,⟨(R Z805 u76 76),Z4350,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1659,(R (R Z5000 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u57 Z2525 57),(R (R Z5588 u36 36) u100 100),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u102 Z289 102),Z3661,Z7064,(R u102 Z289 102)⟩,⟨(R u84 Z998 84),(R Z4610 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1956 102),(R (R Z5235 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u84 Z2710 84),(R (R (R Z5676 u36 36) u100 100) u107 107),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u65 Z424 65),Z3858,(R (R Z7444 u28 28) u95 95),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R Z4783 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z5311,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2873,Z5787,Z2873,Z2873⟩⟩,⟨⟨Z632,Z4118,Z632,Z632⟩,⟨Z1352,(R Z4888 u76 76),Z1352,Z1352⟩,⟨(R Z2342 u125 125),Z5403,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3069 u107 107),Z6014,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3471,Z6886,(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z4456,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1720,(R Z5027 u107 107),Z1720,Z1720⟩,⟨(R (R Z2586 u54 54) u58 58),Z5614,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3716,(R Z7134 u28 28),(R u7 Z317 7)⟩,⟨(R u84 Z1014 84),Z4646,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u102 Z1976 102),(R (R Z5253 u36 36) u100 100),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2764,(R (R Z5692 u36 36) u100 100),Z2764,Z2764⟩⟩,⟨⟨Z476,(R (R Z3927 u36 36) u100 100),(R Z7529 u28 28),Z476⟩,⟨(R Z1203 u20 20),(R Z4808 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2186,(R Z5343 u107 107),Z2186,Z2186⟩,⟨Z2914,Z5817,Z2914,Z2914⟩⟩,⟨⟨Z683,(R Z4218 u107 107),Z683,Z683⟩,⟨Z1391,Z4930,Z1391,Z1391⟩,⟨Z2402,Z5433,Z2402,Z2402⟩,⟨(R u126 Z3207 126),Z6142,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3521,Z6905,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z4494 u36 36) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1782,Z5047,Z1782,Z1782⟩,⟨Z2642,Z5632,Z2642,Z2642⟩⟩,⟨⟨Z334,Z3762,Z7203,Z334⟩,⟨(R u93 Z1054 93),Z4711,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2016 71),(R Z5279 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2825,(R Z5753 u107 107),Z2825,Z2825⟩⟩,⟨⟨Z503,(R Z4030 u76 76),(R Z7648 u28 28),Z503⟩,⟨(R u84 Z1225 84),(R (R (R Z4841 u36 36) u76 76) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2245,(R (R Z5360 u36 36) u100 100),Z2245,Z2245⟩,⟨(R u121 Z2949 121),Z5836,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4267 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z4948,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨(R Z2448 u107 107),(R (R Z5453 u36 36) u100 100),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3322,Z6510,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3380,(R Z6754 u28 28),(R u1 Z14 1)⟩,⟨Z777,Z4310,Z777,Z777⟩,⟨(R Z1579 u29 29),Z4987,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2491,Z5487,Z2491,Z2491⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3620,(R Z6982 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z940 u20 20),Z4573,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1899 102),Z5207,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2667,(R (R Z5664 u36 36) u100 100),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z370 71),Z3824,Z7283,(R u71 Z370 71)⟩,⟨Z1118,(R Z4750 u76 76),Z1118,Z1118⟩,⟨(R u57 Z2086 57),Z5299,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2856,Z5774,Z2856,Z2856⟩⟩,⟨⟨Z564,Z4091,(R Z7791 u95 95),Z564⟩,⟨Z1288,(R (R Z4871 u76 76) u107 107),Z1288,Z1288⟩,⟨Z2310,Z5391,Z2310,Z2310⟩,⟨(R u57 Z3029 57),Z5870,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3430,(R Z6844 u28 28),(R u65 Z30 65)⟩,⟨(R Z809 u76 76),(R (R Z4422 u36 36) u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1675 1),Z5014,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),(R (R Z5592 u36 36) u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u102 Z293 102),Z3689,Z7077,(R u102 Z293 102)⟩,⟨(R u84 Z1002 84),(R Z4615 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1961 102),Z5240,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2735,(R (R Z5680 u36 36) u100 100),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z431 65),Z3862,Z7463,(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),(R Z4791 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z5317,Z2151,Z2151⟩,⟨Z2877,(R Z5793 u107 107),Z2877,Z2877⟩⟩,⟨⟨Z647,Z4192,Z647,Z647⟩,⟨(R Z1363 u28 28),(R Z4893 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2347 u125 125),Z5407,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6038,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,Z6890,(R u65 Z63 65)⟩,⟨Z859,Z4463,Z859,Z859⟩,⟨(R Z1736 u36 36),Z5033,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2610,(R Z5618 u107 107),Z2610,Z2610⟩⟩,⟨⟨(R u71 Z321 71),Z3725,Z7163,(R u71 Z321 71)⟩,⟨(R u84 Z1018 84),Z4659,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1986 7),(R (R Z5257 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2770 u125 125),(R (R Z5696 u36 36) u100 100),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z486,(R Z3986 u76 76),(R Z7589 u28 28),Z486⟩,⟨(R Z1208 u20 20),(R (R (R Z4826 u36 36) u76 76) u100 100),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2194,Z5347,Z2194,Z2194⟩,⟨(R Z2925 u128 128),Z5823,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4239,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u84 Z1422 84),Z4934,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2411,Z5439,Z2411,Z2411⟩,⟨(R (R Z3232 u61 61) u64 64),Z6158,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3547,Z6921,(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,(R (R Z4505 u36 36) u100 100),Z897,Z897⟩,⟨(R Z1790 u36 36),Z5053,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2647,Z5636,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z338 7),Z3778,(R Z7217 u28 28),(R u7 Z338 7)⟩,⟨(R u93 Z1067 93),Z4719,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2022 71),(R Z5283 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2829,(R Z5757 u107 107),Z2829,Z2829⟩⟩,⟨⟨Z519,(R Z4046 u76 76),(R Z7693 u28 28),Z519⟩,⟨Z1232,(R (R (R Z4845 u36 36) u76 76) u100 100),Z1232,Z1232⟩,⟨Z2252,Z5374,Z2252,Z2252⟩,⟨(R u121 Z2955 121),Z5848,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4277 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z4953,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2452 u107 107),Z5467,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3328,(R Z6578 u95 95),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3386,(R Z6783 u28 28),(R u1 Z18 1)⟩,⟨Z783,(R (R Z4321 u36 36) u100 100),Z783,Z783⟩,⟨(R u30 Z1620 30),(R (R Z4992 u36 36) u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2503 u128 128),Z5498,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z268,Z3637,Z7016,Z268⟩,⟨(R u84 Z945 84),Z4583,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1905 102),(R Z5213 u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2689 u20 20) u36 36),(R (R Z5668 u36 36) u100 100),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z392 1),Z3828,Z7290,(R u1 Z392 1)⟩,⟨(R Z1126 u94 94),(R Z4774 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2097 57),Z5303,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2860,Z5778,Z2860,Z2860⟩⟩,⟨⟨(R Z572 u28 28),Z4099,Z7823,(R Z572 u28 28)⟩,⟨Z1317,(R Z4877 u76 76),Z1317,Z1317⟩,⟨(R (R Z2320 u46 46) u61 61),Z5395,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u57 Z3033 57),Z5962,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3441,(R Z6853 u95 95),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),Z4431,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5018,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),(R (R Z5596 u36 36) u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3694,(R Z7097 u28 28),(R u7 Z305 7)⟩,⟨(R u84 Z1006 84),Z4623,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u102 Z1966 102),Z5244,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z5684 u36 36) u100 100),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z453,Z3868,Z7479,Z453⟩,⟨(R u71 Z1165 71),(R Z4795 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5321,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2888,(R Z5802 u107 107),Z2888,Z2888⟩⟩,⟨⟨(R u30 Z655 30),Z4204,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1369,(R Z4902 u76 76),Z1369,Z1369⟩,⟨(R u126 Z2384 126),Z5411,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3117,Z6090,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,Z6894,(R u65 Z67 65)⟩,⟨Z882,(R (R Z4475 u36 36) u100 100),Z882,Z882⟩,⟨Z1746,Z5037,Z1746,Z1746⟩,⟨Z2619,(R Z5622 u107 107),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z326 71),Z3737,Z7189,(R u71 Z326 71)⟩,⟨(R u84 Z1022 84),Z4667,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1993 7),Z5271,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z5700 u36 36) u100 100),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4003 u36 36) u76 76) u100 100),(R Z7593 u28 28),(R Z490 u76 76)⟩,⟨(R u84 Z1215 84),(R Z4831 u76 76),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2204,Z5351,Z2204,Z2204⟩,⟨(R Z2930 u128 128),Z5827,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R Z704 u94 94),Z4247,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u84 Z1429 84),Z4939,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2425,(R (R (R Z5445 u36 36) u100 100) u107 107),Z2425,Z2425⟩,⟨(R (R Z3258 u125 125) u128 128),Z6326,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3564,Z6928,(R Z163 u36 36)⟩,⟨(R u84 Z904 84),(R (R Z4511 u36 36) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1814 u100 100),Z5193,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2655,Z5640,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z342 7),Z3787,Z7227,(R u7 Z342 7)⟩,⟨(R u30 Z1078 30),Z4730,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2050,Z5287,Z2050,Z2050⟩,⟨Z2837,Z5761,Z2837,Z2837⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4058,(R (R Z7738 u28 28) u95 95),(R (R Z543 u76 76) u107 107)⟩,⟨(R u57 Z1250 57),(R (R Z4859 u76 76) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2261,Z5378,Z2261,Z2261⟩,⟨(R u121 Z2962 121),Z5855,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4283,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z4960,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2461,Z5471,Z2461,Z2461⟩,⟨Z3341,Z6694,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z6719,(R u1 Z5 1)⟩,⟨Z764,Z4298,Z764,Z764⟩,⟨Z1562,(R (R Z4979 u36 36) u100 100),Z1562,Z1562⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5476 u107 107),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3579,Z6955,(R (R Z189 u76 76) u100 100)⟩,⟨Z909,Z4559,Z909,Z909⟩,⟨Z1885,Z5200,Z1885,Z1885⟩,⟨Z2660,Z5647,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z363 71),Z3803,(R Z7252 u28 28),(R u71 Z363 71)⟩,⟨Z1088,(R Z4741 u76 76),Z1088,Z1088⟩,⟨(R u102 Z2059 102),Z5292,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2849,Z5766,Z2849,Z2849⟩⟩,⟨⟨Z550,Z4071,(R Z7759 u28 28),Z550⟩,⟨(R u121 Z1270 121),(R Z4864 u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5383 u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5861,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3417,(R Z6808 u28 28),(R u65 Z23 65)⟩,⟨Z799,(R Z4335 u107 107),Z799,Z799⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z4997 u36 36) u100 100),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u57 Z2509 57),Z5505,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u102 Z286 102),Z3647,(R Z7043 u28 28),(R u102 Z286 102)⟩,⟨Z958,(R Z4599 u107 107),Z958,Z958⟩,⟨(R u102 Z1953 102),Z5219,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u84 Z2701 84),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u65 Z418 65),Z3837,(R Z7413 u28 28),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),(R Z4780 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5308,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2866,Z5784,Z2866,Z2866⟩⟩,⟨⟨(R u93 Z628 93),Z4114,Z7850,(R u93 Z628 93)⟩,⟨(R Z1339 u94 94),(R Z4884 u76 76),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2332,Z5400,Z2332,Z2332⟩,⟨(R u121 Z3055 121),Z6002,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3449,Z6883,(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4443,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),(R Z5024 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5611,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3712,(R (R Z7128 u28 28) u95 95),(R u7 Z314 7)⟩,⟨(R u84 Z1011 84),Z4639,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 Z1973 102),(R (R Z5250 u36 36) u100 100),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2757,(R (R Z5689 u36 36) u100 100),Z2757,Z2757⟩⟩,⟨⟨Z465,Z3883,Z7518,Z465⟩,⟨Z1184,(R Z4803 u76 76),Z1184,Z1184⟩,⟨Z2180,Z5326,Z2180,Z2180⟩,⟨Z2905,(R Z5810 u107 107),Z2905,Z2905⟩⟩,⟨⟨(R u30 Z669 30),Z4214,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1388 u95 95),Z4927,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2393 126),Z5416,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R Z3123 u128 128),Z6126,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z6899,Z88⟩,⟨(R Z887 u20 20),(R (R Z4490 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1762 u100 100),Z5043,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2634,Z5629,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z331 71),Z3758,Z7198,(R u71 Z331 71)⟩,⟨(R Z1049 u29 29),Z4687,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2010 71),Z5276,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z5705 u36 36) u100 100),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z497,(R Z4022 u76 76),Z7627,Z497⟩,⟨Z1222,(R Z4836 u76 76),Z1222,Z1222⟩,⟨Z2214,(R (R Z5357 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u57 Z2946 57),Z5833,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4262,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1443 u76 76),Z4945,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2437,(R (R Z5450 u36 36) u100 100),Z2437,Z2437⟩,⟨Z3318,Z6434,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3375,Z6744,(R u1 Z11 1)⟩,⟨Z773,Z4305,Z773,Z773⟩,⟨(R Z1574 u29 29),Z4984,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2485,Z5482,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3611,Z6976,(R u7 (R u1 Z206 1) 7)⟩,⟨Z932,Z4564,Z932,Z932⟩,⟨(R Z1896 u38 38),Z5204,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2664,Z5651,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z367 71),Z3818,(R Z7256 u28 28),(R u71 Z367 71)⟩,⟨Z1108,(R Z4747 u76 76),Z1108,Z1108⟩,⟨Z2076,Z5296,Z2076,Z2076⟩,⟨Z2853,Z5771,Z2853,Z2853⟩⟩,⟨⟨Z557,Z4083,(R Z7765 u28 28),Z557⟩,⟨(R u121 Z1277 121),(R (R Z4868 u76 76) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5388 u107 107),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u57 Z3020 57),Z5866,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3425,Z6823,(R u65 Z27 65)⟩,⟨(R Z806 u76 76),Z4362,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1663 1),(R (R Z5001 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R (R (R Z5589 u36 36) u100 100) u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z290,Z3663,Z7068,Z290⟩,⟨(R u84 Z999 84),(R Z4611 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1957 102),Z5237,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2713 u100 100),(R (R (R Z5677 u36 36) u100 100) u107 107),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u65 Z427 65),Z3859,(R Z7449 u28 28),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),(R Z4786 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),Z5312,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2874,Z5788,Z2874,Z2874⟩⟩,⟨⟨(R u93 Z635 93),Z4119,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1355,(R Z4889 u76 76),Z1355,Z1355⟩,⟨(R Z2344 u125 125),Z5404,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3071,Z6022,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3472,Z6887,(R u1 Z44 1)⟩,⟨(R u65 Z849 65),Z4459,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1732,Z5029,Z1732,Z1732⟩,⟨Z2602,Z5615,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z318 71),Z3718,(R Z7136 u28 28),(R u71 Z318 71)⟩,⟨(R u84 Z1015 84),Z4647,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1977,(R (R Z5254 u36 36) u100 100),Z1977,Z1977⟩,⟨(R Z2766 u125 125),(R (R Z5693 u36 36) u100 100),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z483,(R Z3974 u76 76),(R Z7568 u28 28),Z483⟩,⟨(R Z1205 u20 20),(R Z4810 u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2187,Z5344,Z2187,Z2187⟩,⟨Z2916,Z5819,Z2916,Z2916⟩⟩,⟨⟨Z689,(R Z4219 u107 107),Z689,Z689⟩,⟨(R Z1392 u95 95),Z4931,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2404,(R Z5434 u107 107),Z2404,Z2404⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6146,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3524,Z6906,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z892 84),(R (R Z4495 u36 36) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1787 u36 36),Z5048,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2644,Z5633,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z335 7),Z3763,Z7204,(R u7 Z335 7)⟩,⟨(R u93 Z1058 93),Z4714,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2018 71),(R Z5280 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2826,(R Z5754 u107 107),Z2826,Z2826⟩⟩,⟨⟨Z509,(R Z4038 u76 76),Z7661,Z509⟩,⟨(R u84 Z1226 84),(R (R (R Z4842 u36 36) u76 76) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2246,(R (R Z5361 u36 36) u100 100),Z2246,Z2246⟩,⟨(R u121 Z2951 121),Z5838,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4268 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z4949,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨(R Z2449 u107 107),(R Z5464 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3323,Z6518,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,Z6760,(R u1 Z15 1)⟩,⟨Z779,Z4311,Z779,Z779⟩,⟨Z1606,Z4988,Z1606,Z1606⟩,⟨Z2495,Z5488,Z2495,Z2495⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3632,Z6988,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z941 u20 20),Z4574,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1900 102),Z5209,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2668,(R (R Z5665 u36 36) u100 100),Z2668,Z2668⟩⟩,⟨⟨Z386,Z3825,Z7287,Z386⟩,⟨Z1121,(R Z4768 u76 76),Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z5300,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2857,Z5775,Z2857,Z2857⟩⟩,⟨⟨(R Z569 u28 28),Z4094,Z7809,(R Z569 u28 28)⟩,⟨(R u30 Z1293 30),(R (R Z4873 u76 76) u107 107),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5392,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u57 Z3030 57),Z5871,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,(R Z6845 u28 28),(R u65 Z31 65)⟩,⟨(R Z810 u76 76),(R (R Z4423 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1689 65),Z5015,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),(R (R Z5593 u36 36) u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z294,Z3690,Z7078,Z294⟩,⟨(R u84 Z1003 84),(R Z4618 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u102 Z1962 102),Z5241,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2738,(R (R Z5681 u36 36) u100 100),Z2738,Z2738⟩⟩,⟨⟨Z436,Z3863,Z7464,Z436⟩,⟨(R u7 Z1149 7),(R Z4792 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5318 u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2878,(R Z5794 u107 107),Z2878,Z2878⟩⟩,⟨⟨Z652,Z4194,Z652,Z652⟩,⟨(R Z1364 u28 28),(R Z4899 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),Z5408,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6050,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R Z6891 u28 28),(R u65 Z64 65)⟩,⟨Z864,Z4467,Z864,Z864⟩,⟨(R (R Z1738 u36 36) u38 38),Z5034,(R (R Z1738 u36 36) u38 38),(R (R Z1738 u36 36) u38 38)⟩,⟨Z2611,(R Z5619 u107 107),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z322 71),Z3732,Z7164,(R u71 Z322 71)⟩,⟨(R u84 Z1019 84),Z4662,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1987 7),(R Z5268 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2771 u125 125),(R (R Z5697 u36 36) u100 100),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z487 u76 76),(R Z3990 u76 76),(R Z7590 u28 28),(R Z487 u76 76)⟩,⟨(R u84 Z1209 84),(R Z4828 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2196,Z5348,Z2196,Z2196⟩,⟨(R Z2926 u128 128),Z5824,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z701 u94 94),Z4240,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1424,Z4935,Z1424,Z1424⟩,⟨Z2412,Z5440,Z2412,Z2412⟩,⟨(R (R Z3233 u61 61) u64 64),Z6218,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3550,(R Z6923 u95 95),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),(R (R Z4506 u36 36) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,Z5054,Z1791,Z1791⟩,⟨Z2649,Z5637,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z339 7),Z3780,Z7223,(R u7 Z339 7)⟩,⟨Z1072,Z4722,Z1072,Z1072⟩,⟨(R u71 Z2023 71),(R Z5284 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2830,(R Z5758 u107 107),Z2830,Z2830⟩⟩,⟨⟨Z531,Z4054,Z7714,Z531⟩,⟨Z1235,(R (R (R Z4846 u36 36) u76 76) u100 100),Z1235,Z1235⟩,⟨Z2254,Z5375,Z2254,Z2254⟩,⟨(R u121 Z2956 121),Z5849,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4278 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z4954 u36 36) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2453 u107 107),Z5468,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3335,(R Z6594 u95 95),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3388,Z6789,(R u65 Z19 65)⟩,⟨Z787,(R (R Z4322 u36 36) u100 100),Z787,Z787⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z4993 u36 36) u100 100) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2504 u128 128),Z5499,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R Z269 u38 38),Z3641,Z7025,(R Z269 u38 38)⟩,⟨(R u84 Z947 84),Z4587,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1914,Z5214,Z1914,Z1914⟩,⟨Z2693,(R (R Z5669 u36 36) u100 100),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z395 1),Z3829,Z7303,(R u1 Z395 1)⟩,⟨(R Z1127 u94 94),(R (R Z4775 u76 76) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2099 57),Z5304,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2862,Z5779,Z2862,Z2862⟩⟩,⟨⟨Z599,Z4106,Z7827,Z599⟩,⟨Z1322,(R Z4879 u76 76),Z1322,Z1322⟩,⟨(R Z2321 u61 61),Z5396,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u57 Z3034 57),Z5970,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨Z35,Z3443,Z6866,Z35⟩,⟨(R u1 Z819 1),(R Z4434 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1698 65),Z5019,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),(R (R Z5597 u36 36) u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3696,Z7103,(R u7 Z306 7)⟩,⟨(R u84 Z1007 84),Z4627,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1968 102),Z5245,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5685 u36 36) u100 100),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z456,Z3875,Z7483,Z456⟩,⟨(R u71 Z1167 71),(R Z4796 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,Z5322,Z2164,Z2164⟩,⟨Z2897,(R Z5804 u107 107),Z2897,Z2897⟩⟩,⟨⟨Z657,(R (R Z4206 u36 36) u100 100),Z657,Z657⟩,⟨Z1370,Z4921,Z1370,Z1370⟩,⟨(R u126 Z2386 126),Z5412,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3118 u128 128),Z6094,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,Z6895,(R u65 Z68 65)⟩,⟨Z883,(R (R (R Z4478 u36 36) u100 100) u107 107),Z883,Z883⟩,⟨(R u102 Z1755 102),Z5038,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2620,(R Z5623 u107 107),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z327 71),Z3738,(R Z7192 u28 28),(R u71 Z327 71)⟩,⟨Z1023,Z4670,Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z5272,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2807 126),(R (R Z5701 u36 36) u100 100),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z491,(R Z4010 u76 76),(R Z7594 u28 28),Z491⟩,⟨Z1217,(R Z4832 u76 76),Z1217,Z1217⟩,⟨Z2207,(R (R Z5353 u36 36) u100 100),Z2207,Z2207⟩,⟨(R u57 Z2939 57),Z5829,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z705,Z4251,Z705,Z705⟩,⟨(R u84 Z1431 84),(R (R Z4940 u36 36) u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2429,(R (R Z5446 u36 36) u100 100),Z2429,Z2429⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z6330,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3568,Z6929,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z905 84),(R Z4553 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5195,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2656,Z5641,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z343 7),Z3789,Z7232,(R u7 Z343 7)⟩,⟨Z1079,Z4731,Z1079,Z1079⟩,⟨(R (R Z2052 u36 36) u38 38),Z5288,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2838,Z5762,Z2838,Z2838⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4059,(R (R Z7739 u28 28) u95 95),(R (R Z544 u76 76) u107 107)⟩,⟨(R u57 Z1251 57),(R Z4860 u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2264 u36 36),Z5379,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u121 Z2963 121),Z5856,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4286,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z4962,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2463,Z5472,Z2463,Z2463⟩,⟨Z3351,Z6706,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,Z6720,(R u1 Z6 1)⟩,⟨Z765,Z4299,Z765,Z765⟩,⟨Z1563,Z4981,Z1563,Z1563⟩,⟨(R Z2479 u64 64),(R Z5478 u107 107),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z194,Z3602,(R Z6961 u28 28),Z194⟩,⟨Z910,Z4561,Z910,Z910⟩,⟨Z1888,Z5201,Z1888,Z1888⟩,⟨Z2661,Z5648,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z364 71),Z3805,(R Z7253 u28 28),(R u71 Z364 71)⟩,⟨(R u30 Z1090 30),(R Z4743 u76 76),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u102 Z2070 102),Z5293,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2850,Z5767,Z2850,Z2850⟩⟩,⟨⟨Z551,(R (R Z4074 u36 36) u100 100),(R Z7760 u28 28),Z551⟩,⟨(R u121 Z1271 121),(R Z4865 u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5384 u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5862,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3420,Z6814,(R u65 Z24 65)⟩,⟨Z800,Z4338,Z800,Z800⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z4998 u36 36) u100 100),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u57 Z2512 57),Z5506,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z287,Z3649,Z7049,Z287⟩,⟨Z969,(R Z4602 u107 107),Z969,Z969⟩,⟨(R u102 Z1954 102),Z5220,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u84 Z2705 84),(R (R (R Z5674 u36 36) u100 100) u107 107),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u65 Z421 65),Z3840,Z7418,(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),(R Z4781 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z5309,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2869,Z5785,Z2869,Z2869⟩⟩,⟨⟨Z629,Z4115,Z7851,Z629⟩,⟨(R Z1340 u94 94),(R Z4885 u76 76),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2334,Z5401,Z2334,Z2334⟩,⟨(R u121 Z3057 121),Z6006,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3469,Z6884,(R u1 Z40 1)⟩,⟨(R u65 Z843 65),Z4447,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R Z5025 u107 107),Z1706,Z1706⟩,⟨(R (R Z2582 u54 54) u58 58),Z5612,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3713,(R Z7130 u28 28),(R u7 Z315 7)⟩,⟨(R u84 Z1012 84),Z4642,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z1974 102),(R (R Z5251 u36 36) u100 100),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2758,(R (R Z5690 u36 36) u100 100),Z2758,Z2758⟩⟩,⟨⟨Z472,Z3884,(R (R Z7522 u28 28) u95 95),Z472⟩,⟨Z1197,(R (R Z4804 u76 76) u107 107),Z1197,Z1197⟩,⟨Z2183,(R (R Z5340 u36 36) u100 100),Z2183,Z2183⟩,⟨Z2908,(R Z5812 u107 107),Z2908,Z2908⟩⟩,⟨⟨Z679,Z4215,Z679,Z679⟩,⟨(R Z1389 u95 95),(R Z4928 u107 107),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5417,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R u126 Z3204 126),(R Z6134 u95 95),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3517,Z6900,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z888 u20 20),(R (R Z4491 u36 36) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1765,Z5044,Z1765,Z1765⟩,⟨Z2635,Z5630,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z332 71),Z3759,Z7199,(R u71 Z332 71)⟩,⟨(R u93 Z1051 93),Z4691,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2012 71),(R Z5277 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2816 126),(R (R Z5706 u36 36) u100 100),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z499,(R Z4023 u76 76),Z7628,Z499⟩,⟨Z1223,(R (R (R Z4839 u36 36) u76 76) u100 100),Z1223,Z1223⟩,⟨Z2242,(R (R Z5358 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u57 Z2947 57),Z5834,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4263,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1490 93),Z4946,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2441,(R (R Z5451 u36 36) u100 100),Z2441,Z2441⟩,⟨Z3319,Z6438,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,Z6749,(R u1 Z12 1)⟩,⟨Z774,Z4306,Z774,Z774⟩,⟨(R Z1577 u29 29),Z4985,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2487,Z5484,Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3613,Z6978,(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,Z4567,Z935,Z935⟩,⟨Z1897,Z5205,Z1897,Z1897⟩,⟨Z2665,Z5652,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z368 71),Z3821,(R Z7261 u95 95),(R u71 Z368 71)⟩,⟨Z1112,(R Z4748 u76 76),Z1112,Z1112⟩,⟨(R Z2081 u100 100),Z5297,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2854,Z5772,Z2854,Z2854⟩⟩,⟨⟨Z559,(R Z4086 u107 107),(R Z7767 u28 28),Z559⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z4869 u76 76) u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2295,(R Z5389 u107 107),Z2295,Z2295⟩,⟨(R u57 Z3021 57),Z5868,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3427,Z6835,(R u65 Z28 65)⟩,⟨(R Z807 u76 76),Z4366,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5012 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),(R (R Z5590 u36 36) u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u102 Z291 102),Z3665,Z7069,(R u102 Z291 102)⟩,⟨(R u84 Z1000 84),(R Z4612 u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u102 Z1959 102),(R Z5238 u107 107),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2719,(R (R (R Z5678 u36 36) u100 100) u107 107),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z428 65),Z3860,(R Z7452 u28 28),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z4787 u36 36) u76 76) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z5314,Z2136,Z2136⟩,⟨Z2875,(R Z5790 u107 107),Z2875,Z2875⟩⟩,⟨⟨(R u93 Z641 93),Z4190,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1358,(R Z4891 u76 76),Z1358,Z1358⟩,⟨(R Z2345 u125 125),Z5405,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6030,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3475,Z6888,(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z4461,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5030,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2607,Z5616,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z319 71),Z3719,(R Z7141 u95 95),(R u71 Z319 71)⟩,⟨(R u84 Z1016 84),Z4654,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u7 Z1981 7),(R (R Z5255 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2767 u125 125),(R (R Z5694 u36 36) u100 100),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z484,(R Z3975 u76 76),(R Z7578 u28 28),Z484⟩,⟨Z1206,(R Z4811 u76 76),Z1206,Z1206⟩,⟨Z2188,Z5345,Z2188,Z2188⟩,⟨Z2920,Z5820,Z2920,Z2920⟩⟩,⟨⟨Z691,Z4223,Z691,Z691⟩,⟨(R Z1393 u95 95),Z4932,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2406,Z5435,Z2406,Z2406⟩,⟨Z3211,Z6150,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3545,Z6917,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z894 84),(R (R Z4498 u36 36) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1788 u36 36),Z5051,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2645,Z5634,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z336 7),Z3775,(R Z7205 u28 28),(R u7 Z336 7)⟩,⟨(R u93 Z1060 93),Z4715,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2019 71),(R Z5281 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2827,(R Z5755 u107 107),Z2827,Z2827⟩⟩,⟨⟨Z514,(R Z4042 u76 76),Z7676,Z514⟩,⟨(R u84 Z1227 84),(R (R (R Z4843 u36 36) u76 76) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2248,(R (R Z5362 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u121 Z2952 121),Z5840,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4274,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z4950,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2450 u107 107),Z5465,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3326,Z6526,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,Z6761,(R u1 Z16 1)⟩,⟨Z780,Z4318,Z780,Z780⟩,⟨(R u30 Z1608 30),Z4989,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2498,Z5496,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3633,(R Z6996 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z942 u20 20),Z4575,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1902 102),(R (R Z5210 u36 36) u100 100),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2671,(R (R Z5666 u36 36) u100 100),Z2671,Z2671⟩⟩,⟨⟨Z387,Z3826,Z7288,Z387⟩,⟨(R Z1123 u94 94),(R Z4771 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2093 57),Z5301,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2858,Z5776,Z2858,Z2858⟩⟩,⟨⟨(R Z570 u28 28),Z4095,Z7812,(R Z570 u28 28)⟩,⟨(R u30 Z1305 30),(R (R Z4875 u76 76) u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5393,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u57 Z3031 57),Z5872,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R Z6846 u28 28),(R u65 Z32 65)⟩,⟨Z811,(R (R Z4424 u36 36) u100 100),Z811,Z811⟩,⟨(R u65 Z1692 65),Z5016,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R (R Z5594 u36 36) u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3691,Z7079,(R u7 Z302 7)⟩,⟨(R u84 Z1004 84),(R Z4619 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1963 102),Z5242,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5682 u36 36) u100 100),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z440,Z3864,Z7465,Z440⟩,⟨(R u71 Z1158 71),(R Z4793 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5319,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2884,(R Z5796 u107 107),Z2884,Z2884⟩⟩,⟨⟨Z653,Z4202,Z653,Z653⟩,⟨(R Z1365 u28 28),(R Z4900 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),Z5409,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3105,(R Z6066 u95 95),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R Z6892 u95 95),(R u65 Z65 65)⟩,⟨Z871,(R (R Z4473 u36 36) u100 100),Z871,Z871⟩,⟨(R u102 Z1743 102),Z5035,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2612,(R Z5620 u107 107),Z2612,Z2612⟩⟩,⟨⟨(R u71 Z324 71),Z3733,Z7167,(R u71 Z324 71)⟩,⟨(R u84 Z1020 84),Z4663,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1990 7),Z5269,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2800 126),(R (R Z5698 u36 36) u100 100),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z3998 u76 76),(R Z7591 u28 28),(R Z488 u76 76)⟩,⟨Z1210,(R (R Z4829 u76 76) u107 107),Z1210,Z1210⟩,⟨Z2198,Z5349,Z2198,Z2198⟩,⟨(R Z2928 u128 128),Z5825,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z702 u94 94),Z4243,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u84 Z1425 84),Z4936,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2413,Z5441,Z2413,Z2413⟩,⟨(R (R Z3234 u61 61) u64 64),Z6222,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3551,Z6924,Z141⟩,⟨(R u84 Z902 84),(R (R Z4508 u36 36) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1803,Z5055,Z1803,Z1803⟩,⟨Z2651,Z5638,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z340 7),Z3782,Z7224,(R u7 Z340 7)⟩,⟨Z1076,Z4723,Z1076,Z1076⟩,⟨Z2030,Z5285,Z2030,Z2030⟩,⟨Z2832,(R Z5759 u107 107),Z2832,Z2832⟩⟩,⟨⟨(R Z540 u76 76),Z4055,Z7727,(R Z540 u76 76)⟩,⟨(R u57 Z1239 57),(R (R (R Z4847 u36 36) u76 76) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2255,Z5376,Z2255,Z2255⟩,⟨(R u121 Z2957 121),Z5851,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4279 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z4956,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2454,Z5469,Z2454,Z2454⟩,⟨Z3337,Z6674,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3390,Z6790,(R u65 Z20 65)⟩,⟨Z788,(R (R Z4323 u36 36) u100 100),Z788,Z788⟩,⟨Z1649,(R (R Z4994 u36 36) u100 100),Z1649,Z1649⟩,⟨(R Z2505 u128 128),Z5502,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R Z270 u38 38),Z3642,Z7035,(R Z270 u38 38)⟩,⟨(R u84 Z948 84),(R Z4590 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1923,Z5215,Z1923,Z1923⟩,⟨(R u84 Z2696 84),(R (R Z5670 u36 36) u100 100),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u1 Z398 1),Z3830,(R Z7322 u28 28),(R u1 Z398 1)⟩,⟨(R Z1128 u94 94),(R Z4776 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2100 57),Z5305,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2863,Z5780,Z2863,Z2863⟩⟩,⟨⟨(R Z620 u29 29),Z4107,Z7828,(R Z620 u29 29)⟩,⟨Z1328,(R Z4881 u76 76),Z1328,Z1328⟩,⟨Z2323,Z5397,Z2323,Z2323⟩,⟨(R u121 Z3045 121),Z5978,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3445,Z6867,(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z4435 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5020,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z5608 u107 107),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z308 7),Z3707,Z7112,(R u7 Z308 7)⟩,⟨(R u84 Z1008 84),Z4630,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1969 102),Z5246,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2745 u61 61),(R (R Z5686 u36 36) u100 100),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z459,Z3880,Z7484,Z459⟩,⟨(R u71 Z1171 71),(R Z4797 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,Z5323,Z2166,Z2166⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5805 u107 107),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4207 u36 36) u100 100),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1375,Z4922,Z1375,Z1375⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5413,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R Z3119 u128 128),Z6098,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,Z6896,(R u65 Z69 65)⟩,⟨Z884,(R (R Z4482 u36 36) u100 100),Z884,Z884⟩,⟨(R u102 Z1756 102),Z5039,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2623,Z5625,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z328 71),Z3739,(R Z7193 u95 95),(R u71 Z328 71)⟩,⟨Z1027,Z4671,Z1027,Z1027⟩,⟨(R u7 Z1996 7),Z5273,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2809 126),(R (R Z5702 u36 36) u100 100),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4014 u76 76) u107 107),(R Z7595 u28 28),(R Z492 u76 76)⟩,⟨(R u84 Z1219 84),(R Z4833 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2210,(R (R (R Z5354 u36 36) u100 100) u107 107),Z2210,Z2210⟩,⟨(R u57 Z2940 57),Z5830,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4254,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1433,Z4942,Z1433,Z1433⟩,⟨Z2430,(R (R Z5447 u36 36) u100 100),Z2430,Z2430⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z6334,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3572,Z6930,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z906 84),(R Z4554 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5196 u36 36) u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2657,Z5642,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z344 7),Z3799,Z7244,(R u7 Z344 7)⟩,⟨(R u30 Z1081 30),(R Z4734 u76 76),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5289,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2839,Z5763,Z2839,Z2839⟩⟩,⟨⟨(R Z545 u107 107),Z4062,(R Z7750 u28 28),(R Z545 u107 107)⟩,⟨(R Z1256 u29 29),(R Z4861 u76 76),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R Z2266 u36 36),Z5380,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R (R u121 Z2964 121) u125 125),Z5858,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z754 u95 95),Z4287,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u30 (R Z1521 u29 29) 30),Z4963,(R u30 (R Z1521 u29 29) 30),(R u30 (R Z1521 u29 29) 30)⟩,⟨Z2472,(R Z5473 u107 107),Z2472,Z2472⟩,⟨Z3352,Z6713,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41035 ok41035)
