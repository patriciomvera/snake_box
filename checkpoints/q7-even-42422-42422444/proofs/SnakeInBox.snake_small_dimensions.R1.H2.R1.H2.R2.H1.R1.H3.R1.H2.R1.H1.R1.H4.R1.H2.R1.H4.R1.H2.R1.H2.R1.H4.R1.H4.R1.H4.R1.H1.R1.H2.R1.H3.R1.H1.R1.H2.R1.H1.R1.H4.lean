import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s39527 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359063) (lf 972891875701358672) (lf 90117)) (node (lf 11476983971) (lf 8412526031313100505116) (lf 11476983971) (lf 11476983971)) (node (lf 14564335815) (lf 8855464076158700388406) (lf 14564335815) (lf 14564335815)) (node (lf 109412288176133265261609034) (lf 747672311913824264) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112710479093893) (lf 3473789) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204361732267) (lf 7527046293573482151976) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 128657222615126) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 855760901994168332) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 1117010364392734806) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328744) (lf 102266124582956) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777753) (lf 9150593983432754987092) (lf 1777753) (lf 1777753)) (node (lf 140753327849660) (lf 8191075029336124031002) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 18143888236557) (lf 1080966172666970136) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 116560312827956) (lf 12684992669) (lf 12684992669)) (node (lf 53332690051161) (lf 9150666053121420951658) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260711) (lf 7969849215037097885734) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (node (lf 15369412741) (lf 112160655638556) (lf 15369412741) (lf 15369412741)) (node (lf 12175328513094792527882) (lf 131953878499386) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584194637) (lf 909801898499457032) (lf 7584194637) (lf 7584194637))) (node (node (lf 647215) (lf 116557292929048) (lf 647215) (lf 647215)) (node (lf 11068532865974057410602) (lf 7822257249148155150376) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 16174948559) (lf 131956831289446) (lf 16174948559) (lf 16174948559)) (node (lf 1085498367919390896) (lf 7305631310497920057364) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 84022336846697872777953286) (lf 1080949679992307736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691307031) (lf 8633995055385167888428) (lf 3691307031) (lf 3691307031)) (node (lf 16711885015) (lf 9372062998708729348180) (lf 16711885015) (lf 16711885015)) (node (lf 17249018081) (lf 891797395594592282) (lf 17249018081) (lf 17249018081))) (node (node (lf 6936696433977169445004) (lf 1035940071326973976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1144019321196298414) (lf 8412670159695316156468) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 141302345441441) (lf 87969185464352) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260721) (lf 8781442906086034505770) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221601413) (lf 3441003) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 9150503880653881835548) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132727140421) (lf 9371954898024021098554) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 8191020978444014092300) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 1053941277911760948) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 9150503887250951602216) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 8634040108973627719756) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089209) (lf 6493974572352735019030) (lf 2089209) (lf 2089209))) (node (node (lf 1677910037) (lf 918828887084204056) (lf 1677910037) (lf 1677910037)) (node (lf 8120508441) (lf 9150548925446248644652) (lf 8120508441) (lf 8120508441)) (node (lf 6510321693) (lf 9150639020528540401750) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 765699904562872352) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 1144031961552699416) (lf 6375858207) (lf 6375858207)) (node (lf 13758931139) (lf 8633913996089433210934) (lf 13758931139) (lf 13758931139)) (node (lf 15839568068) (lf 630578721601978376) (lf 15839568068) (lf 15839568068)) (node (lf 3277119) (lf 8781623053369664536624) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740061028098481635332) (lf 3424627) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288670217) (lf 8486529180390187106332) (lf 3288670217) (lf 3288670217)) (node (lf 8707854107422429315212) (lf 125358016593996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 7010483400919983849484) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14027071633) (lf 15301927012) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 9150611973642008690728) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775721031) (lf 9371981929517390020684) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040507) (lf 7969849206241004863510) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 954863182198259736) (lf 1269787) (lf 1269787)) (node (lf 104466222637226) (lf 9150666019036560490540) (lf 104466222637226) (lf 104466222637226)) (node (lf 69825498701855) (lf 9150666047623862812768) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162395) (lf 891800694129475616) (lf 3162395) (lf 3162395))) (node (node (lf 10625473221738958618640) (lf 1144046255204073496) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 56630687883331) (lf 8633995060882726027318) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755045) (lf 7010456377123196321800) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391821) (lf 8781587032269226901566) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3342681) (lf 8781650096957661364312) (lf 155659)) (node (lf 12148121763) (lf 100066027552796) (lf 12148121763) (lf 12148121763)) (node (lf 14027366537) (lf 9150620988537844842550) (lf 14027366537) (lf 14027366537)) (node (lf 131407546245323) (lf 7010555456314998652936) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 918820095555379332) (lf 3383707) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129204361715875) (lf 9150359772062875484200) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972615) (lf 125359358771296) (lf 14966972615) (lf 14966972615)) (node (lf 62129454063665) (lf 8191327223218675843084) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626117) (lf 1053965467167572064) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080961228892078224) (lf 117659287601196) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769431) (lf 8855464092651374805076) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884832075838) (lf 8191102050933888303130) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 33537050976269) (lf 14227767320) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705583) (lf 126455917625396) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332689952801) (lf 666609718516678668) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 882796793409601574) (lf 3195179) (lf 3195179)))) (node (node (node (lf 873787397950718084) (lf 3506533) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026919682631024772) (lf 125354795368476) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 129206375243971) (lf 8486421110491804434490) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315497005) (lf 5534689831825006821388) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433745) (lf 954848891969896476) (lf 1433745) (lf 1433745)) (node (lf 11879686315) (lf 116559507521576) (lf 11879686315) (lf 11879686315)) (node (lf 132506252353741) (lf 136355146301546) (lf 132506252353741) (lf 132506252353741)) (node (lf 958547) (lf 747678908983590932) (lf 958547) (lf 958547))) (node (node (lf 84023517546408279781031942) (lf 819747494782369816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819292311) (lf 7896161321232462676012) (lf 12819292311) (lf 12819292311)) (node (lf 1117015867454570708) (lf 8855446079352376918102) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3252619) (lf 999883786651680794) (lf 3252619) (lf 3252619))) (node (node (lf 8117414155484147122316) (lf 1008922871206674456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9371806279240076607646) (lf 9371900851529957670964) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9445746397716005126304) (lf 114357464531024) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424565) (lf 882798992432857130) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3162479) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 8486457122796149047324) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939109294114947084) (lf 9371972912422530613306) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438324327) (lf 6124994649384040972300) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957257) (lf 12214255623) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 8855392010868080934952) (lf 7449468967) (lf 7449468967)) (node (lf 102762974708232082422267924) (lf 8634085144969901506636) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089191) (lf 8191075027137100775446) (lf 2089191) (lf 2089191))) (node (node (lf 1677910025) (lf 1026915279751708696) (lf 1677910025) (lf 1677910025)) (node (lf 34638710399019) (lf 8855446056262632734764) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843421) (lf 9372062999808240975958) (lf 1843421) (lf 1843421)) (node (lf 3211535) (lf 7969786161343779700768) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 1117015860944044056) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 117659958689846) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 6124985639985762959368) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 8781532989073698357310) (lf 3162439) (lf 3162439)))) (node (node (node (lf 756683911430455428) (lf 3375481) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879653543) (lf 9371972895929856196636) (lf 11879653543) (lf 11879653543)) (node (lf 5436465223) (lf 139651667968076) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735727) (lf 7010510422517748121612) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675923) (lf 15704580202) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 9150666016837537234984) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 9150666036628746534988) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007709) (lf 7453367393773962166294) (lf 1007709) (lf 1007709))) (node (node (lf 102815008792731) (lf 1035927976698888216) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 7527091336166825705524) (lf 1548349) (lf 1548349)) (node (lf 12913288357932668928030) (lf 9150621013826612281444) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326235) (lf 972865487422292000) (lf 3326235) (lf 3326235))) (node (node (lf 123705863938193) (lf 7822176177757792567324) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504854511622) (lf 8265096208204882935862) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66527500754985) (lf 7010483398720960593928) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539277) (lf 999903577860980798) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548883) (lf 3293535) (lf 548883) (lf 548883)) (node (lf 11611218053) (lf 8855256896282189807644) (lf 11611218053) (lf 11611218053)) (node (lf 114362498449544) (lf 9372062982216054931510) (lf 114362498449544) (lf 114362498449544)) (node (lf 129758144315562) (lf 7305766411889671651336) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 253969) (lf 3506559) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 7527091329569755938856) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1712209) (lf 136354475212896) (lf 1712209) (lf 1712209)) (node (lf 132507192107185) (lf 7969669061156398088212) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 810733704834072708) (lf 819740897712504856) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482805) (lf 128654404042796) (lf 1482805) (lf 1482805)) (node (lf 53332287332377) (lf 8855473099850629562452) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114718431) (lf 7231979445490303877146) (lf 17114718431) (lf 17114718431))) (node (node (lf 88521223397525) (lf 15435874328) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732696719070564040734) (lf 139650057355316) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12986944728738332016672) (lf 792710508485935116) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391789) (lf 909818391173873702) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3424615) (lf 4630585349) (lf 4630585349)) (node (lf 56628540153895) (lf 136349911810076) (lf 56628540153895) (lf 56628540153895)) (node (lf 15772246211) (lf 8412670162993851039802) (lf 15772246211) (lf 15772246211)) (node (lf 15906726061) (lf 6272559594774731063308) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695879) (lf 11275395112) (lf 1695879) (lf 1695879)) (node (lf 12685025453) (lf 126455112319016) (lf 12685025453) (lf 12685025453)) (node (lf 15101206673) (lf 8265096220299510841420) (lf 15101206673) (lf 15101206673)) (node (lf 811091) (lf 855765300040679444) (lf 811091) (lf 811091))) (node (node (lf 118209782210711) (lf 963862685005709336) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421721) (lf 8634031084182186917932) (lf 3691421721) (lf 3691421721)) (node (lf 14899970250) (lf 8634103164865969160278) (lf 14899970250) (lf 14899970250)) (node (lf 3482023) (lf 7305658338692754096160) (lf 3482023) (lf 3482023))) (node (node (lf 2214846487) (lf 1080980466318344216) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 9150611980239078457396) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 5682227753418909384712) (lf 7181475939) (lf 7181475939)) (node (lf 3227961) (lf 972870984980430890) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 9371900838335818137628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301387) (lf 9150639005135377612858) (lf 121510062301387) (lf 121510062301387)) (node (lf 110621361578709332567834670) (lf 7453160222693544607756) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9731940489) (lf 1080963973643681803) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 9150548923247225389096) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 8486529206778466173004) (lf 119311307415701) (lf 119311307415701)) (node (lf 1892535) (lf 7305658333195195957270) (lf 1892535) (lf 1892535))) (node (node (lf 2214797333) (lf 1144008871808172056) (lf 2214797333) (lf 2214797333)) (node (lf 32439015923739) (lf 8855464070661142249516) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 9371972933313251541088) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 7231979448788838760480) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 1144039658134208536) (lf 12819095703) (lf 12819095703)) (node (lf 13758931077) (lf 128655075131446) (lf 13758931077) (lf 13758931077)) (node (lf 13208364209916567371846) (lf 666607518621007880) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3293511) (lf 8781541996272953114686) (lf 3293511) (lf 3293511)))) (node (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 96768366002312) (lf 8855491083462813499420) (lf 96768366002312) (lf 96768366002312)) (node (lf 6375989323) (lf 126458065109076) (lf 6375989323) (lf 6375989323)) (node (lf 140203773485263) (lf 792710507210866700) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403094675) (lf 17046757502) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 7822230229749414133804) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967054551) (lf 8412679184486756958292) (lf 14967054551) (lf 14967054551)) (node (lf 761917) (lf 7674755344256643710998) (lf 761917) (lf 761917))) (node (node (lf 12550643867) (lf 1144014369366392856) (lf 12550643867) (lf 12550643867)) (node (lf 4094074925) (lf 9371765743541136310324) (lf 4094074925) (lf 4094074925)) (node (lf 15101321423) (lf 9371999957110039068772) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 7969759143044550311974) (lf 3522845) (lf 3522845))) (node (node (lf 1008894837821505680) (lf 7822194192156302082076) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503777987) (lf 9150539923744552026166) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642281) (lf 720650714149552136) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293521) (lf 1071964470836527172) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 15369314437) (lf 8412553052910864777244) (lf 15369314437) (lf 15369314437)) (node (lf 1663051) (lf 123157785346106) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 7453367386077380771848) (lf 7315742821) (lf 7315742821))) (node (node (lf 385035) (lf 98965106622488) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 8486322021404397453352) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078771728) (lf 131956697071716) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507057660081) (lf 7305604288900155785236) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230220957683957892) (lf 1008892084880637976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12617949332) (lf 7822338316140471222316) (lf 12617949332) (lf 12617949332)) (node (lf 12691900407449987498008) (lf 9150639019429028773972) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 17249067257) (lf 8781505947684724785178) (lf 17249067257) (lf 17249067257))) (node (node (lf 103914386186389) (lf 17046683672) (lf 103914386186389) (lf 103914386186389)) (node (lf 140200551866551) (lf 8486421107193269551156) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025113761) (lf 720658412006014998) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 999890383721447462) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122437) (lf 3309929) (lf 1122437) (lf 1122437)) (node (lf 88859811120682653817520134) (lf 8412634117704157593628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140427) (lf 8265105217603160948794) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906676941) (lf 7305577262904345001996) (lf 15906676941) (lf 15906676941))) (node (node (lf 927837191354318982) (lf 819754097288069172) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719403) (lf 139649252048936) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 8855392030659290234956) (lf 5839167571) (lf 5839167571)) (node (lf 991349) (lf 8191327227616722354196) (lf 991349) (lf 991349))) (node (node (lf 963870386419851398) (lf 1116985074618007576) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8120623129) (lf 8412679162496524402732) (lf 8120623129) (lf 8120623129)) (node (lf 14899822746) (lf 8634112172065223917654) (lf 14899822746) (lf 14899822746)) (node (lf 3211529) (lf 7010528447911373914144) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 1026938369496236056) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 9150639001836842729524) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418583777378) (lf 7010393326728413020168) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3391803) (lf 7969876242132420296752) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 8486511165991677591580) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854109071898132676) (lf 9372062984415078187066) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110621361574202983892762670) (lf 7010456379322219577356) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805715081) (lf 14362402902) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 9150593959243499175976) (lf 16040452267) (lf 16040452267)) (node (lf 120960574849172) (lf 9371972922318135263308) (lf 120960574849172) (lf 120960574849172)) (node (lf 8121032793) (lf 7010555464011580047382) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214797321) (lf 963869282075574296) (lf 2214797321) (lf 2214797321)) (node (lf 105016045559979) (lf 9371981911925203976236) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832803997) (lf 9371981940512506298464) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 8191210140623480274976) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 1144040757645852696) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 7822338321638029361206) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 7969669054559328321544) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 8781560010671462629438) (lf 3244363) (lf 3244363)))) (node (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 9372026939125384740892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 139652204838996) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 7453340366678639755276) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004497941) (lf 1026937272333533268) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833321) (lf 7822239236948668891180) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976533143) (lf 8412724220483030745172) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105533) (lf 7010483408616565243930) (lf 2105533) (lf 2105533))) (node (node (lf 12550627475) (lf 963872580610506776) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 8633913994989921583156) (lf 12685107373) (lf 12685107373)) (node (lf 14967038111) (lf 9150639029324633423974) (lf 14967038111) (lf 14967038111)) (node (lf 3293473) (lf 7969786164642314584102) (lf 3293473) (lf 3293473))) (node (node (lf 2886000675) (lf 6715425576528734748700) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 8855446061760190873654) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860028456) (lf 7305658325498614562824) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3424597) (lf 8781623065464292442182) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 8781623070961850581072) (lf 155653)) (node (lf 11611218083) (lf 8633886960198017777692) (lf 11611218083) (lf 11611218083)) (node (lf 14027382921) (lf 9150611981338590085174) (lf 14027382921) (lf 14027382921)) (node (lf 109412288176133265261609002) (lf 8781397851398063046664) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112711552835717) (lf 3506557) (lf 112711552835717) (lf 112711552835717)) (node (lf 102815948431523) (lf 8412490009113151242280) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 131955757547606) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913489) (lf 8781505939988143390732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626131) (lf 1144031961552699403) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855234388183685070992) (lf 9371783753541599313964) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348821) (lf 9371954912317672259668) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 720660609754202138) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477275) (lf 1116994970222805016) (lf 33537319477275) (lf 33537319477275)) (node (lf 851282596235411612) (lf 117659824472116) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 53332690051153) (lf 9372026982006338224234) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309863) (lf 8191210143922015158310) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 810742502202294404) (lf 116558702215196) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 13893214411) (lf 136351925076026) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 936823496263729160) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723245044590002182) (lf 126452897726488) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90673421238059478307651596) (lf 8264979106917989695528) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101206733) (lf 136354877866086) (lf 15101206733) (lf 15101206733)) (node (lf 9445818464107209818288) (lf 7969714097152671875092) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84023517438318590189256710) (lf 1116978477548142616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 8855355984270085161004) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 8412724221582542372950) (lf 15101272277) (lf 15101272277)) (node (lf 17248952545) (lf 936833391868379162) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117288054694580748428) (lf 1080976068271767576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1144019321196298398) (lf 8486457135990288580660) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9445746397716005191888) (lf 855777395541000234) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309873) (lf 7969849217236121141290) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1220741) (lf 3457387) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 9371864809538799108124) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 8486529196882861523002) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929895) (lf 666609717644263436) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957261) (lf 1080962875676033076) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 8265096200508301541416) (lf 4228243499) (lf 4228243499)) (node (lf 51132995510293) (lf 8855401037858544992332) (lf 51132995510293) (lf 51132995510293)) (node (lf 2040039) (lf 7010483406417541988374) (lf 2040039) (lf 2040039))) (node (node (lf 18143619768329) (lf 954857684640038936) (lf 18143619768329) (lf 18143619768329)) (node (lf 1405152774043533336) (lf 9371909854331165917228) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6241820749) (lf 9371999949413457674326) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 7010555469509138186272) (lf 3195149) (lf 3195149))) (node (node (lf 10805829787) (lf 1026943867054456856) (lf 10805829787) (lf 10805829787)) (node (lf 14295802051) (lf 9371783759039157452854) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 5534689829625983565832) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 1071953475720249392) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740061028098951421958) (lf 3473779) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7046832169) (lf 8634103132980131954716) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898083468) (lf 126457528238156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058063) (lf 7305631306099873546252) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14027202705) (lf 15301640203) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 8855473075661373751336) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 8855491109851092566092) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007723) (lf 8191210135125922136086) (lf 1007723) (lf 1007723))) (node (node (lf 85231410240267290920763402) (lf 963870381587218456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466222637210) (lf 9372026947921477763116) (lf 104466222637210) (lf 104466222637210)) (node (lf 69825364418639) (lf 9372026976508780085344) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195163) (lf 936836690403262496) (lf 3195163) (lf 3195163))) (node (node (lf 87046200935750735069642768) (lf 1144050653250650136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027664488512300269574) (lf 9150503894947532996662) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731273498665) (lf 7305604282303086018568) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440973) (lf 8191327250706466537534) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286731) (lf 3211615) (lf 1071975465952804952) (lf 286731)) (node (lf 15369347235) (lf 7527091322972686172188) (lf 15369347235) (lf 15369347235)) (node (lf 14564237449) (lf 8855491097756464660534) (lf 14564237449) (lf 14564237449)) (node (lf 131407411765419) (lf 7674638242969750470664) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 918828891648401540) (lf 3408255) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129205167055019) (lf 98967321215016) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 126458870415456) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992464) (lf 972854492306014220) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117108525670533) (lf 1117015860944044043) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 123156845821996) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348761) (lf 9150611997831264501844) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884831944766) (lf 747682207518474266) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 85837127663781805736280084) (lf 14362001432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 69823216705567) (lf 128654940913716) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332287299617) (lf 666609718919331852) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 7969885243834116915238) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 126454307012636) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 9371864826031473524794) (lf 15772262603) (lf 15772262603)) (node (lf 16175177963) (lf 5682263784414951669772) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695889) (lf 1008892087498440732) (lf 1695889) (lf 1695889)) (node (lf 12684992683) (lf 117659019165736) (lf 12684992683) (lf 12684992683)) (node (lf 123709085556881) (lf 139653681234026) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007715) (lf 7010528441314304147476) (lf 1007715) (lf 1007715))) (node (node (lf 100615985488019) (lf 11274616856) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282290327) (lf 8265096202707324796972) (lf 12282290327) (lf 12282290327)) (node (lf 14967087307) (lf 9150593984532266614870) (lf 14967087307) (lf 14967087307)) (node (lf 3318163) (lf 6272640670563140157472) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615890572) (lf 1026937269984591896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 8486529193584326639668) (lf 1597507) (lf 1597507)) (node (lf 9445746397715736690848) (lf 118755511042136) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3473717) (lf 7969885246033140170794) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3260783) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 8634031075386093895708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939107644646129676) (lf 9150620990736868098106) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076833839) (lf 6493929530858903093260) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288604689) (lf 12214919222) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 9150539916047970631720) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726246480931749908) (lf 8855446073854818779212) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089175) (lf 720658410730946582) (lf 2089175) (lf 2089175))) (node (node (lf 48929945346057) (lf 1053936877918584856) (lf 48929945346057) (lf 48929945346057)) (node (lf 33539064422427) (lf 9150593961442522431532) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810645) (lf 8634103170363527299168) (lf 1810645) (lf 1810645)) (node (lf 3244303) (lf 8191147090228696973344) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 1144037459110920216) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 123157516910646) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365639) (lf 6493920521460625080328) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211591) (lf 7969885257028256448574) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 11342766217) (lf 8634112140179386712092) (lf 11342766217) (lf 11342766217)) (node (lf 6376005711) (lf 117661971955796) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485287) (lf 747674510937079820) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1812111379) (lf 16107044871) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126824) (lf 9372062974519473537064) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12617996333166656897094) (lf 9372026965513663807564) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 958557) (lf 7674728322658879438870) (lf 958557) (lf 958557))) (node (node (lf 10671595675) (lf 1053942375476805656) (lf 10671595675) (lf 10671595675)) (node (lf 4094124085) (lf 8412535051706494795828) (lf 4094124085) (lf 4094124085)) (node (lf 105785658228184424395685918) (lf 9371981942711529554020) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391773) (lf 999887085186564128) (lf 3391773) (lf 3391773))) (node (node (lf 88521290514576) (lf 8264898035527627112476) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821735768159698950) (lf 8412670160794827784246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 7305631303900850290696) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178833) (lf 8781650082664010203198) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 15369347241) (lf 102265050841116) (lf 15369347241) (lf 15369347241)) (node (lf 118760544960648) (lf 112162668904506) (lf 118760544960648) (lf 118760544960648)) (node (lf 130857655943338) (lf 7969849198544423469064) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 385041) (lf 3539327) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 7822239234749645635624) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 62128917192781) (lf 139653010145376) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363537) (lf 675621314945531924) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 954848892909928580) (lf 10469212184) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557187605) (lf 131952938975276) (lf 3557187605) (lf 3557187605)) (node (lf 66526426865689) (lf 9150621005030519259220) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114718399) (lf 7969849208440028119066) (lf 17114718399) (lf 17114718399))) (node (node (lf 88521223397517) (lf 15704342552) (lf 88521223397517) (lf 88521223397517)) (node (lf 96114251522628260181950494) (lf 7822338320538517733428) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12986944727638820388896) (lf 855760903269236748) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440941) (lf 8191291208715307974694) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 139648446742556) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576194228418) (lf 8634031091878768312378) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16175177957) (lf 6493920523659648335884) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433759) (lf 1080956277062172679) (lf 1433759) (lf 1433759)) (node (lf 11879686285) (lf 128654135607336) (lf 11879686285) (lf 11879686285)) (node (lf 16174948497) (lf 8412670172889455689804) (lf 16174948497) (lf 16174948497)) (node (lf 811059) (lf 8781505944386189901844) (lf 811059) (lf 811059))) (node (node (lf 819742003734659206) (lf 1008898681950502936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120623157) (lf 8855392013067104190508) (lf 8120623157) (lf 8120623157)) (node (lf 14899970202) (lf 8855464093750886432854) (lf 14899970202) (lf 14899970202)) (node (lf 3514795) (lf 7969741125347505913888) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 1117009263874179096) (lf 4228128799) (lf 4228128799)) (node (lf 5570650179) (lf 9371972909123995729972) (lf 5570650179) (lf 5570650179)) (node (lf 7181492323) (lf 5903588682303826657288) (lf 7181492323) (lf 7181492323)) (node (lf 3277113) (lf 7969849220534656024624) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 8634040082585348653084) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 9371999934020294885434) (lf 114912724082829) (lf 114912724082829)) (node (lf 110620845065368920025317422) (lf 7674521151578461880332) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 12483354682) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 8486511172588747358248) (lf 16040468655) (lf 16040468655)) (node (lf 120960776315076) (lf 8634103159368411021388) (lf 120960776315076) (lf 120960776315076)) (node (lf 1761463) (lf 7969741119849947774998) (lf 1761463) (lf 1761463))) (node (node (lf 48930482233365) (lf 819754091852234776) (lf 48930482233365) (lf 48930482233365)) (node (lf 94905178124558541550665770) (lf 9150611975841031946284) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305037) (lf 8634112177562782056544) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 7305766425083811184672) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 1053968763756265496) (lf 14966579351) (lf 14966579351)) (node (lf 15369674949) (lf 131953610063926) (lf 15369674949) (lf 15369674949)) (node (lf 13208364209916567371814) (lf 5682272789415183171592) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3342663) (lf 7674755366246876266558) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 9150638988642703196188) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 128657088397396) (lf 7449731147) (lf 7449731147)) (node (lf 140203773452495) (lf 8781442889593360089100) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403111059) (lf 1008918473160097799) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 8412526040109193527340) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 8855401042256591503444) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020074998952721350716) (lf 936831192845123606) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 102815008776339) (lf 12482723864) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094074909) (lf 102266661453876) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 9150666049822886068324) (lf 17114603743) (lf 17114603743)) (node (lf 3178785) (lf 765703203097755686) (lf 3178785) (lf 3178785))) (node (node (lf 123156108132496) (lf 8412490002516081475612) (lf 123156108132496) (lf 123156108132496)) (node (lf 14430101703) (lf 9150548930943806783542) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860044900) (lf 6272640657369000624136) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342673) (lf 7969903275824812474438) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 12148121733) (lf 8633913981795782049820) (lf 12148121733) (lf 12148121733)) (node (lf 12175202411205714526218) (lf 125356808634426) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7315742797) (lf 7674728314962298044424) (lf 7315742797) (lf 7315742797))) (node (node (lf 647179) (lf 100064618266648) (lf 647179) (lf 647179)) (node (lf 33538393350187) (lf 8633895973994342301736) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448525) (lf 136354743648356) (lf 14027448525) (lf 14027448525)) (node (lf 141303419117745) (lf 7969687075554907602964) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 954862087519248516) (lf 1026906483658555416) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 9371999948313946046548) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249067249) (lf 8191237158922709663770) (lf 17249067249) (lf 17249067249))) (node (node (lf 121506572230805) (lf 954875276826345496) (lf 121506572230805) (lf 121506572230805)) (node (lf 140200551866543) (lf 8633995059783214399540) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345490593) (lf 747685507328426016) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178801) (lf 8781650069469870669862) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 8486421093999130017820) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 9150548933142830039098) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 7453151215494289850380) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 12080701492) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 7822338313941447966760) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 9150539935839179931724) (lf 1744981) (lf 1744981)) (node (lf 958565) (lf 5903651740395191353366) (lf 958565) (lf 958565))) (node (node (lf 7896026205551422750854) (lf 1144006672784883736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557105689) (lf 8486466138791496826924) (lf 3557105689) (lf 3557105689)) (node (lf 1810525) (lf 9150621006130030886998) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 7305676353091263610912) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 1035945568885194776) (lf 6375596059) (lf 6375596059)) (node (lf 111063963566275) (lf 9371999930721760002100) (lf 111063963566275) (lf 111063963566275)) (node (lf 13134604255219359170628) (lf 7231754255613330292744) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3522875) (lf 7969885249331675054128) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 8634085118581622439964) (lf 2751782921) (lf 2751782921)) (node (lf 8117504253868195217548) (lf 116561923440716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090855) (lf 7305604284502109274124) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456905) (lf 15033171975) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 9371954888128416448552) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573102740) (lf 8634112166567665778764) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1693419988130267224) (lf 792716004769005590) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 48930482233353) (lf 1026919677798285336) (lf 48930482233353) (lf 48930482233353)) (node (lf 105016045559963) (lf 8855491092258906521644) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832738461) (lf 8855491120846208843872) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 855771897110446112) (lf 3277079) (lf 3277079))) (node (node (lf 53328528777241) (lf 1080992560946429976) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 8265060179407863906358) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 8191029983444245594120) (lf 15503777959) (lf 15503777959)) (node (lf 3260747) (lf 7969930293024530235454) (lf 3260747) (lf 3260747)))) (node (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 9372062967922403770396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 123159664394326) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762365821102) (lf 7674701295563557027852) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46731190542357) (lf 1035944471588290644) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833297) (lf 8412535047308448284716) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967038103) (lf 8486511196778003169364) (lf 14967038103) (lf 14967038103)) (node (lf 1941725) (lf 7231844337501482516506) (lf 1941725) (lf 1941725))) (node (node (lf 837756402579759250) (lf 1008908577555300376) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685107357) (lf 8855274923874838855732) (lf 12685107357) (lf 12685107357)) (node (lf 17114587295) (lf 9150666050922397696102) (lf 17114587295) (lf 17114587295)) (node (lf 3162407) (lf 792724800862027814) (lf 3162407) (lf 3162407))) (node (node (lf 3422904355) (lf 98966515908636) (lf 3422904355) (lf 3422904355)) (node (lf 14027382981) (lf 9150593966940080570422) (lf 14027382981) (lf 14027382981)) (node (lf 1925227) (lf 7453232278088559411208) (lf 1925227) (lf 1925227)) (node (lf 3473749) (lf 999907975907491910) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 999913473465630800) (lf 286725)) (node (lf 12148088995) (lf 8855247889082935050268) (lf 12148088995) (lf 12148088995)) (node (lf 14564253833) (lf 8634112154473037873206) (lf 14564253833) (lf 14564253833)) (node (lf 109412288176133265261412394) (lf 7010528434717234380808) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167038635) (lf 8633850937998068514856) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 136353804124246) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913457) (lf 7969930265536739541004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670547) (lf 1026943869403299936) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080961229026328720) (lf 112161729380396) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882133) (lf 8486529211176512684116) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826438225983) (lf 7010510430214329516058) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 1144016568389681176) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 9372063010803357253738) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 855775195645329446) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 1026915284316078212) (lf 117658213859356) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 129206509478091) (lf 139650460008506) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315693645) (lf 972852293282758664) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187975) (lf 810733703893778460) (lf 1187975) (lf 1187975)) (node (lf 11068532865973856059404) (lf 9371783751342576058408) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16174948557) (lf 139653412798566) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731607728) (lf 720657311219318804) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 84023517546404981246148614) (lf 1144000075715018776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 9150503889449974857772) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 8486511197877514797142) (lf 16711885013) (lf 16711885013)) (node (lf 1157564758855909600) (lf 8191327230915257237530) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 8117414157133615939732) (lf 1117004865827602456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1144019321196232862) (lf 8634031088580233429044) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 8302034753247350751392) (lf 1071953476190060592) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326257) (lf 855777394668585002) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221666949) (lf 3506539) (lf 13221666949) (lf 13221666949)) (node (lf 127005875314855) (lf 8265096193911231774748) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458639373) (lf 8855464078357723643962) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826572574827) (lf 8781316788803793485836) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214731785) (lf 1116991672695062580) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 8486457129393218813992) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632900) (lf 8412724216084984234060) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2040023) (lf 7305631311597431685142) (lf 2040023) (lf 2040023))) (node (node (lf 2214797335) (lf 963864884028997656) (lf 2214797335) (lf 2214797335)) (node (lf 1405189058061467672) (lf 8412724198492798189612) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6241820701) (lf 9150666042126304673878) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 7305703374689027883040) (lf 3244301) (lf 3244301))) (node (node (lf 10805829783) (lf 1035951066443415576) (lf 10805829783) (lf 10805829783)) (node (lf 15369543875) (lf 112162400469046) (lf 15369543875) (lf 15369543875)) (node (lf 61029942616135) (lf 5682263782215928414216) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 7674728344649111994430) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342520453) (lf 3506547) (lf 11342520453) (lf 11342520453)) (node (lf 57727649128457) (lf 8855464061865049227292) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 128656551526476) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 7969714092754625363980) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7674638256168252833928) (lf 15436144742) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695688745) (lf 9150620980841263448104) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106488855) (lf 9150639015030982262860) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007675) (lf 855766399552307222) (lf 1007675) (lf 1007675))) (node (node (lf 10404098780955983101962) (lf 1008906378532012056) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 103366643761306) (lf 9372062976718496792620) (lf 103366643761306) (lf 103366643761306)) (node (lf 69825364418591) (lf 9372063005305799114848) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244315) (lf 8781587015776552484896) (lf 3244315) (lf 3244315))) (node (node (lf 10625756950164884619280) (lf 92369446043676) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736546106338197510) (lf 9371864823832450269238) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 6125039683181291503624) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457357) (lf 972881980096708670) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3244383) (lf 1071978764487688286) (lf 548875)) (node (lf 15369412771) (lf 7822239228152575868956) (lf 15369412771) (lf 15369412771)) (node (lf 14564335753) (lf 9150639002936354357302) (lf 14564335753) (lf 14564335753)) (node (lf 130857723322570) (lf 7969786148149640167432) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 918828892453732493) (lf 3441023) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129205167022243) (lf 6863008542915004121128) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 128657893703776) (lf 16040845519) (lf 16040845519)) (node (lf 13577312605488510992432) (lf 5903633724897170210836) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117110136348821) (lf 756690501989793816) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 125355869110316) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882073) (lf 9371972926716181774420) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304358887615) (lf 765696606027989018) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 85837127663780156267462668) (lf 15033171992) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11732412989545260630046) (lf 131953475846196) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12986944728738600517712) (lf 720652914045222924) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260715) (lf 8191246172719034187814) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (node (lf 56627600613411) (lf 128653330300956) (lf 56627600613411) (lf 56627600613411)) (node (lf 13893198019) (lf 7896161328929044070458) (lf 13893198019) (lf 13893198019)) (node (lf 15906726117) (lf 5903624713299868942348) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302663) (lf 810740300963545128) (lf 1302663) (lf 1302663)) (node (lf 11611234445) (lf 123156577386536) (lf 11611234445) (lf 11611234445)) (node (lf 132505178579089) (lf 136355548954736) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007699) (lf 792714905257377812) (lf 1007699) (lf 1007699))) (node (node (lf 118208171532435) (lf 918826688060915736) (lf 118208171532435) (lf 118208171532435)) (node (lf 104465886920854) (lf 8412670155297269645356) (lf 104465886920854) (lf 104465886920854)) (node (lf 14832722075) (lf 9371954913417183887446) (lf 14832722075) (lf 14832722075)) (node (lf 3350935) (lf 6494001599448057430048) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1035944469373550616) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 8634103146174271488052) (lf 4765294659) (lf 4765294659)) (node (lf 9445746396616225063072) (lf 5460866824533992112136) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3506485) (lf 891806191687614506) (lf 3506485) (lf 3506485)))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 8486322021408760414342) (lf 8855392004271011168284) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114897932) (lf 9371981919621785370682) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438324303) (lf 7010438364923710062604) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436088337) (lf 12214255627) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 9371900844932887904296) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400518164) (lf 9150593979034708475980) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089143) (lf 8781370837496880168982) (lf 2089143) (lf 2089143))) (node (node (lf 5972893719) (lf 1080958476085461016) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115755) (lf 8486529189186280128556) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810637) (lf 8855464099248444571744) (lf 1810637) (lf 1810637)) (node (lf 3260687) (lf 792721502327144480) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 1080989262411497496) (lf 12819095707) (lf 12819095707)) (node (lf 14295867589) (lf 125356540198966) (lf 14295867589) (lf 14295867589)) (node (lf 56631493189671) (lf 7010429355525432049672) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227975) (lf 8191246185913173721150) (lf 3227975) (lf 3227975)))) (node (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 97318121824393) (lf 9150620974244193681436) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449747535) (lf 123159530176596) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 7010528436916257636364) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812127763) (lf 16107233392) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 98967589650476) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12617996333166656897046) (lf 9372062994310682837068) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 893021) (lf 891795196571336726) (lf 893021) (lf 893021))) (node (node (lf 102814874558611) (lf 1080963973643681816) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124077) (lf 8486322028001467220020) (lf 4094124077) (lf 4094124077)) (node (lf 12913288357382309134366) (lf 8855491123045232099428) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3440925) (lf 1071944679627227168) (lf 3440925) (lf 3440925))) (node (node (lf 1008894837821505680) (lf 9150341751067296202780) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13893165251) (lf 8634031089679745056822) (lf 13893165251) (lf 13893165251)) (node (lf 62129454227497) (lf 7969714090555602108424) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211601) (lf 1071961172301643838) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (node (lf 12148088965) (lf 7822257242551085383708) (lf 12148088965) (lf 12148088965)) (node (lf 118761216065672) (lf 116560715481146) (lf 118761216065672) (lf 118761216065672)) (node (lf 1941613) (lf 855758702970912776) (lf 1941613) (lf 1941613))) (node (node (lf 647185) (lf 85770966892568) (lf 647185) (lf 647185)) (node (lf 1053944578930204834) (lf 8264961092519480180776) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12396644407632502292496) (lf 126459138850916) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 141303419363505) (lf 6125012668180596998164) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 954862087519248530) (lf 954848888546885656) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11363716799950764785684) (lf 136350985551916) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 66526963769369) (lf 9371981933915436531796) (lf 66526963769369) (lf 66526963769369)) (node (lf 140203773386943) (lf 8191210137324945391642) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 103914654638235) (lf 16107044888) (lf 103914654638235) (lf 103914654638235)) (node (lf 105015911309487) (lf 8265060178308352278580) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025179345) (lf 882782501033508876) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457325) (lf 8191327237512327004198) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 7822338307344378200092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 8855392020763685584954) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 7010429357724455305228) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695903) (lf 1080956277062172683) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486540) (lf 131952670539816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353681) (lf 8486457149184428113996) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 7674755343157132083220) (lf 679987) (lf 679987))) (node (node (lf 963857191810515078) (lf 1053934678895296536) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3691323417) (lf 9150539918246993887276) (lf 3691323417) (lf 3691323417)) (node (lf 122060556288154) (lf 9150611998930776129622) (lf 122060556288154) (lf 122060556288154)) (node (lf 3383707) (lf 8191102054232423186464) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 1144030862041055256) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 8634112153373526245428) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 6124949611188743929864) (lf 1876069) (lf 1876069)) (node (lf 3309881) (lf 855780693203468336) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (node (lf 3288670247) (lf 8855401011470265925660) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 9150666026733141884986) (lf 121510062301381) (lf 121510062301381)) (node (lf 110621361578709332567638062) (lf 675616916899020812) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879456909) (lf 13691314252) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 8634085125178692206632) (lf 11745452199) (lf 11745452199)) (node (lf 120960776315028) (lf 8855464088253328293964) (lf 120960776315028) (lf 120960776315028)) (node (lf 1144050660230742198) (lf 8191102048734865047574) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 1677893641) (lf 12080021528) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550665754) (lf 9371972904725949218860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304989) (lf 8855473106447699329120) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 7674701306558673305632) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 1080990361923141656) (lf 14966841503) (lf 14966841503)) (node (lf 14295801989) (lf 136351656640566) (lf 14295801989) (lf 14295801989)) (node (lf 16040911047) (lf 5903633718300100444168) (lf 16040911047) (lf 16040911047)) (node (lf 3162443) (lf 7969903271426765963326) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 9371999917527620468764) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 131955623329876) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017742) (lf 7231979437793722482700) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84672462880915) (lf 1008918473160097803) (lf 84672462880915) (lf 84672462880915)) (node (lf 132503030849705) (lf 8633886968994110799916) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441649815) (lf 9150548947436481200212) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105581) (lf 972859989864153110) (lf 2105581) (lf 2105581))) (node (node (lf 10671579283) (lf 918836583665713176) (lf 10671579283) (lf 10671579283)) (node (lf 4094009373) (lf 7822257255745224917044) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 9372026978707803340900) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 7010555472807673069606) (lf 3244321) (lf 3244321))) (node (node (lf 123156108116112) (lf 8633850931400998748188) (lf 123156108116112) (lf 123156108116112)) (node (lf 15503843527) (lf 8412724203990356328502) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757368004648) (lf 6494001586253917896712) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375445) (lf 8191291226307494019142) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 15369412781) (lf 8855274910680699322396) (lf 15369412781) (lf 15369412781)) (node (lf 99740291179273090748661770) (lf 126456320278586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742765) (lf 8781541966586139164680) (lf 7315742765) (lf 7315742765))) (node (node (lf 385055) (lf 1105944) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 9371765736944066543656) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 139653278580836) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153054011731837136) (lf 6125039689778361270292) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 47830836387863) (lf 1035913683047514136) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309031) (lf 8412634126500250615852) (lf 4228309031) (lf 4228309031)) (node (lf 14564384981) (lf 9150666041026793046100) (lf 14564384981) (lf 14564384981)) (node (lf 17249067233) (lf 7969885237237047148570) (lf 17249067233) (lf 17249067233))) (node (node (lf 103914386186381) (lf 1008918473160097816) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200551866527) (lf 9371864822732938641460) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709890961569) (lf 855771897982861344) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211569) (lf 1071947978162110502) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3359083) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 8633995046589074866204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458688581) (lf 8412724206189379584058) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906480301) (lf 7674512144379207122956) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140957193) (lf 954862086109429812) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 8265060171711282511912) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369477) (lf 9371900864724097204300) (lf 48933972369477) (lf 48933972369477)) (node (lf 958549) (lf 7010456384819777716246) (lf 958549) (lf 958549))) (node (node (lf 18143619768341) (lf 819749693805658136) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120606761) (lf 8634040091381441675308) (lf 8120606761) (lf 8120606761)) (node (lf 6510321749) (lf 9371981935014948159574) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 7969759139746015428640) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 1080981565829988376) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 102266795671606) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382426180) (lf 7453115184498247565320) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162431) (lf 7969930285327948841008) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9739988966106397196292) (lf 3359091) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7046766631) (lf 8855446047466539712540) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 117661435084876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735787) (lf 7969687071156861091852) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14026940553) (lf 15033491552) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 8486529186987256873000) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 8855473095452583051340) (lf 1761367) (lf 1761367)) (node (lf 17249018073) (lf 7305766419586253045782) (lf 17249018073) (lf 17249018073))) (node (node (lf 5972959257) (lf 12214255640) (lf 5972959257) (lf 5972959257)) (node (lf 103916399583387) (lf 9150638997438796218412) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 9150639026026098540640) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 8781505950983259668512) (lf 3293463) (lf 3293463))) (node (node (lf 53328528777233) (lf 1117021358502264856) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670172895966150788) (lf 8412634131997808754742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857387475110) (lf 675614717875765256) (lf 130857387475110) (lf 130857387475110)) (node (lf 3342667) (lf 8191291221909447508030) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 96218878664867) (lf 6715389554328785485864) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027448519) (lf 125358687682646) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762097385646) (lf 7969849200743446724620) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801155093) (lf 1053958870097805396) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030800529) (lf 8633895976193365557292) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430036119) (lf 8634085149367948017748) (lf 14430036119) (lf 14430036119)) (node (lf 1941693) (lf 7305631313796454940698) (lf 1941693) (lf 1941693))) (node (node (lf 1286173) (lf 1026922976333217816) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 9150422829054728552500) (lf 12685058221) (lf 12685058221)) (node (lf 9371954918370892693662) (lf 9372026979807314968678) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211559) (lf 7231979452087373643814) (lf 3211559) (lf 3211559))) (node (node (lf 1368227) (lf 7527082315773431414812) (lf 1368227) (lf 1368227)) (node (lf 14564253893) (lf 8486529194683838267446) (lf 14564253893) (lf 14564253893)) (node (lf 59930564976683) (lf 7969741112153366380552) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490133) (lf 8781650087062056714310) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 999917871512141912) (lf 548869)) (node (lf 15369314467) (lf 9150395794262824747036) (lf 15369314467) (lf 15369314467)) (node (lf 14564335813) (lf 8855473083357955145782) (lf 14564335813) (lf 14564335813)) (node (lf 109412288167125515646877738) (lf 765686710423339016) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 774704907479523460) (lf 3359103) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102816082649251) (lf 8855211866882985787432) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 139652339056726) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 936825695286984716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283283) (lf 1035951068658057312) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961229026295952) (lf 116559775957036) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106603545) (lf 8634103163766457532500) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720444884832075870) (lf 7969741122048971030554) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 18143888187405) (lf 13690830872) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 125356405981236) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 9372063014101892137072) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 8781505954281794551846) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 1026919682362589316) (lf 123155772080156) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 13758980291) (lf 8412634134196832010298) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 1071931485487693832) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302673) (lf 10470088732) (lf 1302673) (lf 1302673)) (node (lf 11068532865974057410572) (lf 112161460944936) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027432081) (lf 131957099724906) (lf 14027432081) (lf 14027432081)) (node (lf 1153054011597390000) (lf 6494001592850987663380) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 84023517546408279848181766) (lf 774711497837576216) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819292327) (lf 9371864818334892130348) (lf 12819292327) (lf 12819292327)) (node (lf 16711950553) (lf 8634085150467459645526) (lf 16711950553) (lf 16711950553)) (node (lf 3187075) (lf 972862188887408666) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 963886874261880856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1144019320927797406) (lf 9150539922645040398388) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9445746397716005191840) (lf 1071961172771455038) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391797) (lf 8781505956480817807402) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1613957) (lf 3539307) (lf 1613957) (lf 1613957)) (node (lf 127005875364007) (lf 8412670146501176623132) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947140) (lf 9150611983537613340730) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574823) (lf 5903633720499123699724) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473609) (lf 1144013270459334708) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 8634031081983163662376) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632852) (lf 8486511192379956658252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039991) (lf 7969714098252183502870) (lf 2039991) (lf 2039991))) (node (node (lf 48930482233367) (lf 1008900880973791256) (lf 48930482233367) (lf 48930482233367)) (node (lf 1531963) (lf 8634085127377715462188) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 9372026971011221946454) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 7674638256163890004000) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 1080987063388209176) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 116560447045686) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 5903624711100845686792) (lf 61029942616103) (lf 61029942616103)) (node (lf 3547567) (lf 882809987549134910) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11342585993) (lf 3252619) (lf 11342585993) (lf 11342585993)) (node (lf 7046766601) (lf 9150611967044938924060) (lf 7046766601) (lf 7046766601)) (node (lf 5436465227) (lf 136353133035596) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735759) (lf 6494001588452941152268) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1204243) (lf 15435874315) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 9371999924124690235432) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641470535) (lf 9371999943915899535436) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007725) (lf 8781505945485701529622) (lf 1007725) (lf 1007725))) (node (node (lf 10404224882845061103626) (lf 1026920777309929496) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 104466155389082) (lf 100067638165556) (lf 104466155389082) (lf 104466155389082)) (node (lf 12913153249393488019486) (lf 8855473108646722584676) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277083) (lf 8191327234213792120864) (lf 3277083) (lf 3277083))) (node (node (lf 123705863954589) (lf 7527028272577902870556) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504384708614) (lf 7896161326730020814902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454243881) (lf 6493974564656153624584) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490125) (lf 8781623061066245931070) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 12148121769) (lf 8264961085922410414108) (lf 12148121769) (lf 12148121769)) (node (lf 118761216065732) (lf 9150666024534118629430) (lf 118761216065732) (lf 118761216065732)) (node (lf 130857723322538) (lf 792708308187611144) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 918828892453707908) (lf 3473791) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 837765199746654370) (lf 100066832859176) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8781650092566125297862) (lf 131956428636256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107217) (lf 7010438369321756573716) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136283269) (lf 774704900767711256) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959873587) (lf 126455380754476) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 8634112170965712289876) (lf 66526963769429) (lf 66526963769429)) (node (lf 141304358756543) (lf 8191147086930162090010) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 85837127663781805736230924) (lf 15301640216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11732696719070832541726) (lf 136351522422836) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 12986944728738600517664) (lf 720652914447876108) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375405) (lf 891803992664358950) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409359877) (lf 3408231) (lf 1409359877) (lf 1409359877)) (node (lf 56628003282983) (lf 131951865233436) (lf 56628003282983) (lf 56628003282983)) (node (lf 15772278987) (lf 8265096210403906191418) (lf 15772278987) (lf 15772278987)) (node (lf 15906726093) (lf 6124985642184786214924) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433735) (lf 819747500218302504) (lf 1433735) (lf 1433735)) (node (lf 103915460059277) (lf 125355600674856) (lf 103915460059277) (lf 103915460059277)) (node (lf 16175079633) (lf 139654620758136) (lf 16175079633) (lf 16175079633)) (node (lf 1007667) (lf 7969849205141493235732) (lf 1007667) (lf 1007667))) (node (node (lf 118209782145171) (lf 954855485616750616) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421737) (lf 8486457131592242069548) (lf 3691421737) (lf 3691421737)) (node (lf 14966939803) (lf 8486529212276024311894) (lf 14966939803) (lf 14966939803)) (node (lf 3449251) (lf 7010510433512864399392) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 1053958868151468056) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 8855464075059188760628) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 5534653800828964536328) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 8191327239711350259754) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (node (lf 8486322024707362447494) (lf 9150539909450900865052) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 114912724082885) (lf 8855491099955487916090) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438291535) (lf 7231799293808627335180) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 1035927978913873974) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 8634040089182418419752) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237781) (lf 9371954907919625748556) (lf 121510599237781) (lf 121510599237781)) (node (lf 1892567) (lf 7010510428015306260502) (lf 1892567) (lf 1892567))) (node (node (lf 18143619751945) (lf 1116987273641295896) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 8634103141776224976940) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810589) (lf 9150612004428334268512) (lf 1810589) (lf 1810589)) (node (lf 3293455) (lf 8781442900588476366880) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 1117018059967332376) (lf 14966579355) (lf 14966579355)) (node (lf 15369609413) (lf 126456051843126) (lf 15369609413) (lf 15369609413)) (node (lf 61029808136231) (lf 7969660047360073564168) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 891817186803892286) (lf 3260743) (lf 3260743)))) (node (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 11879653513) (lf 9371981903129110954012) (lf 11879653513) (lf 11879653513)) (node (lf 5302214727) (lf 125358553464916) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994799) (lf 7010555458514021908492) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10134659219) (lf 16644104312) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795094032) (lf 7527082324569524437036) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881991) (lf 8265105231896812109908) (lf 122610110881991) (lf 122610110881991)) (node (lf 892989) (lf 8781541974282720559126) (lf 892989) (lf 892989))) (node (node (lf 10537361555) (lf 1116992771199516696) (lf 10537361555) (lf 10537361555)) (node (lf 4094124061) (lf 8633895980591412068404) (lf 4094124061) (lf 4094124061)) (node (lf 15101321431) (lf 9150639028225121796196) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 7010528451209908797478) (lf 3490077) (lf 3490077))) (node (node (lf 123156108132508) (lf 94568469331996) (lf 123156108132508) (lf 123156108132508)) (node (lf 14430036163) (lf 8855392018564662329398) (lf 14430036163) (lf 14430036163)) (node (lf 66527500738601) (lf 8191075019440519381000) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244369) (lf 909834883848290372) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 15369412777) (lf 8264979100320919928860) (lf 15369412777) (lf 15369412777)) (node (lf 118761216049288) (lf 117660227125306) (lf 118761216049288) (lf 118761216049288)) (node (lf 7584194667) (lf 8781505937789120135176) (lf 7584194667) (lf 7584194667))) (node (node (lf 253963) (lf 92368036757528) (lf 253963) (lf 253963)) (node (lf 1053944579064422562) (lf 8412535045109425029160) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12396716465226540220432) (lf 128658162139236) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507191877809) (lf 7010456383720266088468) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954862087049461892) (lf 963856087935844376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058197) (lf 139649520484396) (lf 12685058197) (lf 12685058197)) (node (lf 12691792317210438565912) (lf 8855491114249139077204) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1153061708313116862) (lf 855768598575562778) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 86322065875085) (lf 16643981336) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911309471) (lf 8412634130898297126964) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025179297) (lf 720658411603361814) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506477) (lf 972868785957175334) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 8265060165114212745244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 9150539925943575281722) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177901) (lf 7231790286609372577804) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695919) (lf 11543830572) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 136350717116456) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 8634031101774372962380) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13651140117477859147826) (lf 7969930269934786052116) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 963870385950048390) (lf 1080956277062172696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120623145) (lf 9371900847131911159852) (lf 8120623145) (lf 8120623145)) (node (lf 14765605018) (lf 9371972927815693402198) (lf 14765605018) (lf 14765605018)) (node (lf 3178761) (lf 747685506053357600) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 1008923970718318616) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 8855491096656953032756) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 6493884492663606050824) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 8781505959779352690736) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 8412724189696705167388) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 9372026955618059157562) (lf 114912724033677) (lf 114912724033677)) (node (lf 110621361578709332299202606) (lf 6125012663782550487052) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14026940557) (lf 14228185172) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 8855446054063609479208) (lf 12819226795) (lf 12819226795)) (node (lf 118761551593620) (lf 9150611993433217990732) (lf 118761551593620) (lf 118761551593620)) (node (lf 2039929) (lf 747680008495218710) (lf 2039929) (lf 2039929))) (node (node (lf 5972893717) (lf 954862082686615576) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 9150620983040286703660) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832804045) (lf 9150621011627589025888) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 7969849211738563002400) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843104918) (lf 1117019159478976536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369543813) (lf 139650191573046) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 7010438362724686807048) (lf 16040911015) (lf 16040911015)) (node (lf 3195211) (lf 909831585313407038) (lf 3195211) (lf 3195211)))) (node (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 9150666010240467468316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 136353669906516) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017710) (lf 7305766414088694906892) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 1008922873824018516) (lf 1220629) (lf 1220629)) (node (lf 97318390276241) (lf 100067101294636) (lf 97318390276241) (lf 97318390276241)) (node (lf 14967038151) (lf 9371909876321398472788) (lf 14967038151) (lf 14967038151)) (node (lf 2105565) (lf 6125039693076896153626) (lf 2105565) (lf 2105565))) (node (node (lf 12550660251) (lf 954865381221548056) (lf 12550660251) (lf 12550660251)) (node (lf 12685107381) (lf 8412553066105004310580) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 9372063007504822370404) (lf 17114587351) (lf 17114587351)) (node (lf 3277089) (lf 7674638259462424887334) (lf 3277089) (lf 3277089))) (node (node (lf 1335331) (lf 8855211860285916020764) (lf 1335331) (lf 1335331)) (node (lf 15503909063) (lf 8634085132875273601078) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044840) (lf 7010510420318724866056) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391829) (lf 8191327255104513048646) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 15369347205) (lf 9371783744745506291740) (lf 15369347205) (lf 15369347205)) (node (lf 12175328513094859710474) (lf 128655343566906) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7584194661) (lf 7674755336560062316552) (lf 7584194661) (lf 7584194661))) (node (node (lf 647199) (lf 196619) (lf 647199) (lf 647199)) (node (lf 33538124898317) (lf 102265856147496) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101206735) (lf 128658296356966) (lf 15101206735) (lf 15101206735)) (node (lf 1153054011731837104) (lf 7010483405318030360596) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 47832447000599) (lf 1053928081825431576) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309015) (lf 8486421102795223040044) (lf 4228309015) (lf 4228309015)) (node (lf 15101272279) (lf 9372026969911710318676) (lf 15101272279) (lf 15101272279)) (node (lf 17249018097) (lf 8191246166121964421146) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506840682645) (lf 1026932871938015256) (lf 121506840682645) (lf 121506840682645)) (node (lf 860289795624386718) (lf 8265096207105371308084) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709622460577) (lf 855771898385514528) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244337) (lf 792726999885283370) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155205) (lf 3391851) (lf 1155205) (lf 1155205)) (node (lf 100616656707747) (lf 8855355975473992138780) (lf 100616656707747) (lf 100616656707747)) (node (lf 42336231399437) (lf 8855446063959214129210) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855504637150434525356) (lf 7969660049559096819724) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2214731789) (lf 1008905281637974068) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 8855355982071061905448) (lf 7449485359) (lf 7449485359)) (node (lf 51132995625029) (lf 8486466156383682871372) (lf 51132995625029) (lf 51132995625029)) (node (lf 958517) (lf 6125039690877872898070) (lf 958517) (lf 958517))) (node (node (lf 13745439023113) (lf 11543085080) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120606745) (lf 8855401020266358947884) (lf 8120606745) (lf 8120606745)) (node (lf 6510321741) (lf 8855491115348650704982) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 8191120068630932701216) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 1117010363385823256) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 8412553067204515938358) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604257418583777348) (lf 7674476113383164837896) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3244351) (lf 972874283515314224) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740061023700435124228) (lf 3391859) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 9150593952646429409308) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 123158993305676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090831) (lf 6125039685380314759180) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879587985) (lf 15301640199) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 8855464068462118993960) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721043) (lf 9150621000632472748108) (lf 52232775721043) (lf 52232775721043)) (node (lf 17181909208) (lf 7674701301061115166742) (lf 17181909208) (lf 17181909208))) (node (node (lf 5972893705) (lf 918834384642424856) (lf 5972893705) (lf 5972893705)) (node (lf 105015911211163) (lf 9371999926323713490988) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 9371999954911015813216) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326231) (lf 7969885240535582031904) (lf 3326231) (lf 3326231))) (node (node (lf 53328528744465) (lf 1117024657037197336) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630279) (lf 8486421108292781178934) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 5903651732698609958920) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375437) (lf 936853183077679166) (lf 3375437) (lf 3375437)))) (node (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 94569274638376) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 126458199326806) (lf 14966989007) (lf 14966989007)) (node (lf 9372022478413690945710) (lf 8191210129628363997196) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46732801187861) (lf 1035945571099918422) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 9371765739143089799212) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 999917878962077846) (lf 8855446078252865290324) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1810621) (lf 7969714100451206758426) (lf 1810621) (lf 1810621))) (node (node (lf 18143888236565) (lf 1053944574500093976) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058205) (lf 112162266251316) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 9372063008604333998182) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 7305766428382346068006) (lf 3227943) (lf 3227943))) (node (node (lf 1400995) (lf 7822230220953321111580) (lf 1400995) (lf 1400995)) (node (lf 13356277897) (lf 8634103147273783115830) (lf 13356277897) (lf 13356277897)) (node (lf 61030076604459) (lf 8191102041038283653128) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539285) (lf 8191327257303536304202) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p39527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45be0e7915ca2db17845e6516b98462dcc19f8972a2d3071405c5167804e0f728b2c1fd04491e263c4827aa27f05740f2474d809a44fa051c74d0145458e21d9052a2c3038c8afc47d01714576071915b88fe02e28aac48b01711d6625785ac8e97036c05c47478092028c02487470e9621d443387370eb2016c8aa8120a2b31a1c24b5157895e1a9a8aac253063609228a9c7c90e6d454602480710e5643228a7c0d70119453606b8086a29743c40f251498762446285ad0b50145451e160908ca28b151c812514381c6450243bc7cb0faf21dc3eb5141859a02e289fc31d047944f602480a30e8e21d439b805f000a443a89dc2fb017144e60208088a16f1c142b647cd814642dc091405d81461d1c3a5887510ce1cdc3e6805d000e0f8a89bc055059e02e289ac4a90d4d44b60dc806d225944ce01f808ea263037c2d6512f86461e0a896c0ed22570c8c86f5129894e02e288ac0c708de4452864c46700924322893c04907c94496051874710ea1fac24b5123895a02e2890c2d9052d447e024800700b91d463a880a2a23b0104043511b8092050c09151198bfe108288bc5890e714456132872980921ca2879c14321e5444e3a380a280c70124031511181461d1c43a873700bd443e8478236a21b05243c1510ba09a0bba42fc87d10be1ada884c34f0719421e8438062a20f050c062825705761e0a882c04900b9440e024803100b944062c48498a1ff029c05987050cae426634083068f07012486088130f0608d4007800521314306024873f0eba430285ad0b504751f0642687c0a1fb42ec3b250fb85a619fa850c05303a613cc09a47d38f8a1f4a817c1ff04451d263a480a282c70d3c05190a102c51ce60518499205e1d1a080c2d30d3900be0178049018a05fc02e87390201438e87181e080ef012405e80768e8b029c17f407780ee017439d8744a1f303b4090485980aa216287bc1cd213909de0378276a1eb0b3c17f47b990fa1ee2879c049018a06c40f0812121e342ec3ba50ef8b163232869c0d50566434a876c20105aa0a5a4d7c9af01f203f452549af935e03fc48f50eb8de621ac43e887a910f029c05690be8e671ccc3fe4859859e2162436c86f10d91d3e3a780a2900f201c40f88908fef21f43fb470b8abe1c2a3a9c889110e40fa39cc75310ee1ce2034c0d900d143a624080b88e5b0344396509f814e42123c4c0a3213e1e223c3c8750f0d439e0fc85cf04794396433877ea1c71dd439dc8670e7543860a181e0a1bf012c05190b702511ede44487b68f3b1e243ce82ec8e8721dc3a150dda1120bb2812c6b70de6409442e50db8d72436681f90d78de6409444350d5a02a2082869c03f010d432e037804d03f2432c13c877d10ee1e2285ad0b50efd42c602690ca8ef70104045472d806a021a395c7d301461cb43a847278ef61e0c393872b0e6e1f4485850d18e96028a394c0a30e8e1d2c39387290e6e1f34858d0b100bd433e43387cca19b1e0c40987d0a19707e411b50c987620f92863c3b109d20faa862c149215d430e02580c704c2052405187470e961c9c39487370eb2430602d800302411e7643b879ca17f00dc03450bd88f602e2859d0b3014542ee4338758a173032c84550b78eb242d6433874aa1671d3482381208f471cac3d150b1800e0f923aac8750ea942be02d90878146421c39b4767909a1d9a856c1cd074942ae16b83a4a12b42543bd50a9836e0482853c8750ef5429602880688ec721dc3b15081814e42023e4c8750f91428e05190a18ec6427e43b8748a13b0b441d2509b81de04ca3adc75b109a1e0284cc12100b6425e3aa909590ea1cda849c72b0f054246445883f90fa20fa847c78301461cac3a7508d83f208d2845c2e92113028c3cd908790ea1d1a842c03d010d420e02a82db10b307f412447318e622162840c0a90749405e3848735a02e1b6a397c887111a1cd4397885310621a3412a85d28747141458443a1874602cc1d0507f879a41f62ab84d28e671ccc439507b8a82076c2c747a790fa1e9a83cc1d5074a02dc2be50778b1e1af425c881b0ff2131a83ac03f044941ce3fb887d103140fe370870a8f531bcc81f87a8a0e3124434e486190c21ada3b6c76d0ff321bc3fc506f81be0bfa400c889100141b643787a8a0d7156c03e81e9034d41a6285811f09d9419e16b828ea0cb0b5414850638c5e15342158458a0c31b84383868b110e2224429505f8b1a21b4437881aa0bb170437d84d2a0b70d8c1b281ff05ae0a4282cc1ff05560a3a82bc4f901e9415602880db04de01a2829d05320aa177c2f58cdea0ab33a42f08cdca0a7335c66a85e519a1414639086dea09f0bb4826c77b10ea1e6a825c37906c91ef643a87bc83db02ac05a81eca0931f3c823c84d0eb541160588028a0871aec2df90418de6209481fc86f10fd40f634e86a705a640ee24680b8a073154c22f503781de044a81ac55308c507d605280ad03e107be0fa80a703dd149e29386dea067037c18250318f9240be43a87eaa05b0b4c33e502b8442083401450298ab60e0438050278ab61c02812c88910f1408e100828ea04321ac411c87d1045407e150901d8de61e5442d8880a037154c38050198bb2404224fc49f096202e280bc869202b2224443501386ea2c4a808c20105aa0942807caab0a122ab236dc6b90db5) (ReplayFast.packedGroup 6 0x22a922c7fd1101490e2a584d4a48310ac8ef523f8aae48f61e684d8a4771fdc41185b70d62131291cc3bd245d48ae30b922aa46f05c40d446058c3a21e441e8604a46b1c8c38047598e461d62919c87f1086181a918c83d0f1d48be2519062a45b0a14825522b8c8a1812914c54d085614c2913c54f244148963b788808fbf20f43ef5223877a134a910c1710a6541761e9905ca43f1bf437c869ca43b1fe4263521b907a21e289dc2f3227548661bc8700a42f07a40f380b8a42b03fc0c6521386b61c02908c5230b45483e142860ea41b21e418687b706ad43ae87586daa4170a141b0520983fe0a42903c607240b1b6c4368840a40711fc25a80b8a40316c430351ff809a1f44867909321a2002c11b51fd80e211cc40f51fb802e088a8fcc54d0a6d218e2e9883310c50e4e1a783928e871d0c3e551f787ca454c02f51f5839203848ad51f3809613a40759049025147c615e838ca3df00c4063826500bd47b615e874f0f860e328f5c03107ca47a68a99104a3cf072c079817aa3cb18f423051e38d06171432945ab863e04822d2c5ab0dee16928f0c1bd064604828efc5490ade14c28eec0f1038606440bd51db8db217da3c5c2c103f20d3c191878aa3b307140f951d789c604a28eac0df03d5058e03782c302c51e2603782c3069e1e228e9c55308b1425684a8236a1f30c8c87c875b046943368668236a3a3096c8a3478b8f1609ea8e7c48907f11ea63d48314a39b074c09951cb8c5e18428e4c0172149471e31585c0a38b0b4c17f5169863a451a34dc05322d11a6634d86990e01470e2ab8700a3830b440ea915ca077075481d51bf8a3a41fa8dec3ad07c546ee32f80b8a30707440299182a37308dc8dbc01307c946b624691aca36b0c6c11d51b38576171c3428652a0770b7c81d51b1864242a43ad823aa35f18ac30851ad8e2a46a2878c3212151078e2c384e303c643c4091504f8576171c342904f046d46ae2748128a3530b7c33e51a78206081401451a586360e7a8d1c3b507f1468626e91158b860fe23c5d1150f15467e2e4919d875a0f928cdc47d07f146660e8909a86871ecc1a1519785be45523cec4a50d4d09e615c879d04f11c3616f870d074946563178700a3271c5416f83a6a32341042de518f80460c64114518d8eaa42a28c5c73b00c54626234881ea2eb18c415a516180b6425c854515185be1c341d351498e3e1b7a896c0d9006e4292893c881103a163288dc3450bca405a88cc59903e544568729146a227050c854510f8da604d2883c23b219b43341f251018db20d123c6c78d0f820e3287fc73b00bd1d1e02a8746a1cf11e487f50db809a443a85ac04d2169436637090d8a19701c488a50c788de4542393c04f0e4d42fe0269174a16f11ac8805017857a0bba809c071223122260389148910b11e485b4883858e44b243ec04f21cd03ae23890c6805f03ac01740778dc2436a035c06b00ed21ee02b916090eb06c488d486f8362441a433c469224d218616090ca90bb1b8480b405f8092017a02dc04900b5018602480608c0b1b8c30246078dc6181a301c6e30c05180637186008b771aec2dd45bd8d7616f211ac04d046909e6037827882cb01b40b2416780da059a1f3c04f07cd0f9602783e4883b01c420e43e3809e0f8a1f5c04f07d50fa602783e88473013411c423d809a08f211bc04d046d08ee026823a8253012c09441238096048a092c04b0249049e02581268243012c090441b80e2106a20fc071083d01e60358078862b1afc18a44c98d7a1322266c6bd0999132e35e84ca898f1af4263427b80de09ea210c07108411c1e370870686a71b941a943578dca0d5a1aac6e506a9131635e84c48e131b84384485ba02628ba2dfc6bb0b7d16de35d85b68b731aec2dc485180a642fa427c86f10c120c64378830900b21bc402482590de2092424c87d10f51f8643e87e08f2321f43c8476b90fa1daa3d8c8670f61207e43a91128fab21d442447c790ea1f523ddc7c70f751ebe3e387ae8f331f1c3cc47718f8e1dc240ec81f10391ff640f87fc8fcf207c3f3476f903e1dba421c85b108520ce42d88328fcb216c3f2482790b6209a426c88910b920f6444883c905b222441647c58f8a214241dc7c5107520563e2881490131f1440447f38f8a1fca409c813109d20e640988388f6b204c3da480f909a203a3d9c84d0f651dde42687768de72214379488191061bca43dc87b0de521e643c86f290ff2204379486590fe1bca35bc8650d6d218e43186b690bb217435b50e3818a01248715147809a451a854c0ed009642a28c3c0d1006a4292385c6e10e1501a60288068a033015480c424980aa0922128c05504a1093602a824c84970154125424f80aa093a099c053026504e602981388277014c09d413780a604da09ac0530269404602a9010a30b1c74380518385be43a2871d0e300b546060e2909b80a6426a3cac85b0f29068e02981c5026506860d186ff03410ba606582e8a2ff0c743bf517da1e207828bdc63d08b143e60dc804d064643e21fcc05707f1423612b908ca2f342ec3df510d8cba442638d87168f87204c3e1508d818e44323bfc2c7009a06e4884877f211945de1908782a2eb0b1c0dc834f211a0e4c3bfc77f10ce1efa3eec7c50fb9415601c9054a2e7129422c476190ea1d828b8c02507b9)) (q (ReplayFast.packedGroup 6 0xd8a936c86b0fee13328fbc5b10c3216e28f5c7d70ef941a62d785b6a04f0b1c8974e63836238a272dce5b1dfa06147314e5b830e05fc72d500d8eaa04827c6c42b0c193a3631e808508c5371e1d8841a9b8b06dc95c4db39b62371c6d681811b8936c66d88db3030a377a6d8c18702fe36c22c8cf8d0a42227474681490b213b363fb88190a7a163a393d0730999164674680ad014a22740f98f8d0a021644248805700a21c9c0a785250822235c1de88d909724c3c2644727819202c4056805700aa014c7648ecb1d8a3afc2be825f08d217243938ffd1d9a08da7fec013000a47da766c2c9058e3b3438a8ec29d1b014c0288ffd1d1a376a7fec89d1ffa047c46c4ffd8d8e232a7fdc6330b81241e31385be8e87014c028890680f31d0c03c4ff5897213127cdc3ad23d516462c88f8d9d1a1b0436186df0e3e3e344724f938d8a15f2746c0b1015a1b14360857c9bab05346ea490791f6241c0a88dff828a370a483c05311f6014447fcdd50282371a47dc15902aa052474648cf847a1d6c0944591919e227429280ad0d8202c4290857d1bfe140402b805500a21b1c36185911f263fd434b8271116208c44654591815a02c42be805300a21642467c89d015a1b0405885210afa1494280805300a23e3436386c30b23233c48388fb11fe4c2c25c81d90b2137fe02a805300a237fc0a48ed49f1b02c4057805700aa170c33e8ff51f323e342e28f9a9feb3fd47fd85c71ff93fd62e485cf20193e4e02b8055200a3fd42e48f929d5b0e0493645918b22379e9a890689b970dfc81348b99bca09646f348af84be099479648a585520bfa44ac8a5112922b67568dcb04be3a9a44bc8af115a225c1978898915b0cc419a88ac915f226c457833b11714d464008816a69f03f4932534d84da4d2e85280190491447e39e87cf223e0f8a8f8c1b323e14d2612a82eea68f0aec86d5345829245da9a1c727046d4d0614b8291267f0de41b1533d859208da99dc11702224ce62ac84d2a1ff43fc3f74f4d9e9a095c79b533784c60bba99ac37b204d4cce0db80ed0251064e0698193010d1a96160823c8d431a8437a86a4a66306f409441998332046a997d21726454cb643f88430c014cae20c860091432284995891b01fa291a995c0f901fe26aa450c95b140203ec5d04895912a228407f8898914b4cac45280fd11514cae07d80f911794ca602980b8922324f403a8910a62701d41ba9312a337104c8cd8416a64f149483f53258b6216da991c5550b514c860e3928489831ac426085bca4bf14f492f444d86ea113298fc6fd0df6069c0d2803d01154c762158460a6371f9c41442818502183a226c62900ea21fc3f2844ca49f187c32285b1249e180298cc6430b66180298bc3810c7a021415a5315878a0f5c0145313831e1db42655171802e45c2020c041011d4c464128856a12b425402f530f8fea2004276530d8a8a03ec9774eeb8a7a1af418783872589394e2d786bb2049393e7758e53086e393a775c43b087e3baa7c1cee306423e0a6e9cebb02b2374a985c11f1d9205646ed530985c60a9a983d2870b1d4c169229264a60740543845301870e49ba35bc6b70ffa131297fc6330e014bf62ad845ea5f70b8c15152f98c821c2297bc65b0d3d1eae41387aaa5eb154428d84d4a5e71bcc3b8818ca5e316c42dc52ef8972141c26347ff8f5e1ffa976c02d00b54bae43f87310d154ba643f88270b6d4b9e4218602a5cb486c30152c58dca0db496252d78dca4b1272cd2d71cb14b8e75781851cf94b5e96b8e9f030a398272cce591df14b867898f57030239f296fc733098d4b76427888ca43b487443252dba48a131296cc6b90db621ac74bc82310921aac2dc4e599d2e061c72c52d782fe060471a52d5830a3992969c2d50402092a968d103259f425c09052cd859e07f4134824aa5971b8430e864925932124963c88b0e114b1630e827510f21edc1a952c38afa029c25b52c188de0ec41f5887708414afe2cb857ca57b038c25b52bb8b9e0fa295cc0ed0f993c467a881811e214ade21992b58a9a14ca959c2c703824342958c0c1019636ca957c14b024d4ab62c2856a9cf310dc2218e78a55707341af817aa553037c953c1c701714a9606f92a3839202e2950c2cd05524a7e0ff828ea5334a64707825b1ef54a7606c929b8072429294cc26304aa098470052978c3e499a3a9c75310d14a36029928ca52b16c42de5293887610dc71b52918d1a1cc443851e9a3d20f8a947ce3f029638a2946c05709fd3bbe07080d31c793b467768eef0b8e3b42945c043022d4a262ec8250a50f2074440528585ae02e2941c0e901da38aa3e6c04b0f994a0603f82b4a4ff11dc2e283e4a4fb1a1c177527b839603cc09d527986fe0c6293bc1cd06be0b5c1cf527586be419a939c60324e30e141398360861303540454301861202a4180526f84ea19147d3526d8ab602140d5526b891a40b2934c54f0e0141de378850320ed3b4e18f8ed2a4cf16bc2dc52658972140c263482d8ba620b4410525f8972497a931c58f24c32074448525f8a061c2c26387f9111949760a78e12a4b717bc36d52598aa21c0292bc55109a5046e078817a822b046c00b8114a4ab1914384525385ae0e9a928c62b0e01493e2db924d904a2102925c71f0e01492631986a68fbf1f7c225524781ae) (q (ReplayFast.packedGroup 6 0x1afc50a93f327ea4fb49068c3091ef0584139939111ee23f23b6c8bd0a9a118c1e7876c981721ac36d4a198d62181a3b6c6bd280e313ca02816104e610649b9942727d61db460587250d9a3adc9f6940d19312416482920d14313ade9f586bd27ce4f92605d3eb0d7a1c6436e86c50d8e3adc9f593f118151db69f586bd077a09cc38f942b27da507ca08876d285b076c4c7542ba7d61af41de941f28221db4a14c1db13253ade9f688a11d6e144428189b8a84f1064a138b7306de27eaa13c273284b1af45c593ed170d508e16c86a0a49f17ac927542186660cfc19e8928a7cb31449f2920ca83f1af42878511139e4fb44ee48bd8a9a118c213827302f20a0c45e854d08c60f3ca0f476d81fe13343b6818aa83f1af414181790a9a118c213827308320f44014941da832505aa0dcb8106e6288a47ecba1174a23e635d93ec917b10641e783d1005222a645e88fd115223e435f837327d9225644a8eb6a83322ec1b988a6a82f23849f688e891ef1afc6378c7311ee3052a0acc9b28270ccc5e65411a7d628a450988f71459503e16c869ea81b1af49fe8617241a308c1998bbca8171c5c3649398a7e31af49fe86e30c2e4fc4906888101fe305c3fe9264a7fb325c9fe8c1ea81310042ee54078032005c14b80b302f5501605480a7052e008c0bd54039a320ccc5f64c4f81e20462605ca711a7e302c6c18c4f01fe0e1c92f54018a9a0aac38053ff8a12269a9fec61f24194fee30b8c98a7f3293c1998a0c92130f4423149058c2e186453248f78c32483245fc27f02ee02e2455c905121222fc45588f70c321b8c9794eb998e61b8c75c8c6e942b0dac1b98a14a7ef0b5c95581cd003a02e29fac6170c3234229f9c6bf1a2e30cc683861f27dd2dd65d089ff16ea2e949ee86bb0c3216c41b79232a7db1b8c75cc61927d93ade7518eb70b123ae29f8c6e3241a21e450e8a1f107a48aa9f7c36b24194fb62d89232a41b1b9490653eb86d60dcc50952f38d7a0dcc07f92f2a7d332a49f3c33317a14f966c0861f1add4f8e16c867a976f27ec5c88b73171a0dbc5db4b778c0e1acc2d8835716ed4f865bb836f14014f7e5c58619170d4f7637286e316f14dce0e181f096fb2de41b78a02940f281c1b78b7c97771b843718bba976f486c9154baf976e2eb430b8bae976f187c30c8bb6a6271514989444d8a8e11328d3c215234d078e0da81e282c706e40b1478983721e228c7c0ef231d4d262439372905b177c416472b88ea1caa88fc0c9223d4d1615e9348a66f096c9a24f4d857a4cda457c8af1e9949f6067927ca567013495952c388fe4b0a956c46b255947ce0df91f287270b0c1c951e388ee478a87cc2c721f1413e12c904ea11b0aec84650c78192431a971c61925c54d3e29e934ea69b0b3c9a653db8376059a98ec54d2639475e0df91d6a57711dc95d52a985a24aa295fc1c9257d16ae0de85aaa2af1c8c8ab479d8c6a1e7285bc0cd216d405e0659016a7b311cc809488988de2222442c1c1110921f6162887c81d7013c075402f829e00ba035c02d00d54f0e2a793c2a7af152c910537588ce4dd2746c55b1d190a063188280a7ab071409a52958c324a5298cc61726314ac606392b0a52f177c94b528985ba4a228c9c1d52325499629e92648a4f1c8429353d38c5a18329afc2d726bd408e16a9022a77b4ef49e6808aa7a30edc26c53cf8866009c9108294a79b006400d93cb852202dc21953c98df61bd438b93c786be14ca9e2c5cf26854f0e0b88534a7831bf49dfc17106c94ef605480ab0522009c21953bb891a4ee616c80b8a76f0a4416b8362a76b124c2c653b381fa4bba9d8c52f0c254ebe2919256a75b0ddc1b053ab8bc6189c93353a9859e093a9d3c023002e089a02ec05d000200348f453a583fa09327fecffd04714e8e0a19026a743031c9a1539fa12e44129cec37706c521661348858a7370eb41f35399890e0b643058678a6873ff49a1539782920182352c1f90d494e562bb8532a727010c08c5391982a0dbc511538f86de2892621c5eb0bca310a971c3bf25294b5696a92e30c42187c66952e3a5aa35b43128ce2a5ab185c30d861919a93c4e9718f129cbb397496a8efe9b9f23ec6ec81411b9d4e362a884d49b87055c6e1538b939a268c1df89b0a713187c94b85b90b62336a9c3c0d505660c129c2c3650552416a9c1c0ff24bd4e0668983bf19bd4c46988868ca6ff162c24c517d828a03b40c080bf22f94df601b9036a6f707fc1125379839e046a9bbc7350e0d4dd61d7843708354dce30592b6a0cb08048325371858e0c7485a517d836245f42d5536f874a1b341cf536d8c5e10a43064e1f8aaa0e043918e1ea6d7177419586cf02754da69b48c6d0a0a32429b4c5030a1231da9b3c1d1074d19de0fe82508ceb19d405b8676905b16bc94b8647105943f687e8166a6cb0af406787398d121ce2748cdcf02923a429b1c5070a161434680472b80da013c27081bb0e5646f299ec6250b6d4a1e2e7933c8b274a1c2c953618cb617729afc35920b14d760d880cb0f994d6e18d92769cbb061c0bf8e5ca6b306fc9abc4e902454a362a6845e92034a3448053558b92096415d80cb23fe0fac0068013268d4d4e191886ea6a3191c2e847338e661b6a985c1f921b542c616090b09c3f18dc3804dbf9c3e10fc6df52b982e2) (ReplayFast.packedGroup 6 0x1b0c5c486490e120e1499f4845908a349e39185492431313e1df862525b5211620c8015244e09cc5c788f703131af45bf8b87170a27ec5c593df077e480428793ed108221143fc87e7099a062422549018abe4c1a455c3b9090610ca454c50f0a0a349c9f68d2280ff103c01d8414802b0de403f93bf00292256243867e8e870d840e6836483eb0e5c1b0401580fe00541bc842708460d940bc817703ea014402b835688a70de444a41f58416020a00ac07f06f20d940bb8423002a235c1bc942c802b01fc2a6837906ca05dca0b943b02c2492c3a18015015e313c454807308a622ac1b083a70da607d2454c015003e0ad417c822683eb24040fa489588a61a6415a41f583ea14a444a474380fe108c2a6837906ca05dca1d874302f20584925842722764a0404182b5040601cc1b0839527224f94454543f8dc616c430c943da08216e29f2c6e325e618649f2543b8e464862a1cc2df0d451d0e1bc807f06ca05e42139439003e00540fa8742a87301fc1bc842306ca05dca16c36122764a0415a82df08a61a82041d13b0052020c15a541786f21534390532d8dc616c430c932ca50344ec94080b8a80f0cfc4c653d1a4c216328eec02902224f4275bd42d14512dd65ba8b8a940f47742d3427d8aae50e2085c5570a66505c2118427280e05bc0b58eb70aae0f3474684d9094e042c05c827d140d501e2ab8533282e501ca1cd43901e248f2a0bc42702e205e4a1b8015287123164629416a873155c1e69438918b1ae435f88c4a873044426c543782f20a0c2ab802907b650d602184d8a867009400d8116a863006c113542f867e2622a15c333178d509e19f8998a83f0cfc4ca541d867e264aa0cc3cf1d19480630c9200a823492c64d540f848a1772a06c7fd1051502e1db85c0a80b0b34a075401890e1a729f5d3eb171d4ff607f8a2ca7f70f3c2e053f7877a17029fac6470bca21729f7c6b306294fae1b98a30a7c31afc9f68a28a44b48940c753dd8b5e177c30f92e8a49f491426552338b661db2915c6470e0d486e68b86471a1d48361b98a32a40f0b1c99b50ed8c8a19246aa4d118c8a19246884eb981fe03f44894c43894a118a620d41b1d712ede30c8c8891ef506c47e48bd8e4616a2390c71b0e0101fe03f8721084e15345b7853302de05846208273083207fc503821f04221afc45e88f706d64fbc9f693fa91ef23dc3608c230d9a2a7c19b8bbc91ef23dc3778c2518422a7c8768c1a917b307c35f836b117923de35f93ed11ee2edc6224baf98863082463c50f09991c862a6853318822dbc213816f175e231c3904baf971609cc20c81ff140e087c1088baf17222e345458b8721db48ac2d885ed27e51c865c5940b0e3209cc20c81ff140e00e410f80470d962ebc364919b0a021c8275bc01f015e0a5a620cc412569329e05981f29883109c5b7816f03fe281c02384a51d192dbe2a69220945f190c68a407f80fe4ad2503c297015e00a2463c2d7118d23b680a8b7a918f07fc14b48c38c8a2172460c373115328c444cc3331411225e421888f0e111d0e08c80290e862262390cb87171e2dbc5c64357894a0f3c208407f884609cc20c816106ae5004391871d0e4201fc8f3940527ee225c35f93eb1152230430b8bb7241a3092460c42323ce50149fb90ed195a0ccc1968bd2915343b46548333065a2f4244bcbbb083209cc44b407fa8021c8438e87230a9a108c21384191182230c1b99419146628b45178a31117e12ac03f88a908c628a41de924e9187230414181790846500438e87230a9a109c20c8a070d7e09cc47888e9176e23b2460c28302f25004390871d0e46153421184271182506450348c1850605e42a68423084e09cc20c8a071182231446388c30d722ede3708eb691ef1afc6ba88f718912de6052807f16f200a244bc89717152df635c86bd174d225e5c086bd112d2dee323870896ef070c0f54a17838602e2503c8bf005212ac03f890886af0584211841906ae50045bb91e7280a43b49fb8b85140e3244199832d1795281e50387190e3e285a5bbc42716ee23744544b79895a24225bbc27308322e146468a15942a28661b98a26942f1afc1398c8d142e23dc6474a178dc6310475b8c3e942b322435f93ec940f0dac1b98a16920b209494a4357855a0d5ca0048f78c2e48323b6c6e324650d5e1ab876d089e170244bcb8d0c2e2eda1abc897084650149fb876d0832058413984a5142a43b48f3816104e60d5c47b93eb0dc61af487691e702c209cc9f6890501fe281c5bb8617241a219443f8c470ff2210c2878a19098d2dde6b98333065a3002503c2730e32486a47bc8f706d60dcc50d48f78d7a23da502c6e121d523de0b088bda7fa329a1abc6bd27ba2ebc1ab88bd11ee281c2878a0527c22dbe2d885eb240d2816502836f16f523de379887f0f76210c5bb48bd8e322eda1abd3dd0d7a2de45be86f30f760d5c187832d16dd22a61418179043e00a244bc8a906be1db421184a7117e01540298213065a225a454c76d084609cc20c88f7115222f29f9d24d0b714fc619e89e4a7cb2abc19e8c9aa72332a419e8ab2a4374fb43718c9d19323ade915861724352dd61b98a2c91ef1db421182730832129c47b88be920314042878503120123de35e941c917b129c45f476d8a9a106423188bd0eda0f3c47b4a1596ea)))) (q (q (ReplayFast.packedGroup 6 0x189c3128b20a8df2d3c3148cd2a8d7187430d8b1ca80b2bd41ba8b6e8313062400a8b79117e4f349de827308325014a35946da44e28b2a35c6bd28d60dc491389eea8d74fb4a34d227145150164fd92338a9e0dec0b881170351062600a940516f222fc13984190312319c65492331935501638f94690866009ca028290a8d31c7c9fe4a158de601d43b8818e831300545bc88bf04e610640c486bd27960dcc50a8b111956319431494678dc201d4a26d01d054928561b9817d0d7a106437193ed28b228545868c610a9250ee03a93e1a89a14ca9e5caed17162e1c1ba93ec96df1af45b7418982fa15fc287818906e64f849e34b79804600949e54b6f95ea2eb45cd8629077e01d444087e7089522fe9e6940b086607fc8224015802a14ec1bc88bf06ca05c4a1d8b6f148b29146364b6f8a7614f42a2943b144d29162a08a22917f2914a3380150a7623dc213828316f2108c29988d7117d291600a854528ce14ec47b842705062de42118b6f0a66229c45f4a37946e32c451a853f148932c62a08547196128de2a1853d0a8a28daa33d227002a5196179942aa8c7293c2a38cbaa857316c2a38a22908b32dc2a38a4a85e7150c2a28a20802b0de4422801528c2492a044c089074d005617980150d9a4da663b942b170100561798c73002a489c179884528362e0463b8379244e022462d861b1a4e31e435f837926d228141998bc7067a2aa41098c6f0bc21b446385369a6d2516c635544ba8960c52179c2f3108a0de438d921928c314b41b2545f8bc21b6aa2ec47b0b45516e369939085e7349c17954598c36186463048c78da62e0a179c2f3118e2e14648821328af0cf4556544f8c3618645cb53918e860e9c1b042f38afe231c179821327222e2a179d2270afe231c109944f14624fc44fd4089815202dc1798433056a006c044544f8dc6211446382130d7a0054a278c67171e2adc30d80ff06e622043fe9265190a1b4c1978bd4a8ab1ad418a544f8426513ca29c33d067e24aaa27c21317222a2ca279451866e2d9aa27c50f289e223443686d10db617a45c4544f86f20d841c286d10e124e0e3248b88918f005491388c727063232a25c6b509954e0e51393830dc61af45c28c892896317aa26c16125e54e0e30d86191989231e00a9227270632a45ba8a2d0d7a2e2c64b8cab18ca03fc31286e1077e22043fe88c6a707005491393831462510437186bd1936319c5c7944b86e6511643f882725c5510630d861919ad4f1e19f898ea707143c4228015244e0de420c944127064f1c5148a210b620efca2585ef288a2792a25d33d2893408436d53c78c36186451c53838dc61af407f837327061b449e3861b1102504c3fe83bf118d511e3fe84cca7070de41b9850f0d7a10649c193e5288e186c5029413066617845e7544798c2509463153e586662f5a9c1c3730d7a0d841c286d327ca4e0c63e942518fd4f961b980ff0dc61af463493e5190d5106a20837908322e1c9ef8b7f077e1b445b383371516511617c82b500e6510e971931b089551062878b8727be2dfc5c483bf0bc250b691d8c0a97332e5c5cc94258c924cb29e3c333178931065b38337151521164228015278e0a0c620541788664ff623d9400a78f005414188450dee23dc9824c41a60a00941548c4108654d9e518833f12254c162e0821f076e411421950efa81610ca620c47b090e1a8a529d3150b8123de0bc8532918314143678a52915311ec219484584e600549138419108a1b2436686c11152230436488a911ee23e46208ca88f5b1eb43d787fd0de61ab42654c4191f24f9a47bc6c91152325c35f941718c122a647b8b8f11521bbc5ba8b87171248042f08841104a4c941df8b7e91531af445488f9171522a65cb8bad1d9a2eaa422c273244e106442286bf188221141398015244e106498288a9108a1afc13f8273002a22ac9138419278e23e49f0850109fe1b4c3629367267e058429692190e4632ac37093fd077e189437988810ee21f9c22390ef14e6143c52d50ef81fe43bc0c553fd99ca143c66453e191f231941df862527fa1afc26687fd11021b8465553c79152211413f8273002a22ac9138419278e140427f86d30d8a1b3c9b3933f0a5a486439193e1284a35bc2878d4aa84b1afca0bcecd19294f8666b850f19894f1e6308c970d7e1b8c30d876d11021ac43fe84c701fe4f82454c8450d7e09cc9138419188221141398015244e1064454930596ea0dcc5148a2124674804627c841104a4b8a454c845002a489c1bc84191152492c2a48c4f0a024522766c61b2465313e35f82731d9a23e462780ff190232ac6328c8d0dc218949824c4f94a629d451e84b90dc2313a927c2f90d4d3b3664b86bf0dc631f46308a291912186c07f9304918b157c76692649153211435f8273002a489c20c88c511f24f1c4548d8514e633946a086e101fe0efc31284b9249d22a628088a90e46152425785a2a78f23e435f8c81145a32ac63284b901fe1b84312921ca48b491426648c5908a09cc00a92270832505c3918549278e509428085a70b46038423d88c5117d509664b86e30d7e31f46308a290972186c07f921ca82f325c35f82730dc64f8407f8c7d191231849f2d2650c3649129e3d3c7267d2116139922706f2106447b8845249614b4a128b7517222e1c9008843111e) (q (ReplayFast.packedGroup 6 0xbce5c582f3176a1f8a9dfc2d906c14e0e25485a2a63749c43844bb989521a725dac5450d7a108c20c871f108a2d9c45d8b8727962e3c99682730c82511419b8177151612943508b9b85fa0bd405c42f385e61f8e3f18b86908f4e0c5c847e38a8a106442286bd0e434cb43208447894a1a72179cbbb0a8a1af421184190df21c8c38f8845172222ec9ef8b87171e4f2c5c28865265a09cc287886d0c9207d41b0925b17120e5454580b9048a019c17e82708313062438d8aef05e6111c3668bc706661b0463b444783121c6c5778b8105e700540c4872105e61f8c51684190e421c6c97c8a2913de28841b88543088d1f8e4fd87218a9e0dec39042f38312005417987e3108d2df6225931b0b79211ea3780ff06e6151420c8c651622325c357c0750d5d1fa61df80750fd11f8e00a818905e61b3420c87e3108d2d362488af58c821a72423d2f906e6151438d8847088e1b0463348478d82326a3f1d2f90dc603fc1b985450d7a1bcc44087af0ffa4ef4a0942f38d92106417987ad8a8a2e6c57a946f175a2ed41df80750b5e112c3f18825267a17843608bb885e74be42a2884683131eb40c482f3117e50aa577d40b282d0bce45f82f28f5b062445f87ad14461eb463987ad1156005420c86e3169a502c219847b090e4c245bc8c7915de1afc1b98b7d0c3a21fc4218ecd18e12df63718b19165e186ca1d4aef8dc62bc45778ba316fa2e9e1ba943a969b1eb400a841911562d345d386bf277e513aa35c6c31a094efe35f837308324be4371887f10863b34a3588810fce1bcc3cc8c6f265a1904a38807508924efc1535471996a1b0c65d546b966a1b0c5974ba7a5f21b8c5788b9317422e9c1ba80750d764cb438f88810c821f9c8388448969b4be45a69467960e48ce37186b906e622043f386f30f32316c03a8449092231bc99682a70c8248ca57cc33315f1513e37192f906e622043f386f30f3232f459b8d0d00ea4cb49fec449054e19049dfc49124670b8c3504b4d8d724be43718af117262ea45d0837500ea4cb444086410c921f9c5d1844b08920ef424886a10bba1044167826d01b60bfa3d6c189117e1eb45a68a2c91830efc4608a7314d71af443288250b7a16bc3618a6a91831b8435e888110ca410c3fe88250bc216f453586b1118213125a6c015031222fc3d689fb11562d34a05843308f6121c98486e30d7a10644f783710c3a21fc4218a3319633b345154b4d802a062445f87ad13f622fc5a68be18dc60dc4510844514512d3645f89ee888b186c22248bf86f64efa3d6c189002a22fc5a687ad281610cc65586e116224ff4a228c6502c22d7e314807525e51eb600a88bf169a1064658946f01fe0dcc35e88ab08322cf45af80750d5e35c46b786e111021f9c3fe844b08920ef424886c5081e34c428084b9098d1abe35e83bf0f5a112c18a87e50d5e21fa5afd46f19ca1b1c5f04b3da8de1af45908b4f16be2d741df86e111021ff426584b90d8a2cf2658d46f06e61af45b78c6500ea32ac37088810fce112c1df8c9696df51bc07f83730d7a2c845a78b5f077e1b8444083330ffa2bf426685050da62cf25a6c6bd08322eec5cd8af50c520dd49198b6e917f06244558015117e2d34a05843308f6121c5bc930906e61b8c35e84191962518430d887f1086513c5b28ecd16ad51863718b2519da337c30e943b90fe210c7664cb188f6121c98483730dc61af4658861d10fe210ca1d944f80ea4bcc0b0869d288b1be41b2543b883231a47668c62a613177435092158da22162658c3730dc61af420c8b17160a186c43f88431d9a0ccc57b86d1161d2d3645f8189002a2d323f4c37308961fa43b8944524292d369848cb1169a1b8c1b992f901fe513ca1d86bd0dc64be443f884311021ff437987af08322f9476683150d6a0c2c26385010dbe337c3688be297cb1b8c97c86f30f5e33b43638be4a89f1be438f836502c24bcc03a8c66969b0dcca2786bd0dc64be443f8843083251842238b5516a63b343618b4c888f1af422354618dc64be443f884308322c9c5928ecd0d862c7aa27c71f16294c2665892f926120dcc07f86bd0dc61bcc3d788810ffa4ef4a1d8c60a88b058429953cd8a0a143c69153bd8d7a50fc18a86b50db2131a223c3bf088d4c2635e86e306e64be44328825160a4b8c58652f98c3251aa45fc015117e2bbc37186bd15da0dd4919c8810fce10645bf807527ee112a832d3090d413b362d986490c012bbe30e861b15dd32c637f9460888f1b8c440932d0fce1904838844696f31c7c34e4a3581c60bfa4f8d2f90d3922fe00a88be91fb12bc34e48bfa89e211e5c38b7f0c0a21161ba8aec8c0b1b8c222c6bd2889062600a841904e62de445f81890a761814422922114961bb437889f1146a291c9008841108e20943cc9295088a0a92422c6ed0de205f42a38cb1108a2c646599201108e1e6415082e322ad18160c4853b24420bca0c4c01516f222fc0c4860511fa31cc139841918de23e41b88b0691fb00545bc93cd277a48cc4ff4605831200545bc88bf04e623f435f83731d9a1afc83282731156106430248fd883200541398b79117e062447e4ecd9662346c65b946f28cd1816371837311f232cc5968ecd0c0a341432085dc91fb2bc41ba88fc97c3339c5f087a98dc20c2c3d44be597ca0c2c18a546fa8de) (ReplayFast.packedGroup 6 0x32cc685854710f220f4766946a888b07d40c4801506e61b8c35f86350c6618dc30a8419088a1abc62d87ad8a8e01d443f932d0f2a1f949fe46af8c6e18cc31a83730d7e106459b8b190a8e2cbc3688af8888b10646598b2d0a8e48ca0fac0150c6e18d45da818915e22eec5c989ff17520dd42a380750c662e8435d8ba50c6a2e4c4558615083221fc99687e50c821924225844917460ef424886a10bba1b4420880db2699062600a86350c6618dc37d8615083207d436486cd0d8223040c48445145a4f9c6728d6f0fc62d72222c7ad1405062600a86370c6a07d446086c1088a1abc3f483710c6a18cc4278a6703122902427c3710c6a213c51081898dc60622460c6fb27824f3c24393c8909f1b3431994128fd318dc58a86cd0c6e5042357c6350c6610645c38b7f189e27ec9008273278111162a286e3002a07d436686bd0c6a18cc31b86fd0c2a111407f8373110221943fe906d0d5e256c3608c61277a0c541858be28d5f1b343609414888b151437186350c66484c1ba8b87088a2dfa0fac0150c6a18cc31b861508322ed40fa86af14ea298c50189f5147a1b841b8854311811abe31a86330c6e1bec37a86150d5d1f8e2a287e88d5f151435e87e3109e03fc1b989fd0d5e339c370887f1102219441387fd20da0c5435986b50b72131c28086d90dbe3392357c37301fe151435749fd86e603fc2a28b6f1679213e2a28bbb28091f8e2a28cd31ae22eb45a780750dc24f820fac0150c6618d45da89fd0fc6150c0fa8be1109d27f63f181f5109e005437e861512b701d42a183710dc61af443f92f30f2a05841b2827305491f8e00a8bb50fc618d451047e383ea213c00a86350c661bf437d86f50c2a10643f18c6101fe15141b886e30d7a4fb4440886504e61dbc3fe906d06ca4ef418a81610d6a062c263836103b214041c286df0b4e43642c38ccc8fc718d431986370c2a336407f854506e21b8c35e87e317c9213e00a8bb5109e256a4fcd4471051256e00a863713dd213e4fc801512b6213c0fa49f9802a18dc31a8b0492b7005431b86331619213e30a83730a8618120fac6e3002a2ed43198615083248840fa884f12b627e42a183bf088a313c900829f288527e631a8b7e92b7256c3618bb092b70ce44ad484f93f2150c42786e316d927e635e86350c662e744fe854506ea2e62427c6e30d7a18d43198615172e2ecc5d58a010a862e9a0fad2210dc6005431a8bb50c6607d43688b6916d627e42a1884e96db27ec427c375088907d691080150c6a2ed431986150832213c5b48b6b16da2dc44fc8543077e07d47665221802a484e31b8aeca247157c3834bb58df64882427c015083218d4319861516fe2e1c5c88b89077e16c47668841104a4cf42f087df8d8e2e3a0fac0750fbd06262a18444802b06249fd81890a9a07d438d94252442213ca0d92130cd219042118015083231bc6398b0711ae448c5da542582ee14ca5dac61d0b6218049268bb4909f06249fd884ea82b2c54a08c33315ed4b6e29e8a0e909f06242a681f52442005496d8a2d0a9a484c32092210d9a10644fd86e30d7a28a430c85b10c02210441289ef14120dc4185932d252a12fc42752db83ea062496d841928221b3436093e8a823153490986410d9a1b041b985450d7a4cb4a0a52138e3644249098532a5b71b0496d4af38c32187457952db8d9a2e3c57acb67067225520fac01503ea2bd41798a2295eb06249fd81f50312153400a92db17020dcc5838c6f15ea31ca597cb2d284a2cba96dc015031207d463c92db06e650442a08c6ca8232c1c639854d08321afc370861d10fe209c37987990c3a1afc2528c6f265a4a5432083bd288a1a8296dc1f5170143ee38f844683eb06249fd81f4820304043534721a1f61a9a179c37b02e2416a0fac2f30312153400a81f50e424884a0889fb13de0dc45168af58c4e1c8c25484190b622bd2621c0b303d529ae35e92da917f1af462188808e4307d417981890a9a0054a088721244229aa390c54d28221af420c872106f622fc925827319222c545c7853d06e24fb2390c54d28221af420c89fb13de0dc4518871f144e14f4390541194520deca084a6b8d7a296c53a89f514e62dd429e86e10c4e1c7c53586f3077a1e64252879d288b118c171923180e60a9a0fac2f328da48c417981890a9a00540fa92211452505c39184a9083216c430c89ef15eb2ed4410883d15ea18020fad23105e606242a68015244251a40fa941786e227ba0fac54d084607d4289850f123107d644c86bd083207d44f79417285714f451354178c321b8c43f8827094a2ed20fac6190d7a106437c8a271466229c29e93ed140a4cb413985ef0c8207d41b089e5094a1a841ca82fd017148c617981890a9a48844fd4bb58b62186494a83bd08c61a7435380730c820b8c3009231054d1ea606a86a085e7062400a82f3176a03fc1b985450d7a5074a0b8c971622189c5e887a91955505e3638ca8a7bf1c7c65453cb867624fa621c7fd27652ed600a818905e60dcc2a286bd08322ed462186e306e6151435e8419161a187443f88431936327476686c31929310e9f6827318860dcc35e85450e41310e37183730d7a151430c8865104a1534a22816125e64a5403983bd18852ed600a818905e61b8c07f83730a8a1af49e386190fc7219483687f92779))) (q (ReplayFast.packedGroup 6 0x23dc9eb8c8d168e1404284924309a601141db8433016e4114141945b19012d1e5168c8d0d7e150464b8c651956189450283330bc22f443688c9e88a7020c6548419002a020c2a593d70a6605842228b750d7e2cf4a37810b08a614544c9445388320054041854b27ae14cc0b0844516ea1afc59e946f02162d1c1db8041086602ac23d9373145a51bc2a08c9718ca2c4465580750dc2114c7428e890b1239925a3d46f16ea134c65586e1145a15042298c968217357c6648a5b168e1b840854b3d87a62dc44558b3d0866121c20890550d412dc63198b6f88f643ba4faca630c4e27d213ec37104f9020e00a8b4301052db608f8e4696871c7c29286de95e70b3c34f4a1986e22c524f9c55701020f6c23148c7a76e0d92460c333067e25723f3c6b921d50cf6208872d08c5042e2a3810a84fb2194044d06d104a0c5404485bc810700542a5853302ee23dc9eb808304fa23044638b8f0fce1afc45586330832502c5778a0108661c6c23d84872612518430d833d1945230600a808307b23fea19ec6e3287632ba17dc2fb192109f600a833d04fa00542a5853302ee23dc9eb88c0888b09f400a433d802a0cf413ec54b27ae09f4299433d8d72020c319801527ae1b8c20c88ab067a11144fd89f328162bbc50084330e3621e423d8487146620f49848cb093e700542a588f70fcd111630d8a20867b00542a588f71156020c3198419067a11143f3940b15de10cc38d847b090e4c241b986b90dc621fc3ca8879107a509c7668c63161e01d483244458c360cfc4c3433d802a152c9eb88f70a661ae40418161088a0cf442287e78c6627ca19ec6330dc61064440876f0fce0cf44f9c20b2609111630d8b7e810700542a5853302ee23dc9eb8445010609f4463c0211131020e00a93d70a9614cc13e801527ae111451880150a964f5c47b88c70b62186404184450832319c58a807516fa0ef426c8b430221231e64d8445802a152c299817711ee4f5c222827d0a9623060108a26888b00542a5853327ae09f422246af8c3218744f9444b8c321aba222c01527ae020c2228a010d72152c37192f9089621944128a29252a114c911444b8106111420c80150dc6152c299816127ae280497c88f70896114c2699243008a0442229c6b910ca21b4280945f06660cfc4ae86d11321112e35c8c61161a042e44080750ede1f9c0854445888a00549eb89fa888b020c00a93d70a9614cc222827d8c6a0f3413e84a509b200f4231444595e6211435c81610dc61064440876f0fce0cf65bf833d15d900862228433004e008400d91dc888b02ac23d81eb11790cf603a810b88960634044c3bd01ee1362041c01527ae020c044810b05f71504518410b8c6e349c6484089810602242118637002a152c299817727ae10640858453171e1afc64d8a3111de0dcc89d84452659020e0448423084e18dc00a854b06f214cc0bb88f727ae0bec46080830a82229ca1b833c810718dc693837902ee2374a1b80830406515a460c6371a4e27ec2a08b8485f7022421184270c6e00542a583790a6605dc47b93d70216230417d88a7067b020c10193f085f718dc229921906f20dcc19e86b90e3610649968641118e192435082fb227644dc02b85dd11c9231e1bc863711e24f94940839506c10cf631b88e10106080c19e48c18846109c31b83791176020c940820306c22a2c1ca9450811318dc00a854b24321c6c69393d70dc6106446386bf0112510444c8caf193628c41b98865265a41b4412864919464a5436883bd17aa136418588c091332264520853f14bd22662a385411999022646380150c6e349c9eb8a19144e00549eb854b282614cc0bb889908320de431b92190e360dcc47c827301120d825a6cb4d0a7e150451c4a198c6e349c9eb8a19144f2da462f8547144d2da629f85411441286620c93d70c6e152c90c871b11562da435f8d2716da2dbc50c932d0c921b446454b6fa7ae152c31b841924321c6c4558b6916da2dbc5b88a750da228aa5b8c5090da628925b7d3d70a962db4a2c86bf11560de429981610dc610641b98865110221e499688f910da1dbc80a86410c9209cc1b0838500ee1c2c5b7925b16e2177412286d315552dc63698c7e96df14042c3924301ee062a5b6d4590d7e1b8c20c8a2906e621e441e8ecd16d71b4464a4b698d7e31a49068a33193a151c9968641287e17842f78ca5281e2ae25a6ccc50a8e295a463cb8f15ea005431b8d270a96486438d8b9108322e1c5c288c714ea1b445c448c78a12231a5a1c54b008e50d259ec63328152cde31a90fa965f192444b8ecc95f318cc5bc4af1a0be1b6a53ac6191d9a17849024a3d9d9a424444a4a038c4e2122422c84513f528061b9941693ff1c1c5a6858c93fb189c588495b8c4a0efc53548c181ee0c5244ac6490e0d213e1df923a8fd30dc4a1f47e5862640923f1caff1686047c4a847ad81a6021a357c61d16190cf619e8aae83eb040444a41898aa64e0a00ac419002a185431b86330c6a06240fa86cd0d8223043d686af27f227fa3d6d40317491abe5c08c7718b6151ca3341f5831231cc00a8bb5031207d451144458c821a820fac44503ea0dcc37186bf002a18d40c486330c2a106435787e30f5a18d462d47e386e61afc31a86330c6e106459b8b19166a151c3618b2e8d5f0dcc37186bf1a1a) (q (ReplayFast.packedGroup 6 0x183aa42c6290c3a3192666c6f9035532ee6668d010a7e32ea666c53d0a863332667d4851a06150c66754d38df21a7aa68cb070a7a2c2aa67c47f0af9349e29e8d26a99b029405782fea9970dfc081816f035153260b78532a97302dca5c54c7859a0b4c30754c58c66196ca61d2a10c1d5306166828ea97f072c09a502fa05e52f602385c0a5ef18cc97b474581661d12a5dd08105a20bfa8e2d493238952e605582fea96f07fc14a4e919d2205540a08dd8a96b072c0798132a3f7008c8fd54b3876e00a2a58c1230012207aa57c0e9024552661bf9498a8a70b6c1254a8ba8a625541a08a8a989f313c29b54ad85be19faa4dd49b16c952ae31993d30c2207fca4b54a9884e1162887d10f0659529e2a7816f208a52967448536a08b153ca388533086605bc8224bab82d614ca082c10502da2eaaa51c36d18495266a4c902aa94318a4153549f907a180aa47d48f151d52763198295292e4f4aa4dcd8504ea3162a4cc1030631525e3088661051d52560818028a05f40bc308542180aa02bca105493815202ac33f54919f6a385412b8f84a91f0e1c54f548d85ba092aa45c0b30cfd5226611838717a9521e2ae9470908f211c5c54c4b98a2192462554858a7a14fc65e545ba8c2516aa41c5590052041426a52358aaa48d2a40c08525f951fe4cc8caf067e2e4202ec04f00b951f65c78ab70676265aa3dcbd5156e0cd44cb5479982a0e1c5e354778a9e4a660b585369beb4a64133826304ba37d2a3ac0ab016a07caa39c1c90af947962ad91e4a8e3153c298546f978a0e1c609546d83e60682a35c8ef116217a4472478983f21e22a10c053015a0e941964ce39882338c5c74c41a8423102a30d4610a0a5184289898aa8d331cc2828c80a8cf122420a4b298a1a26c21d1c3a3165214344a1546198d614344c44b41966a2d04283894ea8b731dc6428507132d23064608af4a8b302a405383a6a8af16c430049f1911627c2a28c3f70a3e104aa27c2d1074d511e37086e31a354a4632292910db5511628f8758a88718fc3804807900e1c1a415c82b054d510686b8b7a82d30dec1ce816906c5348e94b8ca28957177c321829a893b12ac24e80b89387270c2868d22937314244dc507583fe41d2a1fd3c7170d26e628a89b8a8774f34678c50919e109f635d827ca86f022c0d351738c6a0f348b9543586822632a14d3e719de14344d454278a2624caa0dc50d1395201e40384eca5e31914978541797522e3a810c61920414fb630c93eca82b147426a5413840a08540145411874e0b7c16d85dca81f17bc57344478c6a111aa02c63508c5500e1df89f925c52d76313861916b94ff625286a0a7f72f349fcc339131d4fce19c898ca5e317ac14dc6270d7650fc14d885510464bc29f8c0cf0d0e0afc86e53ed8bde40829f4c2fd09661a82810c6db20424bc29f3c5130a0a26da9f2c63526694f8640284ec90a74c0c4295311a6224bc2876c3351559419687690651ac54f3e2ae90d8a4c7498c81f429b8b621a3414d93f32781008601086170c3a18645a84897912e4f029e4c63524954f062d88602a77b153c0b8837b244e14dc5b88c4ea76f14f463753838dc64104992482b8f3220aa973c87f0b624b9a9b9c33512a944a624d9128a2ab015c8aa52538ab6494c22d534d8ab24c160b885368fd31aec3f452f9a5f251ba979c6a720aa1042940c6bb287d49ce25c930ea4b702ac2be5253832e0c62919d2bd01c602dc1825223866e2bda910c341130d486619b895c9bcf379c2c65213816a12da906c2e715514816289898ca40304f42c749ff9032222c4ff50fb8ff243ea8eec419077a116287dc4c721df03dc18c47278e4e16324ffc55f13fd43ae1b2925306c542462a18ccaa0cb190c6ac505f879e11625c9c53f0a7a2e4a812c84911161c1a7eec6e10dc63612744c48508653a161bd92b89a4f14fc62d4b3190e220cc2e9461b8cce128434e41a5834a18a430d8b30834b32dc30e8b1881a706940d480d30115286650c8b8e99c72f541978ab6996311fc2118458989f12142be4be5a0023da42c4900697c716cc321860297c31bd42e04bbb87e217725d5c37b17560d8c0e381a4976b19149bb4bb397663f742c58f589767161c2c28f5497632ec4198833b151d2ec64ae832f12552eb6284851513152eae0d281a901a607ca5d4c8c117aa0cc44cb4ba797960cc44c64ba5876e10ca5d1c6450e0d020e041861b0c3a185c5914b9d8b661924939870888a7114c30e861716c12e665cc861b0c3a2c925cccb5d0c5233925cbc55f0a124f443834b7d8c8e17943454b7999220ccc5e54b7587a63fea5b8c1d506c52d6e31c93fa969f18e41ec85c0968f157c2849376967b01cc1514b2187320d82224c49300ea1122462c5031189114e6c0862316b911162af907a8107020c671862916b5042e0ed9306810718843118b2080430084311861f169d00866b6862716b5005600a854b01061c8c299817711ee4f5c0108635095222f40f580df0d4d020e00a854b088a1c7c5778b470d824f5c041841908a62e2c35f8b750a9614cc0b0946f02162cf45164b47888a4c9c00a4b3d8a821afc65586e111021dbc59e80f913252cf62a09429031511160418b8b0106111436693e895df18dc90c44538c662bba222c083002a4f5c5ba8445167a114c65483790a96) (ReplayFast.packedGroup 6 0x1b646114efb9df63d5c7a98f0b8db217246514efb863a451c3c287d322fe3bf4a978efa9e073cdc7818f5b22fe3d02395cf1f0da61b1426e82531e2a2bd4a0983ab1e1a3c2c7c48f731f1e3dec7c28f970586032c3954f0d9e1a3c947e78f2122fe3eb2792c47507c61f4486790931e4a3e947cf80cb25653c9602682c1228e434418e80cb1f693c36037806d1e193c563698f149e3f07fc99d820f273a0a3a78dcca5183a0e1c5e74f1589ba2bd41028217041e4e7414786cf1e1e3c5418e8bd522da2f3a78acf011f963ecc23a93549e1f3c3c7bf8f7d1eea3c147b78f8101960ae43954f0f9e023c1c7b88f791f1601b41a780cb009e11d422e89730672308a750c0ef026602cca5a82531d3a3a847878f951e023e62787cf0f1fd2401c18e815d12b93c3e1298af5040a083c9ce828f1e023f8c784d17f1f5d3c0636c815d132d3a867b58f671eb23cd418e86d917a9068e07781a30da647b274ecf151e363c3c7848f251e3e3ca415e85c9063a08ec3c087850f661f4c880939b02ba13748f68f009d3711dc9e24e99817a017a74ac5a301c2169a6b3c6bd0a8a2122574c5eb27052b865708e3895bf2b7c7174ae39c7e3a6c0c08ea295c33a840c08e9895bf3a540c08e9c95bb2b74ab48ae115d2177c5724add9ace2b8c56f85e515b92b8e2f085eb15c5359e2f485ef0be2359aab4d5691ae6179c6b455698bc617b46bd4e6b84ae39aaab3c26500c519ee16f867a9bb305140ac815d1bb1559631694c722b9558e0d98ebca71b148c9c64ba588f62e92ab0c4190a610d561878354aabf073c0bd555d83a604e26ffc1511bfd556e3d190169bff076447d8dfea1130afc844927c8f1738d47148e2b1c5e1e2c71855598362452c090555785720bbaaaac409081616b28ecc0d923b1554e1978b84aaa3080416a8248aa9f03bc4438132aa6754cc01c80a9214952fe07994beaa9b03640f9554b89060ee41fc5549a3fe0f94aa3c00d0026436aaa2c98b03b62892aa1cc931332076c5195511876e3a22a2ec62d0c1d4dd623c8658a5bb1a2c9ba93c0a52310ac8fc51678a9215cc2994ba381de04da127c2dd049d2df60e88138969715c4a2e85309683011c8b38228892f119c24b4b318a824c1a431c55d1063154425787232421204625c850525bd20362f5861f25b1202e08692788f7f4b7481f478d821a490a2e8c5d1128e143c4a1472f966a2d2c288894e8ba314542898b2a87470e8c5a045818ace05943b1880a89bf20b418e82768767155c231434d8dfe13521a4c833111d0b96218853084ef54445bd422d86de21220fdc5b30c8a1b8c35c83370e5e2cc492a8ba3038207ec346885510ae20fc41893190c0617442e982c309c208b413b8275071a0b943df4277858607041a68849069209da1a6c4e108e216042b3880d05cb433c8d541fb8c8a16cc39792551746070459883370dc61ae417382e504aa174c4178831107e215c98c860316fa11c42c281fb10c6137c1d98567101620443e187d7071a106c1a48439109107ee1a681fb04ef1e3413b4b318b66191494886db04aa2cc2845c0cf08d6422aaa0c047296554fe2bb9470a5cf1aec97345938dca076c1b78592aa7b014c1b180f300514e8615d93a0aa772ae45c8832f17ad09fe145827f05e554e60e180e1217954de0e1817aa2b3033c8ac511180924442a9ac22327aa419aa99c26b2a6307f412451d186424742a97c4752379456e06e805103aa456a9f1c2d5017146ae23783b107c53d2e0db81229e8b06fc8d54e558c164f8a724cf4b1e8a13a47604daf9caa36bc12f8e48aa5b1974307552b8a9614caa94c0c700bd549e39e91048b23237447785910d821b14478855f11b1549629986ff06c5548e11985d2aa430cfc45d551f86f60d8aa8ec60b08654ed629f93b4aa3712e4275551989da05142c74ed5863e0c7476a5517a0824cf209fc55d0ea504f609f813d1be12136372830d10994b7e96f86daaa2b208c93355138fee3fd2905c37924155446445950f90464a5a907c631241d54362488410aa171764a464227844e0894a6ac37d063149f615f927c872706e41c9508d86424232a65c54f2995515e31594d4a3cb02148f253c18c32515a982c54f260945ce30c93c09403155c8b9484594022112a84c71f0f394c9630c9324a63b18bc98e54d98a925362a64c54f29914f561bb831898a71b8462953978a96134a8f6c0ef27a9439e16590e6a167012c859445d836647b222dc45d0df6116a7a6c2bd0e9e1e8c7a651e98642096c0929097272d447e0a1911f208e21d4008800323d137160368dc494071aec50155078b1a498481f4e978d763a5aa7cc71d0a9253e2a82c8230b7d540e28686daaa0317041039314a9ff0df438054fd81c243a2a7dc2d3254953e62b985a88e431c8434e54f7a7ee29aa3a9c7530db553d605480ab0cf553ce05980b50cf553c617a86650d41505e13786a097530bd433086a081a303440454b7996f22e1257ad41717522bd2a77c269065953b60ea83a4820b15640828028994f02a4653528b8356069c078928a822f011408b54eb891a19faa74c02902da0d8aa3eca8b28f9539e2af9126a9cb4864a71ca8f29c30ce4495521986824862a6fd39d038e43aaa6ec661298e1a8aa6dc275054153662b78532a9af0dec91a4c538dca1b8c62954d58cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x15c34285c704b20aec9428e3121621e1485387c50e6e194c2fd88ab089e38dc8f784031b59065634285c7013e06b415d8e3d23c638e402b84830772563c71a8195250a38c485887850fe61f148ac8653086a17ec219558f838206e4ac6d57f1c81562e40987f0832b38f48f18e3905c61a140d682bb032a38ac0db81bb1c52390427c954b2b131b4409c41958b8e027c115852f1c8206fc0da8e291c5a03cc0ca92ab1c6242c43c287f30f8a12642b08656832b03640ca9227210209c418c86c128f9561e71e85c30576425489e846908da38e42ea8e44a12b00040059094ab0b01c4233913ca11b42347145583837a38a427c94beab03018c6d6557f8a5e38aa897ce29251e44baabec7030af955ee72191e3a3c6098c93e51e38b8a0afc34380cf08d21e7c3cd87a5219e1f543f9927f07d2478c32b915909320eac1d8855f0bf610d471d8e891c8155de71982bf0d0e094c0678e432aee55e63e8873f24fe001c02f55778f460bbaabac25d1c8555ce34186851c7a38cc168887aaae30d641c090668e1b1c3481d85a2aadf0e0403d81aaaadb245448c850f124555ae0328416aad30c64aafc043022554be4c38b7f067e319aa7dc629133d2c9e3138625164d25065018625128153de424917da2fa527c57652d786da0c3c96b54db9912143c637549fa2fa0db45b9537f979a0e1c60d4ded95ee2c041c38b1696d34f149bf4b5f927e261c4aa898d122626245b48b5e9bab37546f681491d8d37560af8dd4a913522465753c5a91251e428793a997964e0e1c38c18a6ff31e4649850f195d438606290e09b6b0de46da472f98ee28c407f8b8e8ba317443974bab8a9e2eaa8bec37106d62c0287fc55b08b13ad687f8eb5087e38f287fc443086e38ea7c1c34f04f53c8e06490ff092d3bce0a181269dab122ca8585d9004e0fe26b4d3811ad13aa60d884e5024d3a9e234937e9ce310dc24b85ff0fda1f5c20e4119808a046224bc437092d39ae164825f2279399e39e80609bff0efc65f4dc182ee4e726dbced51f0536d682581cd06c122e645c8dc11b6e09646da4dc184be099473348b99ce239ac6e048af915e22e46f84dc992562ab40ed89e4915b22b46e48dd104ae3aa26e4cea704b2372247fc62b298e198434f48fb91f637fc47f4e879e463f7c7798f6322fa3a1a9bcc5450a8e32d29aac3fb0b8140a68148270a67712e4a7b4e5d897214142634ae39cba2b8a996c5230eb14ba61e993aea3a715548c244478e36111a814c20f06093a9e12f82651d4d3a6635d932c9cbf18f48144e5b8c5619fa3c7cf2b04ea527c3c7483b805a17e474c883b0e813876291907e9bd7172470e4de59bd617246f24185830a397a570ce5b15c1473641d8784a2db15f489cc5490a6d37ce6f985ff1c05441e86783e4a17318e42e050898c6e492a830c02523f24026aaf8530a00f51249924a5f949e14f452f4fff8a8214f45234ff9805205e41b14ff7884615c42984f3ba7aa010c79d4ff386ea15044244fe98df61a727ddc3bf26493ee641189f09f5f16240da81e49f5b272424989a49f57147c2b785a29f3f17844ea4f95a12e04927c7c2f90f39115e22b91389f1716bc9744f898c324e0a7bfccfb0a2a26b27bec50f0a2627127bdc50f0a26271a7b8c5df139d3dbe16e82708cd319a434f4f678bbe29b27afc2f5048209c27accf290d393d0625986a69e7f033c8444f3d8dc20e1c1b792c89e770a141468224849f093c9d4869e9e6b47e49bc85309e570db4a6d403d807a023a1ecc55707b2134a794c48d29f53c96319869c96e3073c5b84f218a460f7278fc0c704ca1a24aab4f1d8df61bf40d340d18a961c0201ac03501a13c5601f92469e1f4bd42a8851b1e1b01142694f0b870e0c3c1a949578d7a1afc4ab4f0981e214ca780c55909b13bf62ef864720c1395e25491d298f70c7463d417f830e05fc72b4ea184ee278a74ecd3b13ae141c6894c7b858e08ea428c42707751cae4cb89910bca17844ca8ffb131d068e06e885101de09ac0d181d3221e47320d1c0dd0072100c206885104d6094c82a840901de068c39594bf026e04d436380b31d3a31ec99d8205041e4e741478ea102ba516c77e898b275e14244c64ea19e4e3ec47f2917f1f2d31ee7b58f611ed21384642898b28b614549d78c7a9d3b03bc39581370d8e094c75080ef026a06b40598137297e3c0474e8fe31f023ecc7e5847501963c1e15d8f038b92552274ec31b01de014c78183671e0e3a7478e917f1f553c1e7878f949d3b17241638e9d08ea3becaa483ad01963ee274ecf091d393c0e18d81ff00524d041d58f031f2a3fdc77d847708de40243058ffe9e073c1c7c58f1d1f760134163806d1e0611e42388ff90c163fca781c0cb1e053c1e02784751df63c1c7bc806d01960af4781d0b908ba0a641a3828e9df717247854ea181de1cac09b86c70636094c0298ea11df607fc01483ab1e063ccc7af8f671eae172423a8f0b858e441a781c6d91dfb516c4cb8c850a164ebc6484ea181de04dc363831b297e094c77e8f031d423ccc77f877f1ead3c0e74e8f5922fe3cd277ecefd1ea645fc7984efb9e7a3cfc79d8ea189c21b64642472b84a603bc02984dd0d8a1b4ca5a8133016606b475086cf1e3e1cac7818efb1e7a3cac7858f3a9df7094c57a939d1df63bdc7998f2f069e) (ReplayFast.packedGroup 6 0x89c11cc4051c71089e0348e3f219a39042058e37044e4a741298e2f1c86036402885c9075a11d41f287d1219e424c3f790b11c620b6411c8e29038a1a6ca7e84871c7a38ec82a8e33019e1a2424b42399c5e4a741298e430b9201a471f840b1c6e0eb48668e4108ea0f943e890930f9e411c1908239001e3d12034c227253a094c7178e4301b201441768e3700d238f4240878b1c720eb41758e3126420b6471a91f50d363904714847506463bea175ce2f1c861e2c71c85c9044e01a471e82ed1c6e4a7412980d900a20bac05990b10f0a1f4c9cd84e12232390263dc323228e1e143e984e527351e2e03495d485d738bc0fc82c104e61204a7e91f50d361e2a034c227253a094c7178e4301b201440348e3909160bac71882c103f231ec05c869b03921e2e0e381c31c52390471a8e2b0f16138c1919333217e17ec2e187030cfd31ee113929d04a638bc72182df05a638d471980cf0d120c749a2904d228d0bb62058e3f1c8610241ff8e3d00d238e2113ce431c5e39142e382c9253a094caec82271c7e09bc71986d90bee20d485387d518f608dc8c18e3505da17ec32842279c8610342028e3d044e38e2aecce43253a1a14aebc26f1c6557562018e3ca3af00e406c826b21490e362008e3c85d7122c06c805126420b6471a80b90d360b1c0d681c9038638a472083232506475c3ae87c30f46424c0ff95d51c66095411d8391071a170c38183470cfa0a3c340829905d5575613782a920dd475e8eb95d3880a38fa8cbc5c90b8e38e48cb8e44a307032c7168255019e38f404980bb00a242c411d8e31063a0c8471a8e292642460c23e8e452b2238e23a4c2d51c6201bc1678e3305ba391402582b7019e11b434387510e921f143b186530cae17fc3828e3b1c8214bc71592832ba30d3c0b355cf837a012c19188cf21a2437c872800f0479233e004800b119d4cce11e875b266557360d881b32b9738a41928e34ab93050c0998e28ab8f171472155c58f921d54ae2831b064a38a40a48126ab8b40648088e390b860fa2adbce430d120b8c24881d901ca019c2028e3f0b16057413195b6ab8713e4720511788d6445aae0c0bb1c7a3bbc06e84011c5a36b471f8e4302b6559aac5c49f2b1611b471e558b857e15fc24f8e3d0d0e1264ac58652ab7f075438a860b22d956f699b8e2eab77098c72155b981b238b406e8e3d01b638cc03384051c8638fc34481470b1656de49b89332b6b1c8c35386fb0eb156ce2fd8296ab63004400981230eb608daad7c7cf0fa2411c8498123001e08daa58c7ef0fd642eca58474b80a21d2a1c7c70306360d1c1cc838f1c6956b61a395ab82fa05eaad4c1b3057a207a8a9c26707ca454c03155a780de0b0c86855a588d2119c2368e391c763914acfc5d52a95450e15d82c11c66450c71850cd80a2036420581c91c6e10142068e391c7a0eb42348e4320aa089c719848d01720adc16c82dd1c6238bc0fc85c904b243329b2c3251c5d4ca61f28e9d8b92390a2f9c46d1c89146606d90a487c707f4135824a87c3032402f42279c8a478cad1406980d20f7c2808491081d01a606c805108d2013c01d8227001a004c1d88e3b07c6567c24380690b920f8471782dd0d3602e471481ad0392071c7208e350b0a4d9471995a70ebe1b640a688090a3101a606c805108d20fa426e84e509c238a472081c500d252fc9948f292076094c71582dd1c6638d40dc8e2f019e4d1a1f1c03b044e0ec471d850108d20f7c72291e30b8a38cc36c83e307d2137427284e11c523904aae80690a561b1c13684d50bba3a721f1c6830b8a03643e8883923b6094c852422787c639142e2927f0d061f4441c91db0db2094c12e85f31c5e16d40fe822687c70364234959f07ca0f8c2e484e509c238bc7148e4105ba07142469328ab3f036402884690f9e1f44867904721261fbcad295a71c66567cad055a781b201441698f29255202e434d8e411c6a070c7149283063e3d12ad2d0cf0fde11a42468e410b0a5684ad1d0551c65568606786890931567e2c28e41039202e415b82d905ba38c471781f92b3b172412c8236ab370984aab559984ce01823ecc3b111121f64867927eab2f0ec41d78e3907fe38daacac04d0ea2436c3ee801308414c2e037930aab23390c34295930b9e11dc2068e3f0db217dc41a87c9214e5642ac9c2591c8549f612a95930f3e49f2ac9c5cf08ee433c872959187ca004c94353f1819e0b2412b8e9a974b113c5d251b3819606d4149510ba21638c485887850f8a194c2ff91598a5e38ea885c48903aa014494280d91c5a06c471484f9065249ea827c0910b8e096485887850f8a19442ff91591c750bb634285c704b20aec02681f70016004c00281f91c620b5c148829705320d7c1768e2b0f3e433c39d927f00be38e46d6904f1c8211e40dd90dca09f015c16b848903aa456c9428e3d01b211b49f881af1c59194634285c704b20aec8d9865108f21c0c72081d5209e07e471882d7221608ecac7c31b074d413e34285c704b20aec885823685271a142e3825905764374037806d001638c4715904f046e0d7c16b82990f0a0a4c3e285fb0ca5437615d804d21b61d3c86e81f703f2204c14c8e310ca64d7c93a90670bf6231a735c5c7212a39aa8acc259035a027c0ca849122b23bbcac6ce2d035e06d4ac651598906)) (q (ReplayFast.packedGroup 6 0x17471e81ad019a162c0a3914b028e00ec7178ea9255e236a02ec05d1b5a568c721805d1b5a089c716803b1c5e06b412c82bb0196103420184091c7e38e471b85c9075a55247c184750f0a39043e981d307ce1394714405d9c8600ec717825f00ba031471681c50386071c7148e2b1c6a0c8caf590a921f2411c0028e6680bb017401d8e2f04be06b43b08e390b9255241638e35223657cc9574761abd61d8288dc1c703a238b40a18e288ec31d8471d8071007638bc12f83911c8201747a58e3f2236440c8cb511b80e200ec71787370e761d549598e3503a2073471490f11c553d2e01d8e2f04be0e4472080630e6e1cec3aa92b31c6a07440e68e291c56138c9418f4a8ec300ec717825f00ba06b420083fb2bda38dc03180310e6e1d847358e451f5e0b04718860b22353ebeaf6803b1c5e01340d690af00da38ac0e581cd1f5d39ae12f82c91cd5446e0ff81ad01660a5c148834702ee38ac0b380ed267e0744714405d807638bc12f911b1c8a02541c88e4108ea38e402e873700c61004af64391807638bc0d681d303aa072471483911c69446e04a80a1007638bc0d684792a6239040e981d51f5f44bc71a4f83814200ec71785c908ea08ec72081d303aa38a446dc3231c69017685387610eaa028401d8e2f00ba170c8588237047638c40fb800f11b638a41918e35038e07547168e4110ea138c2008e3e91b706b405981cb03a638ac72084711c76182c44fc29705d70d1c0b3405d8eaa1e1c04a803b1c5e06b41758e3500ba39040e981c91c520e469d18e2c85d7071c0e881cd03aa38b471492831c8221d423884dd2a9638ea02ec095014200ec71781ad016a15742388e3b0772100489781cb1c564adc9a485fb1c6207e47c1403b80ba00ec7168227038a57846d6403b80ba00ec0d681d9072236b413681451c8638cc71480cb03a2072c0e98e351c56390403682eb1c7a11ac2c486891e9a23ac46d88bd0e461bec35342eb80ba0e446d6815d05d50e460ac805d80760e4402e82c38196031c098ce2d044e36b202ec03b00ba1e7c39d889e80bb01747d781311c7207f49448e430ac63912098c2c31b5a04c439d804922361d5402e81ad01664abc71a82bd0cee390c2e1939b1c8211d4868800d22a54abe0d681d1039a0754714928326ae390288dc03b0e6e227e09887bd84d636b22b1c2bf2bd104c6721803b02620e461348e328263031cab3405d80760b0c6d682691c66390c063805d0e6e559a02ec2c30076390c9cd8e411b5a09a471980c700920c6c0d687bd0eaa1ed48548e351c5a0af402e83911c5204c44c5889f0ac656a2854c1c5038638a48548e2a8f6b071c0e881cd1c5a446c71442c384d600ee053803b253636b201dc03b038a38b40ac8faf125500ee9a587b51c523ebc0d68dad2bd600ec06282c31c7e57c495795f3a08e1cf403155e3829236b2aefc1451c59439e2359110807738b40e38e35039239040e18e2b1f5e02ccaef824b049200ec2e1831b1c8a42a423c82cb0eba578c40980c721cd577e71681c71c6a070c7158faf040238c41b3834f153d0b0e6d68faf02860b0c72281fd00750b0e6d68143018a06b4a9887b52be6000400190b3057e0b141618e332bbe38c2af9c1431f5e1ed406281ad2be6016c00492ceabe757ac0248faf035a03143da9161215e38ac16581cd1c6957c66d68e3f2bda138c720939b1c854d2e9a580b32a171b441f1534b814e02cc9a54faf84a6049c053929a9f37098c71941279c86099c6d6403b8166092c721950b1c72092418d85c3035a029c01d929b1b5a4e6c72084751f3638a427481269f3711d40e28e2d018a3e6c0318e370e7a101c3bb8faf1c794e6e0e981d5039238a402e8e2c8077542c71c80b30496390c71f82490636170c05395f32be239040e981c91c5238b402e84e51d5242943af803b0fa64e6c71b55f1aa1638e4059824908ea1384af88931026238a2af9ce3f03a2075471484ff1c82138c49855f189c606b4059824b0492542c2e1831b1c72049e093875f0fa64b42af7c1c502ba38b2af6ce3f251e056c0e28e2cabd7056471681c52bc30524714553188ee11b41c68e38a1cf439c71952d189d20fa23dac31b016654c2161ce4300bb36b41338e35063e1ed47228dad018a38d41618e3900ba018c7208737039e1d5488dd1131c551ed66d680c525a238ac0e795e104ce38d418f8e351c821c1406281ad21821f0c1c842c3abca0c6c6d680c503fa38d40d685d92a164b341298e33218226443d187b52235017606281ad014e02cc274847500ba447c16582bd058638f47228e331c621a5c13482a906054b4671a95e125a238e423b95e2a5a303b471a95e12bc611b49688e3cabd31a1417752d1835a36b4af2831b25a2579e1fd8e36abcb38d418f895cabc703b403681ad063e42caaf0c2c505960afc7188e351c66577e42c83972541465e1fe8e36a09f015c05c928505b60b447188e2f1c6601bc0fc9197018e413c9a355dd8592097c232848908fa120c32b8e411c7a38ec06495850ac21262aedc48b07f1576642c8e32a68b38c42eb90109ffb097c2e48ffca6671214720532181b609b494d51d781be1a6a7d7c0c902b23eba8c1c6831c85433613690bfaaf638ca77dce411c861624ad0478b87620f92176c31f1c510bae2068e3e844f475c034c0691c7e) (q (ReplayFast.packedGroup 6 0x4a94abb435980460adc1ac87651c8a1ef42eb82509dab003c7a281210252390426e84e50afa38fc2cb95de902b38f477780e301ba38b47198dad0286559a3dec7651c8a0d642eb831b06b2027404982b701ce008c1258253259a38cc15e8e35064a38a43de814910291d961658e3506b20adc011800f0eca094475ac6c9074d1d9616587651c691da601280232512176436995da8ecb0c9c1ac441f825241248d543599c5e0b1c15d82c11c6a38cc7188ef306be0d649c28e2f058238c41638e351de60d7c76a82c91c8a107c72095bf09f603d220fce2f058238c41648e450c1638ec2fd82c71c6a3bcc1af8e2b068e0aec719800f056e3b543a58dad003a4aa47168eb51c7a028407393db0eca1da439d87dd0842107c00383b1252638e41fe81831c7d3bce717800f058e38d41608e310592391438990aa9dab38bc1638e35056e003c76a83a5059239142438e3b091638e41d8848d1c820b0471882c71c6a0284073834706be38ac9ed8765219e4ca276ac2c91c8a0b0471882bb1c660adc011867104653ad61648e45001e12048a14ea982be38fa735c5c70592097c11b87850fe61f14aee4e678bfe38c2441c04b009a4d94714480988da11dc71e887b1c710e3e71680bb1c66050c0d8831b001e098486087c3071e202440ad5f3024120260a181b101ce000c94195ab21c500460de804b01921cdc3e480090022207c16382bd1c5e38cc9908dad259a170c2ec88671c711fb60de804b0192050c3da87ed0e6e1cec3e487551de6048426e800900221ddc7228ed51c7211a443395a70b864b4c71847ed819244123dac1bd009603240008007000604843af90bb259a1f4c2e188671c721764722877788da0b2c868476184ae54a22b3ce392b8e38e41d6846907ca433c3f79183216d145e71b8e39075a11a402780c9001e121428b8e450ace38b4a86805101b61d2c89b914105a238bc7188e350b9e06cc88395a68acf38e423480c9001e089c06f8dad226e38bc2e782c911b5145e2428491001e0b4c3a58410892b1f4c71b858b0192125471c804f08d23a9c1d691bd0d021a1c1f284e11c8a170c7209399235a38c471a806f036656a43b9913e892b162c1c88e4108d61076ad08e4287230ee42c58e432b4211b472284f70baa576a136c0c9092238ec75a8467092908e6245800f045f0b4c3a541e385a643a20c1c0c502b64412034c785214e1f4c39b83e5000e018202ec26d0bb900ee00782b7057e1d2c719400f80ba38f4064803b1c5e003c2358e4100d236b472a83908133440c71b40698ec238e4ae9803b1c5e017471e800f08d639040ea8e3503a638a419181c91c5a073c94180c90b16051caac400f80ba38f4064803b1c5e06b46c5822f00d238b420e8dad0132003c71a81d1039a07547148e2b250639042c48145047238fc27181e30f9a048c0c182c90ebe1fcc4048815216e125428b92ad0c42359c9634239883a36b43b08238801f017471e80c9045e10746d6809900d238b43b08e39007638bc02681ad058e028c3bb800f1c52074c720858903ca1014af78e3e801f00ec717804d00ba38f40648099035a0b1c86890e50ec238e4191823d001e101485981cb828e38fa04cc05d1c7a03243b08e39007638bc03680991c56072c0e681cf1c5238d472095cf09c6574a20ec0691c5a017471e80c9007638bc20e806d0002002471581cb039a38a471a8143273e478220ec05d1c7a0324117803b1c5e06b4721825f227a0b1c71a81d1039a446c7148e2b0263018c39b875521e101a602e8e3d019200ec71781ad00d207140e38dad1c52481c71a40c981920334098422f8b861d8471c805d1c7a00ec71780b5016608bc6d682271c5a0ffc2028e431c6e38fc2e3858b1c8a220c3b08e39007638bc02681ad083a552c26e87b50146203c2bc85671c811ed63b08e39077200ec71782c7058238d471881cd03aa4d2220ec05d1c7a00ec717804d035a02cc71d8eb5075e12543f687eb0fae207c20e82c1057617ec7188e3303fe08ce1548290845f399c01d8e2f058e08cc1178e35223657cc3da4e678b8600ec7178e671c7e57b4721825f1e9600047d74e678ec238e401d8e2f035a02d405983fd1c8638dc12f8e6b00623914888888380de01c47188e3b2a96182c365867e8ec3017471e803b1c5e11a43b08e2903a2071471a8e2d058e03344418dad1d3a4d0c72ac25f1c85236e12d93429107017471e84690ec238a40e58e2b00da06b401d8e2f009a071471680cd03a238d416380a3101e434486781d31c8202d405991170d02371471f84e1255a0fa495d87030b8619f4722476180ba38f4234803b1c5e01340d687611c7e220c71680cd11b613a472081d5039e38d47159283058e0c8c03690d12166433c0a18dad1b8b102c721919f1c6d236e02e8e3d110638b4066846911b638d40e68e2b1caa05146e24e559cce017471e88831c5a236c71a81d51c82162423480cd223e36b43b08e3f007638bc0d680b505920b047228e3108160fa471b87cf219e203c3f7856b092a12643818eb50d023952733c03b1d3a38ba46dc05d1c7a220c7168469019a00ec71782c71d3a573a441c05d1c7a11a401d8e2f00d2070c0e481c71b5a38ac7208e35019213a4441476180ba38f4234803b1c5e13943b08e2d00d2070c0e38dad1c5638d406488828ec3) (ReplayFast.packedGroup 6 0x39141a5801d001e07b405c80bb00ba38bc0798e2b06b2173c23b842086a308cc722834b003a003c0f680b90176017471780f31c560d6423983511c72173c210c4211c5a06bcaa444218176106e1138e9b1b590d461a881ed004a106c36483f888370d4438182331c8a11cc00e800f03da02e405d805d1c5e01340798e2b00da0d6426e90571c8206ec051880f0ad90d461198e4508e6007400781ed017202ec0ee8e3500ba38bc02680f31c5601b41ac80e7083638e41a8812f20ae0ea472083470376428c9ed4351883638e41198e4508e610641a5801d001e07b405c80bb03ba38d402e8e2f01e638ac1ac80e7004a0fe42e1835122da390220dc2331c8a017471785cf083508ce00781dd046638d220dc34b003a003c0f680b90176017471780f31c560d642379549035e38b411393431b590d46026806d037642d4051831b0ece0ea41a393da869707b402e8e2f065313f472142338e260ca41d341ed80ba38bcaba805d1c5e08cc0f68e3108ca01340798e2b00da0d641a58e390912120c2458e411c7639140dd91fd0bfe1d4439b87dd09590d2e02e8e2f046607b471881f908ca01340798e2b00da0d640738d891b1612d4722848d090e390471d81bb0762028c868875121b61d9c86787dd0b9a4f6c0b291ab0842106c1a5835109ce17f48a244b583f211940798e2b06b24a1c2e7878526161f4c0dd85691c820ec42428e3a846703cc064876483db119402e8e2f01e638ac1ac81ed037606bc7208e2d091a12241138e451c7236b42e788da83db1194055805d1c5e01340798e2b00da0d64051874f21a21d443b390931026433c3ee81ed1c8a12d42418e390b9e15a4009928704a6564c71982330bf642643294233804608ca2b4c46507c912d60798e2b00da0d64232805d1c5e013405187670ea21f740f68e4521a2433c07380231c7615a414b834727b612d22b4ce3b08ca01b41ac804d0ea21f74868873b0bf612b225ace41091238e42e7878a895b119421083b1075e38e471b83ff07fa36b47218ea904be018a0f6c46501ce008c245848d090e38e47208e3b27b60ec47a541dd80ba38bc02680f31c5601b41ac80e700460e140dc81dd072615a43b384ad08ca122c24684870ea238e47208e3b0fba4f6c1d8834f03da1082256c5690ece07741c980f31c5606e41c2805d1c5e01b41ac8023001e12b42e185d51c72390c27e866b1c624d0425a85fb0c16390471d84752b2919ae0dc80e72ba113f6007825904be38cc3a58dac896b4d04305866b0d9e45b2256c01d001e02e42b4876703ba0e4c0798e2b03720e1402e8e2f01ce009401184ad096a38ec27e8788896b00940ee84b50e9a38e41c980f31c5601b41ac81b900ba38bc026801d001e02e425687510fba15a43b3838501ce008c1d887110f134d04ae88e308e2317ec21044b583ba0e4c0798e2b00da0d640dc805d1c5e0134012801d001e02e425687510fba15a43b3838501ce008c72087111c764f6c1a78e31268217ec21083b109691c4671592b709fb01342fd860b0f1238c2256c4ad1c8211d425ace3909fa576a256c00f0e9a38e42348e3d095a11bc71d44ad8e2212b425a8e890cba13ec2be474d89f2576a2b4c1dd072603cc71581b900ba38bc026806d06b20074007873d0146119405c85691c821d3423484671c7238ec27c959e8e9b077439e80f31c5606e4036835900ba38bc0268393014600740078465017215a472087a10f020e140118e3d22ba03747198dad04ae0bbc34095c11c7211bc71d87110b8642c4718860b26811c46388867c8ad311ac23a8e3d1c72038cae08e328727007400780bb019202e42408e3c83bb03cc71581b9070a0174717835901ce0074011800f1c8a0e4c05d80c9017238f423e847f08f638e47208e3b0b9e1c140ee884b0fb64dd444481ed8bf64d0471841dd819238f423f8e41012a1d9c40781650ad205f42bf81dd03da38b21c9ce4501e638ac0dc805d1c5e013403683590f821f2c3a780a321a2424c40790cf072613743ec8e390b9e0fac009874c8fb3137427c88851c810e4e0798e2b00da0d640dc805d1c5e01343e5874f1026424c3ec8e4107262f062e38e4287271c141c2805d1c5e03cc1ac802326ea17ec9a08e310d4a0c6c1c947d980ba38bc02680f31c5601b41ac81b90f964344867874f212600948e78e390b9e0c7411ed1b704791f2e079847908ee11cc7208e391c76415caa547c1801e1b3cac4439381e638ac1c2805d1c5e0d6401193411c620c741c9464d804a0074007846508da10cc8948e3c872706e41c2804d00da09cc1a786a506ce2f043c090e50f824344326839280bb0cac02e47659c7a11ec23f85388e5311dc12990cd1b5a571c394405d8046094402e85db1c71017601182510bae39142e1824901e638ac1ac876500ba36b43e58ef30376390423f8e3d10b255da3e5c47701ce008c0648e3d08f611fc71d8e411c860ec41f287d90f9638c43b187d727b63d2e21083472b653bce2eb805d1b5a391423b82530b8601b4394405d9c8a11dc02783df04a601b4113805d1c5a38cc72181af01961d3c3dec7a30ac51d9601182510bae3914124801d001e02e43b28dad219a037471e4765803a003c05c80bb004609442eb8e4508ee092412985c301e638ac03683590e52007400780b9037606bc7208e2d1dde)))) (q (q (ReplayFast.packedGroup 6 0x1084256c1450f9912666e28e3e8843008c03780711c6238ec210860b22411256161805d1c5206fc04c8e3909d20d642e79593069510860e58e2b013238e402e8e2901ce0d1c1af8e3506463d148bc91f086a30b0c1a842978c1605e414b435180ba38a41ac81bf266d0d2e8ff954707d5093604c8e3900ba38a4073801d001e02ec06480b91c7a11fc23d8e4123e638ea0e5c16100ba03d2097c59703e5026604c812f0bb638ba0b1c05d064238a2097c05d1c520c8409740c780ba38a400e800f06a1026602e8e2901ce00940b183f909ba072c71e8401080636b494780c7013e025409190970131031e0128163039638f42018dad07f638dc018840100ba4a3c72183f909ba38a4073801d001e0d2c72081bf0246093482380bb018e1cf405c8e3300c20b3c12f8e2e8697072c71e8163025e0174714801d001e0d2c7198351a382038c71a9137064638ba1a5c163039638f42018dad1c860174714801d001e0b0c132824d036206f47168e351dde40ec8278e44839700940b183f9039613dc720426d80623c8c8ac41cb81921244012816307f2137402e8e2900960d64073855d037e11ac1268dad044e10140e58e2d1c8638fc2d287cd296242dc2c386c511ce1794485424d804a058c1fc84dd00ba38a41ac80e704da048c12687cc84db0174af0423386be38c20b1c12f063601747148023016e09441908e2e825f0174714804b06b2039c09784650912120c23e848b1c8238ec71e8e45037e01c4064875121be1fcc2718e3f07fa38dc7218683092d04be02e8233208e1cf41368dad069638bc0b18e3303da4a3c1fe812f1c6d07b616195671c85026620083fb0131058e0078163059e20240f6434b84da36b411990470e7a1d748498359046a0d2c719809502c509b6119875f0fe6089c20183ff080a38b471e8e371c7e162c13684951c66058c11c85f286970d6472a800481334a3c04c4005800a017a11ac2570ec200160028234846701747148025001e0d2c71a83510122027c0df81b102c639047168e33044e36b41198e2f04ae12641fc84210baa3bbc0cac1951c89126602e8e2901ce1374277928f024910860b18e3306b2009400783f90b86175411d8e450f0a1a1c3f987c50932195c2bf957c8467024416d823286a3017471480e70242072caf1434b80ba38a41ac80e7004a06f4998812109ba0fe42e181cb1b5a4a3c1fe84011c6e38f472195a5006203240b182eb1c6638bc34482650bb2444435088b5048a2342175c25f212a42d20e5c227080a072c716416380ba38a4025835901ce009417582d3059e0b441668e451c5e38d471881bd00de058c86880c91c7a100472185c70d4a424c201875d1b5a4a3c8f042ed8eb61a92175c05d1c520d64073801d001e02e43a580bb01be36b4716814303620484859824da08e0004a93423380ba38a40738025004606fc0d88e411c5a089c6d685db04960fe412984dd09de4a3c7ca806283db1da472241dd80ba0bb20b1d0bb21ca04a48d086a4825f47bc721405d80ba04bc72282d31c660b74717825505be38d416c8e3122d201740978e4501e638ac16f8e3505b238c41a781dd01ce058c3be412f80ba04bc71982d1059a0b3c71a8e311c5e07b43be82330b860c74352423383da1df402e812f1c660b3c71782d11c6a0b3471882331c720c7443e423380ba04bc71982cf1c5e03cc71582d11c6a0b34718834f06ce02dc01283f920ae1b2c7208e430e0a171c62641ed81e638ac02e812f1c660b4471a82cd1c620d3c0ee80e702c71d8c0b3412f80ba02dc012802303da38bc1758e3902c6176c1fc812f0499058e1758e3903da38bc1198dad04c201240798e2b00ba0b6c71a82d51c620b0c0ee80b7015201b41ac80e7004a003c12187cb07f243440b184f50e7605f471f806302b607ac71642eb846636b4130804901e638ac16181dd00da0d6423b874f0f460b0c2b18e42846703cc715805d03da38bc16d8e3505aa38c41a783672b7609ac54f41edab26077402e80f31c5601b41ac81ed1c8211e45e082c3261638c416b93711c6907b60f6846d2a6211dc3e58e3d1c7e38e42e183fb080638dc6d68e430d0a47bc39f883923b507b602682c303ba03cc715806d06b21d3c3d181ed1c6a08cc6d682271c5a405c149c6851c8508ce0ee80f31c5601b41ac805d016e00941198e390b9e4dc2119c4f907f2170c89e41ed85860a4c72141dd80ba02dc05480f31c560d6400e8091013e06ec0d781b91c8238b471a903b044e4aa416d8e451b5a38cc717825703ba3a6c71c41dd801e06568278e4280bb0074007805d1c5e07b405c80bb069608cc72283511c760bac71680e123ae38cc0ee81951c85077600e800f03da02e41758e2d1dde08cc72291d71c661a1c236834b0176077471a805d1c5e03cc715806d095a4372175c4211c720d4471d82331c8a007400781ed017202ec25682eb08f211b440487cb0c9a390471e8e330bf613e4ac586c9225212cc96142eb81e638ac0d784ad046639141a5801d001e07b405c80bb00ba38bc026806d06b2039c01180a30e9e1d9c40982eb2616196471885fb113d12b61198e4500ba2f0471742eb81e638ac0d7805d1c5e08cc722870317820174717804d01e638ac0368359003a003c0f680b90176028c3b3834b03ba38d407390b506360bac1d444218466) (q (ReplayFast.packedGroup 6 0x50c04a809f08ca003c05c804b00ba0c6c1c780990afe1654aac81e51c7e000c3ba873b03050266232800f0da615f202ecdad02865792025ce2d1b5a01747178465001e007405c87150132012c2978e3b08de38e42ec84b32351012e0078715003a4a0c715804b068e0c9c1d44099801e127a02ec095013e028499b404b8e2a027c232857d09ba43f443a401d85ba0b7c71793531c69003604c8e39039638ac006847508de4564720400d839638ac02e8e2906b2039c00e800f001a390409780c7024a391414b848d0172012c71e8eef22de03747168e331b5a050c9ae404b818e003472081251c8a0a5c075812f00ba38a41ac80e7009638b40d884ac8097026471c80a31c5e00740928e45001a39047948e330096089c6d68e9d2741012e0928e45014638bc0068e41003a012c71682271e5236b412b8e328097031c0928e45052e003472080eb025e028c71780991c720174714804b06b2039c0d8911f0f9a43446d68147219e1262092c00d1c82031c075812f039638ac04c8e3900ba38a400b801d024a38cc8b78e3d0252094c0b18e2d223e14646d641638252094c063800d1c8200740928e33025e028c7178359013238e42e792a501be1214a5c8307257638ec34087d110260aa473386528253031c0068e41013238e40518e2f0b9e03ac097805d1c520d641a581b1083638b2092c0991c72028c71785cf001a390406380eb025e01747148359003a564c1a581b11c5a089c8fa8dad27e238f2063c12f014638bc0068e41039638ac02e8e2906b2039c2978e3b00e2031c0928e4505be38d40de912a824b031c0e58e2b001a39042978e3b025e028c71780991c72017471483590b9e573c9608e350bfe0b5c71840c7816e04bc0068e4100ba38a4073809101920b0c71e8e33018e0b4c16681291c8a38c43ab87d7024904be0518e2f001a390404c8e39025e032416180eb1c7a38cc05b80c705a60b347228e310b9e1a948f58124825f026471c805d1c52139471f84dd014638bc0068e4106b204bc0d881bd1c5a38d411382ed1b5a391412d8e9a825f017471480a31c5e0c840ee8e35013238e402e8e2909ca38fc26e800d1c820d64073812f02c6391414b82ed2bbe42ca0eec0991c72017471480a31c5e0c8c09781631c8a0a5c74e805d1c520d6402590d121ca433c0518e2f013208f471c4163814638bc04c8e3900ba38a402583590b9e093486890cf21ca08f2097c00d1c82072c71581dd025e38cc05480a31c5e0174714804b06b2005c86890e502c6391416c8e31228e094c12b90a51b59058e04c8e3906b2173cac9823a825f028c71780991c720174714804b06b20b4c1668e451c62173c037908f0d49028e0068e4101460b5471882dd1c8a01bc1ac82cf1c660b0c02e8e2900960b6c71a81bd0ea21f74092c1cb1c56026471c852f111238ea08ec12f251d028e0068e41039638ac02e8e2906b2039c011800f01d6028c08e8e450bae0a5c128831b21be06f471a8715073d04760518163001a390407580991c72017471480e700460d446d6811d0b860fa43e787d3208e1d041c9824906360524092439380ba38a4129816d8292018a08ec3511b5a026471c802304964b34abb40a382c6003472080eb039638ac04c8e3900ba38a41ac802302da04740518e4506a236b42978e3b00e2431c39485c30495028e02e8e2902da047408f800d1c8203ac04c8e3900960d6407380230bae0a5c24682510146411c3668ed482db058c0068e4101d60174714835901ce008c0b68dad044e38b40d883511c8a175c14b8251063642ca1a8c0991c72390c99091e31c6505b604c8e3900ba38a42728e3f02c6003472080eb06b2039c011824d02da06c40de8e2d1c6a0d440558392873f05e41d24393801a39042cb800f03e50d4626e80991c72017471484e51c7e0bb4722801d254a42fa176c48d0e2a4afa126c00d1c82072c71581dd80e245620b6c04b21661d443a3831b0fa6001c12885c310cd058e0068e4101d6072c715805d1c52012c1ac801d001e38f48fa847f1c5a02e40d8852f1c7601c440f8737102a390a075c01d001e02ec06480b908fe38f2006c1631c5e003418d80eb05865762075c1cb1c5605b4006831b0046058c71782db04a2175c93b8e3100de39142e1824900ba38a40df80991c7213a4025835901ce00743e687510e521f4c71e80eb1c760514a9c8e2c801b058c717816d05b6017471481bf013238e4274835901ce008c7a2875f0fa6077486f800d07d6170c193825083bb026471c8393049905b60b18e2f013238e400e800f1c6a07740b680bb01920b0c71e8e3303c60b3c126ce452b8e09320b6ce35013238e4073805d1c5207747a2875f0fa642ec0b18e2f037e13a402583590046437cad3800d1c620fac16a85c3052e094472286d30d9a1c14481416382c60d4471980991c7205b472285cf05da017471481bf09d20d64073824d119e437a176c0991c72017471480e7059a0b447188e3506460bb47a2416d86a238cc02e8e29037e026471c84e9039638ac1ac80e7001e0b4c1c9829721be108418d83231c5a38d406f839f02da07aa14bc1cb1c56008c03780711c620a5c71d442186a238cc169839300ba38a40df80991c7213a41ac80e709590d4602e8e29037e026471c84e906b2039c16183511b5a089c71684951c8a) (ReplayFast.packedGroup 6 0x2c71e86a1116a22cc79f42ef9c861a1417186410016089c71682db22b6092471e86a12b9a220c23682ee85d3390c34282e30076190400582271c5a01440078479036a0ba471a82db0172092406e88831c7a1a84177c8b51e7d0ba623c8705202e195c3ea879a859f390c01d82271c5a0b3c72081b505d238d41a28e3305861a141779016868b0b3c72082271c5a06d423c803b00a2003c06d91411c624c2c06495d485d311e472182271c5a003c8d98e3305a21d2a167ce430076089c716800f059e027c0d981af1c6a38acab9910a859f390c01d82e91c660b0c34282cf05df0134028800d0f3e1e6c87291fd046e38ec0fb83b9007200a2174c051001e036c8a0874b1c620b4471a831d21621df43eb877f1c5614bc71d84732b2e404a005d5d7001638f420182e883cb07940bd42e9801638f406e82c304a6089c7168051001e38e417482ef1c8a120405c82dd05b20b7c7178e311c6a01bc0fc81b3268e11bc23a8e3b1c8214bc8bf8e2a85df38e40058e3d04d6564471742e981ba390c028800f0b9217147178e4505ba43a216bc2d90bb9002e005826b1c5d002e721868904a6089c716800d001e0aec0058e2903c6026c71c82cf0f4a1fcc85b8e4109f204d2167c2c305dd026e15d84690b9256843f790cf21ca46e2005c2bb0586094c72182271c5a06c40058e3908d23c0a005c2cf04a6574c00582271c5a06c415d804d1c861a241618051222e3904adc809b08da119c7228e3b20760e4471a955b0fe1026e15d804d0e71002e1138e2d03620aec02682c31c8601c404d800b1c760ee424184051c7e051cad087ef2962439426e9115046d0b3e1138e2d0b123904167807100da55fc71d42cf844e38b42c58e3f03620aec0268e430d120b0c129840505de38e48c4879a845f121c11741e3844e38b400685890b16078a0b1c4692339024e1138e2d08d2123477d40059c7238bc15d80c908ca49f47228487091a38ec72080051d3a5522002c00d001e06d40df8e2d1c52089c0498dad23561f443e990930e82058c002423b9c66124424586a103fa120c71d8071091239042458e450d121194128824b04a607b44758f3e83db06fc0e095ca83bb4b3411d8e3f09120154024800f1c660b3c1fc84f91c524a3c0f6873b05ae02e40ee8e4285af032416d82d505ba38d47188e45037a01bc3bb42cf8192009c1d583b5077238dc71d8467059e094c969948d1c6239143438e70859f0ed471b8031077238ec791823d8d12390a11dc3fd09de38dcaa580311c76390c9668e3304ca1a2479141e5868e47c20f0ce311c660c9c71a823d1c660c9c71a81592b9a0c6c161800d001e0794122897313220d3c715817b02fa07843ba87790f621e8c11d8344852f38cc11f824104c2056416183271c6a0af411e828f05320ba4126d18b0f3d08f60ac95cd06360b0c1a391f10f8643041958e2884770b0caab85e51c85079671982611255078e71f90a11c810776719826503ba1cf43d980a902be19dc18d910083bb02ec9668e3302be559a0e5c00d001e13742728e29064a04ea0c1c25705760b0c006800f0e7643940318235251e058e18d8132825f124412b82c32b0d04a671481bd225d02568468dac81270034007809189ba04d2034c2c31c66032471e800f00b203ac43d8e39012a024c71495e1012213a4720915d00aa099c71785c9064201a411d4091abc238a41618e33019238f4007805901d621ec71c80950122024c0948e4122ba11fc02a8e2f09fa1724ad895af07c904a6af08e29058638cc0648e3d001e0164075887b1c72025409480c725a201542e48e2e82531f3c3e990470e824d64001959881d736b41618e33019238f404a800d001e0b4c16782cd1c8a38bc71885c704be42c43c287d301d638e493f92bb00d20eb426e8e37026a101c94740eb9b5a0b0c71982cf1c5e097c1698e450b8e0b3471890b10f02203c1688e3501d60496006800f0fb204d2075ce29058638cc1678e2f04be0b4c72285c7059a38c485890a70e6e1e0482382d11c6a05242d5800300c1031e00780bb019238f41618e3303c6391443d80b91c7211ec93f83b11c75026602b800f0132391402582708133026471d83fb1c6e003c063887b04e1031e7218e2f0b8e0ebc12980c71c620b3413840c7a1621df43eb93d8813338bc1298dad07f638dc01884011c7e390c006800f013239142e380a30152031c71982cd05a238c471a90b10f02429c40787370306017c0308e2d012202549479119026a07cc72084dd0afe1c142b540c79c86094c6d682c323de1ef439f40a387f638dc0188e4308fa015c248800f017221ec89480bb1dde38cc455805f1c5a1a142fd87370e7e1f543d18651202e38d204cc3b900ae094c72183fb1c6e36b423e800f009638cc8f78737214e028c05c9129096622ac3058e312162170c04c95da814736b472183fb1c6e003c02b804b1c6647bc39b90a70e760b0c12982df05b238d4718806f2162451c2e183231c521d3472092b31b5a02541fd8e370062094c02f873d0f66015c00784791c8a012c138800f1c86015c12984011c7e0b742ec867729fa0c6c716815d22010266365867c80bb007472084751c7210047168dad028638fc2c389328097038c0f1401d9b5a025404f80a10096003c00e82d322b9012e02a95bc803b38b46d68e33003a))) (q (ReplayFast.packedGroup 6 0x1bc16d8e35056e015416180051b5a003400781fd012655ec71c804f1c8207742e183f7048e04ec71481bd0e91013e0028dad009200340e090e7103e00ac3f5804e812700146d682610015017e0ee8e40802701a400580051b5a098416e8e4505260adc16e8e4505aa38c416d8e3500be0b0c0028dad0126004c3cd959a802701bc16180051b5a01243c387c70faa207c32a81c103720e2c7208e2b04f614bc00993d91c75024e16e8e4505aa38c40028dad058611dc71c83fb0126390a02fc0051b5a0b0c2fd85ff1c762e9471b803100be1cfc3d182932b35024e71b91ef0e7e1e8cacd4069801600146d680691c720984049406980d238f402a800f22bd024e0348e3d00aa390c00582c3000a36b400780b9090239143de957880d3015400582c305c600146d68049001e390c132868901721194034823b1c72478c72281fd091a121c1288e411c760c6c0f68071012638a41928f4d1c69024e274841f2356000c04940699c8601a41fa8e3880d3170c23280051b5a002c344800f23c6391424684871c8238ec86490cf0fde568485b857f03e638b2005ce330016390a026c2cd114900eeae48e2c8017002c2e1804d0016003c2e385c91c8a38e416991548017002c0028dad0076014c7148149114500ee368800b00aa00146d68e2f00a638a40a483211135002e0028dad04ce002c72280051b5a003c03480c71c5e1774164803b228202e471880eb05a242c471a8781214e203c39b8063024a38a494781bd064654c417540c7a42a01a2049c7d30e820f82034c04d001639140028dad001e0b2401d9141017238c407582d1216238d43c090a7101e1cdc0348e3908ee4d0a034c0051b5a018c02f8031024a38dc1fe928e80770b240028dad001e02dc232803b268638e443d8489090638f47208e3b0d06561473581bb038207e47158e351c62012e1af92a0807700146d6800d001e01a406387d1212646d4099400b800a36b4007804b05a638f405c80c908ca122c243848d1c7238ec72090c900e21f4486790930076024c9668e2f256642c40058e351c6219c4950935f06be4e12049c0051b5a097c026d2cd1c5d00ee007804b1c7a00146d684871c76122c71c90c90fa2424c8678071091a390423280c905a619cc0f1800b800a36b400792b31ffa563c71a4005801e014401d8e45001606cc0028e3305a608e433180b8800b06cc00585c3009a38e401d8e451c860144006800f000a38f42408409017238dc16e82d905be0eb47178e311c6a103412c90b11c7e1e1463d87d31c5202441f340058366002c2e1804d1c7200ec7228e4300a2003c2348689000a0b7405c8487012638ec3f783b1220d06ce005803b1c8a06cc0f1c5d71c5d06ce0268e391c86037471e846901b638cc05d80ab0152002c2e182271c5a13f415d81e30135002e0268e391c86089c71681b31c5e172400580a9015602ec06d80dd09fa38cc71e809b057611a40f1c1e31cc65522005c04d1c72390c0d98e2f0b9200ec72282271c5a0144007800b000a38cc02582d3045e38f405c8e3b08d212341d88e4107ca40c485b40059c5e013401d8e451c8601440078259059e02e424080051c790b3e7218259009a38e42e4803b1c8a089c71682d905be38c471a90b1209a405a005c04d1c72390c0d98e2f0b92002c34082391c66096455842398076391400582d3060d06ce01d8e4505ba0f8a026c03b1c8a08e4719804d01ba38f411395b71c59058eae18e28809f00a41da83b905d238da026c03b1c8a08e4719848b1c86089c7168051001e02e415b82dd05b20b7c7178e311c6a09640fc804d0b8608dc872879f202e1a24aea404d844e38b401d8e4505be38d40d982d91c6201bc11c8e331c860b747178259009a0adc16184031c7a1a2480b879f0f36439440f914708ce11ac1918e3b1c8238a41dc874c8077002c7218051001a00ec2e185c70b8a38bc71c92d31c62100c71e80c908da1a0c01c81fd00520eac1da83b91c6e39c471d403b807638f41678e3908ee390c00584091c6e0eb41f287d12126013c71780dd00a2003cac88e3302c638c412e90b082c7450416682a909420c0a027c16311ce0b3c71c8477001600ec71e84091c6e0eb41f287d3009e089c71692d31c620b1417795cd0ea20b0c9668e3285df002c9d24163859e38e423b800b007638f42048e37075a0f94867804f0c82089c716800d001e17749b586d11c522164aa89083036238cc7188e350586569a01dc03b1c7e0b3c71c8e4323c638cc34180c9044e38b42058e3702c6159c8678e410fde145c174403b85de239c1678e391c861a0c0648477009e089c7168ea70fde1fcc86783e507d20ec42708e3b1c825634242803b0ea10bbe1678e391c86478c71980db0d06032423b8641044e38b400785dd226e0bbc71b840b1c7e3a9c3f790cf07ca0fa41d884e1266638ea177c2cf1c7219042ee8e43001e478c71980db226e1a0c06482271c5a058c2b390cf1c821fbc24282e9892e38ea167c2cf07ea0b3c721847d1c7a1a0c1138e2d091239042c482e91aaa10142d242e98c820b3c23e8e3d044e38b42448e410b12322c45e87231fd10b3e72182cf1f360b3c00780db226e55d471742cf801e0b3c71782e91c66036c89b42e9859e38bc0fe82271c5a0ba472082ef1c6a06cc2018e3d08da390c34282e30c82) (q (ReplayFast.packedGroup 6 0x14234847708ea38f4777801d9c8a0074720403183fa001c05480051b5a094c125800f1c660994721400f800e02a400780e3101238f472284690bb238e2004c007015207f412986d10495000601d80691c5e0004193800384a6420a000c04f1c5200146d68149009e38a40018093007601a47178327000e3bbc00180c90e7e1e8c0278e29036e38ac01d800100e238cc0028dad24ee38c478f8e42800700ec0348e2f000201c4719804f1c52001c05d80051b5a0124857802b000600c48598e370636031a000c04f1c52001c05d80a9000a36b4007806f00da025c00080091c6238ac02d835f0e6e1d548d2812080d300146d6804f1c5205240488e332aea00ec0278e29000e02a40028dad001e025403481b7037e06c47158e411c5a3bbc0648737214e03ac71c93f11c8a464c38a831b074a451c11940eb800e013c71481b11c5a3bbc0df8e41036e38acaba80ab014a00146d6800d01d638dc11e826c81d7011c1da802903ee08dc27b85c32345032600380bb000a5602034d57500d2001a04ac04f1c52001c05d80051b5a01bc03680971c6238ac9ad87828123013c7148007017600146d680df1c5a06c499b4071809e38a400380df1c5a06c4034c0bb000a36b402490868077013c7148007017600146d68e35037a00ec71980df1c5a050c0348e2f1caa409a034c03b1c6601a442c403b80d200146d6803b04ae02440fe8e2e8077001c05d80051b5a01240278e291c6a06f403890d121ca207c39b803b1c5e0c8c11a403b80d2013c7148e35037a00146d68049000e02ec038881f0e6e00ec71b80950056031e0fe8007015202940028dad001a09442e1802929660ed471d8e392196390a04ac04f1c5238d40de80051b5a012400380bb00e2431201dc0051b5a00c401d407180d238d40278e29000e02940028dad001a01bc0388001001238c471d81ff2a8238dc048803b0e6e1d540a485aa8123001c05480051b5a094c12b82491c5d00ee00380bb000a36b4006800f0122016c777803a80d338d40348e2f012a031c71b800d00de38c410080711c76001c0529540818f025400480010636013c71481bd000e02ec0028dad018e38cc06f8e2d02864b3c88240c7812a01b471580090636013c71481bd000e00146d6800d001e031c7778e2d02860484879875d02fa1f0c0f240c78636013c71480051b5a031c3aa81490241031e0028dad0e6e098404840958636013c71481bd000e02ec0028dad0092207c8688773217602540278e29037a001c05d80051b5a0124006800f1c7a3bbc0718e2d1c66444c22e8e2b2b5a438204ac04f1c5206f40028dad063602548618e32812b001c0028dad009e38a418d80df259a38b412287ec80d3013c115832c809f031c006800f00271b4c099400b8a12143c6354007801a003c0038e39012a002c2448e41037e38a409a8095000e38e400584891c8206fc0278e28801702540028dad001e01a471481bf03623904716811d000e38e40028dad002638bc04a80691c5206f471a800f00ae4a14718800b0e6e429c8e8406980d2031e006800f0269002e0028dad0016004c71782570586018a034c0c71c6a025403480071c72015c0028dad0016004c7178257001e013c71481bf1c8240ec0ca404f809e38f403480071c72004c717800b000a36b427a84f91c7e39042c281830fde1072063c095000e38e40de81c102c502560638e3100d2001c71c80570016004c71782bb000a36b412b82c30092003c04a90d100e238ec24180b905b2391406485c3212903260098e2f1782239a063c0690016004c71782bb000a36b4161804900de434404ac0051b5a002c0098e2f04ae013c71e873b012238dc0038e3907fa060a048c03107c1013e03480071c72015c00580131c5e0aec0028dad05860124007847d0122390c05c82d91c6201bc04a90d10e76013a04ac091000e38e402b847d001e02e416f8e35038206e472095831c55024e0d88e2c812339140038e390016004c71780051b5a095c16184010306390c3cf856280d3001c71c80570016004c71782bb000a36b412b82c3001e1194034809102524a3c71a92851c62024c71e80951c8a0fec71b803100b61cdc72190a70b8e42c2049c0931c82002c0098e2f05760b0c0028dad04ae01a404881291c6a001c71c805708da40ec72240958126390400580131c5e0aec16180051b5a095c0348091025238d40038e3900ae40ea049c00b002638bc15d82c3000a36b412b8069012204a471a80071c72015c007846b08f211c471e8e451c760b7c85e4091800e38e40488e4108d60e32048c0071c7213bc1c680051b5a027c0038e390016004c71784671c7604bcaa54069800e38e402b80051b5a002c0098e2f04ae00340078133026a0c6c27c8e4108d611e42388e3d1c8a38ec72190bd05b238c48a390a70e6e013e8f795e6800f0034007804f013e01a40488006809f004c7178e9d00160aec0028dad04ae0b0c9a1400780d2014c027846f000e38ea027c00b002638bc15d80051b5a095c1618e9d0695001e0278e3d001e42f400580131c5e0aec0028dad04ae0b0c74d8e451c860b642e48e3121621e1485387d30e6e0f9c003876080d3002c0098e2f000a0252027c00b002638bc15d80051b5a095c16184691d3a4d0a009c06905ba391400580131c7a1a1c23682d51c62) (ReplayFast.packedGroup 6 0x15ae30f8efc8ad3072488c45678a922d2a24bc023092d11be2378dc6812b18f404a4563855a41d228cc299293d001607180048a2f15247fb44fd8c6a395a27cc62b2a5913d602a93e289df152c29844578c5a170206bc0d708ad09f6313827c89cf1af435b44c586f653a225ac62b292d12c630c8896895b189430244498a82112224cc6b91409125e00b94a6892b150ca014489802e463a241c54d295111fe31594dc88fb153465844798e36186a239c57b284911c6306861109164ee2236c111022a01149cb446b85765672233c2d90c164822232c4a10cc60fd4984445d8aa618e4251905e83131c8c0c4435b86b643da210c99303b628b220fc53f077e143ca16441d915614c220dc5af0472177ca0680ea87ef157ca83419d8ab614dc0ce928c87d70bcc31e933487cf1a7c34e885907f617721f1c6331e810f8625983b1882e468c20a43af870242221d6c61520e10e7e35e921c8727154c8c243918a86213a072c6bd01c90e3e07d92de871b4e5c5d2853086b30584a6c4351877e12e407d9312869f0c5c08a434b90461fdc2dc86ed25dd09ee13d901106c10d162dc87ab052d0ca61948d7b0c923602194c6450c8e35e2192cd7f1b0e190c6c243238a9a18e421383c908c10c561359532860718644fe42ef8b6619242e942ed88561bd430842eb8af22eaa174c37500ea151c80e82a685b712bc29442cf8c523fca165c3cf1ff50b162158f34858733dc28989c0857f184430682d90cf90af6429868a85733d6435342b781be07ca14bc30d06d60c52085c54102150a4e1bd8171118d09ee16d825084db07341d3425791da2082126c11f1b2d091e3179334848b1b94187885e847b15dc914423b8c4e208c3d393ef0b7108e6281805e846f0d042f7833712cd08d625885ac84671a543488700845b13ccaae40f981f203f4511422b88563cd426c422793de0db450942018d7a4912061ce1b0876386203cce4f1dd100b6061802d00f243220fbc0190046044a0f6c0a918850796221843f1fa5078e372822c83c319148b941dd808600fc0d4409184ea02420e5c8650d5616da0e0c72324a106fe2ba8baa836718bc7c64195804e0a3c14a82d926d9060e2e284ea82db143c3f341638046005c112413b905616e2098c6350e46406a097c72324b104a631594bc824f186497341258e360bd4334411d8cc246ea075c3bf267903962a280fb243902ee9b180bb0a26145467740d39efa3dfa064c485254502ee9b180bb1a55031e251903481774d8c2888cf48147028c4e489b30a0626fa051c0a327ce26a2051c50f27fd02864cd899d0a1e269204fc09f1d9205246f7409f82b205146ed409d9b1a363c91240999bb2375204bc3bd200d02562a694fe81270dd431480750a8e5132048c61717c501c6316828d14a501be13a830f070e0db41a9406d8a0a017a034c6d127e62f2a02fc4b9077e150c262405d88124154353405b83aa15f2027c0170206034a025c631050a1842024d31d078e00a4146803b8856472a018ca5f0a8a1504680402b8dee1bd422c914d08c1007631e94808023188c32185b30f1d003e748814d02be370a006c2df254d00264ae8999070e25ca003c6f71999001616986970609000e33a867d090e1842000c0030636003c717885900060c6c0078e2f000238cc15f82b9268a3912001c00f1c5e013c71480051b5a000c71681430002001c05d800d001238cc15c82bd1c6238d472182012ace007439b918d1c5500260078e2f00024b340048e31058a175c7224009802238d40078e2f0012013c71480051b5a000c7168143000e02ec0068201003a38ac8b0802b04d20aa4a9a4011800e038c71e800f1c5e00240278e29000a36b40018e2d02860004050809d01760b2c3da8e4500b61cdc008900c803b4aac93a854f2add003e00082bb058e0b047198e351c62003c0258e2a801f013c7148007001200146d680031c5a050c05d81308013001409340038002001c06f8e3305760af47178e35001e0024001400f8002001c06f8e33057a38d415c8e31057e391415d8e2f014202740278e29000a36b40078e39003a1cdcae284dd039613a471f82ed1c81007600380051b5a013c71480bb02d9003e00082bd1c6a0ae471882bf1c8a0aec7178327203100060278e29000e02ec0028dad0002027c00e800f00be3bba00ec0691c6600146d68257006238ba007c001000a01a400380e5003a38ec716803b1c72013c71480a91b5a003c71780990962028c02e8e44803b013c714800508e611c400e400f809e38a40028dad028601a4719800f000200ec71c8007017607f49448e431c8a0934024403180620002034c001013e013c7148007017600146d680e31c7a017e02f95bc801f000404f804f1c52001c05d80ab015200146d6831b001e38bc03480df1c5a050c194878280d3000418d800f1c5e01a42358e41007638e404f804f1c52001c05d80051b5a38cc12b95a50f0613bc9474069809e38a400380051b5a38f477780e31c5a21bc719405f807638e40028dad08d611b47208e450bb20772007c03b1c72001c0028dad0062003c134824500d238b4777846b00bd01a60028dad052e0782024c0070176158a007c007015200ec71c8e43006207f402780051b5a092c0078e330bb2391423686852a6238f494784b3126d00ee0278e29000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236600f9540801b007c006470d803e1c3246bc01f1ff1235600f956491a7007ca9c48d1803e3ca2467c01f2a01131600f84c4820b007c08248cb803e52ca45dc01f293122e600f9482893b007c24e48b7803e44a245ac01f262922ce00f913a9163007c90b48af803e480a453c01f234d229600f903a9147007c81e48a1803e40aa05cc01f0171127e00f849e8053007c014489f87323a1244ec55506f6387c0e082f291370a1417648978972141487d48898ae648a2442c65d0365220e1bf925090fb17ac43bc39118150f6e078831886bf4a44215835f235d012600f804907b64c72172c01f05ca00a243ac37b246d21c600f941290df15348ca48678a5e1832430c07b0f3d214e08f8d98909f15cc38e85a6909718c4380482b8c6a40d240fc1c3032207aa40bc3c720f9205600f81092929204e39188fc901f03bc09a40c3818636ea404cddd02b23b2a3ffc149028a37c205ec2c901791fce35692de8fdb12e41cf47eba89216fa3ecc63523851a4625c84ec8b23043478044e38a92070220fc54b09b10d5e457818711710a9e2e48ea4815f022c0d040ad8a861f9a052c3bd272d015e312841e80ab15143ec40538c4a16bca8b40518e4602c200fc0530ffe007c05780a500aa01448144053803e02bc052805500a222c41838df4803f014c472805500ae177432d88e90d9223c405780ad00a2007c3ff82a7116209c410786d1042e1a5c34886950522112c465941111c210449d685b1077a234c2de83871f710a9e3ff805311ca015402b85dd0cb623a42c8805104a637d4a668697043a1054470850127d902c631b94fe80a702c42e185910dae015c02a805100a651ac2f0827111c20b8c17c8357042e2dd47fd88b711aa22ec46b83bd06e2150c153879320da1fe4a2580fd11390a9e45b805700a20d5c46a8629054d014e2c8805311620d0444e40538fd6232c2c8805500a209c417c88b70fe60154029832d070a015c36982170d9a236447088f10c4e499c4108827202a21c481f86db09c6138477642a7854e0a8403a8273114e517417988e90ada234a058c59100aa014c0588385065a232c19b88b1101217843f6480980aa014c3f8c31f063a3b5a058c5c30fd6232c3f880b10ffd1c4e2a892108163014c02a832d0c82164405880af0da61c4c46c88f1284219fc42e83770c56142428288dd025e235a3ffc5910fe7548444e47f18b86164436b86b900ae0154028946b0bc209c4470869705f21a4434a8357042e2dd445b88d51176235c31483710a861fc447886e1109227c23f8c7eb0d9a232a3f6c8e1042e0ccc45d47eb8b220ce444e47858f0a3e122c8c8ef0a4e16423edc6170c861a2a3ecc5051fe916de2d785df0b6d1f5e1bb81308fab154499647cf8d764f723e6cf0506423af23e5cf7304b6381a3e3c52520b91f162a280fb1cb91f0e7f68fd70bfe3e923e0d24d27811ef634186891f81162e7b5858b200911de03a800087d311dc1f4437986f20d823dac6bb0d7a342a05dc63722ad028e05d80a289cb139427484e31f9513967e684e51fc5032e5e48c85066e2aaa05fc0bf1d82030472340bf819602fc72547b3979a326c19b8aae8f6327945048337146101e672780791ca2110c77847ab951e2a7c1c38ab88f4f0edc1e7945d08650c561358039062a4294054950a8b9f3db47b085cf1e6d07262d681c90b451e9639d82be887b1b8c411883f10924c9421e93188d0b265419f8b8c837b1b843728c5883733534699855f1ae906de0db8e0f0d0e388a0dbc6830d0a382a0d8c14b2be6048a0d7c1af036e06c40de8ef8835f1e940d781b91d851e96ab18eba8f4705240a08dcc8f433a3c0aa8dd68f3f0de414291748f3741946ad478f8a0a2ca2338c671147e1504665478b8df2487c34f80e321e91e26243951c817b02f474d4787802a13ba2c3cff11f5217fc7f745858b0e3d8c2c28be48f0b0c8477245878b0e2f923c1c1750af214ca3c0c5330df6183a3bfd4630a8a150c520477d96a62d845b2827716ad1de621886128eef1ddc3bc896f0a0a258a3bcc5070a262fca3bbc96117ce14345f84775a0061a147de47739afe361c2ef8d768ed334842888d648ecf0a7443047658a9215c429a44758782120a194c4751e0d0c96194832488df11bc43b91aa8ec31c8c2a984a90d4e117c06a875c81d7150c1df89f901d51d7622f911d08b11d6e3ad8cd70c522d4a3adc6270c4a2c923abcb5d16a618746b7474f8c4e1894582474d902e1632115c3cd04551d2635d8f888e8f2f343128bc48e831be437e86a6874b0e9416894388e7f2f5c19b8ab88e7719bc30647398416294a38ac71514251ca6101821100511c56519838714111c4605e92ec8d6f3a540f585a68d4b14544b94673a80e2e12338c53f0a8e2972335cea5027a3b2a334c6691e8e1a147b246698d121a0c7a746598d7a1afc5c04657948a1514a1546559ac2144468e442183de194421086190caa263a210c115171610844d78ea28cab04544508ea303b628a2329d36713f519465db8c8c8c9b267c30f89a28c3710846464605a022094416e945c852f13343ff829689e713cc8f385328bfb4dfc64e446d9e1211b22f9cb87278e326a2ecd0090a6d0e362a5838c872318941c843eb848e0faa2e9c32f26e5026e12c809a8b9b11d496845ab884e41822b6c61d1e55) (ReplayFast.packedGroup 6 0x334458e8cd30c9216cc5ce860304ea309a1c5c6d70d72327464a8c6f161a516c6308c7d0dc2150c31484b9287e49e41bf888301ee225c64b921d108222345ce838a91cf290401b81890ab250fc1acc6350e46372a0c4c559148200dc6ec80bb0da206241ac86d7193a31bc5148b0d28b6263c6308c7d0dc20dd43148bb686b318d40fa842b0ec106262ac8a41006e376405d851f03121ae464e8c6f14522c344c78c610dc2151407d83750c5201d4379877106b20632471c91b133e01d44a44041808200d420b455991c6290436880370ab2237c2aa85e10e4631c44c88c6318fe0cfc1df806d17121fec4418827252a327a471ca41006e18d439186d10ab217844c8833f1b962e2246fc555095e1f163918faa8ed712e44ad464f8a8628ea2acc5e1148200dc6ec80bb0da232946388a2b161e1b8431383750ab231fc2828bb71321156636885e1148200dc6ec80bb161e0dd431385450a3e06244c88c630a2603ec1df820083eb1c8c5dc8635095207d43b04483961a0e2e1b68c1a871314f429f8cb4867b2c3c1b68c1c83bf552c19e418b8c824caa0c1c5150a1226ea01bc6cd090632242418c9d006e060c2418dd90456263c28a81ef145215040ed81df18fa157c83d9263287e20641c2820f27aa1dac9ce8b0d01ee05841ba818a83bf28a428e91bf18c24f1c5c3820f161a085403a808f1cc900de0c184831bb2263c60d803718fa077c115d3c710162e1a0efc51518361b846ec86b9145215041b7833f03b62e1c480820f08962c3464b86290a9608ac6304037806e1564a0a810d287d00de8df8c610a7e14744c785150d7207bc514833f03b62e1c1078b0d0c5201d401b4183890632242418c9d09061b4ca1d88e70dc2376452086810d72263c47188df18de31f419f853d0abe12e45c3820f03062c3460d836d0f8a28a41bf927921f603dc40d888d10ca497c2c7858d0e0e18a41c5838903be193a3e2c7c520e641ea0c1c4b90abe14f49ea837701ee225c932888d0fea448c400818291cf2dac241c6d10bc232942f086d10906322a45cc3c31171120e37085e11bb21b4435c89910a2a120c63888e718fe157c19f8b89041e202c5878a2b0c4e076c1ba8b3091cf1b442f089910a2a376428e91bf18c60cfc5c4820f1016085458781ef1456023c0ed88e689071b442f089910a2a120c29e86d318fe157c19f8b8927aa0ddc07b889724be206c1c2907b257228aa6f8d40d0b79120e2f086d1191617843688483194a1b842f08dd90da21ae44c88c1d0a2a37c463f855f067e2e24107880b161e28ac1138627021537c64c885150d7214748df8c630c4a14fc19f8b89041e202c58781ef145601d40ed80378b2639942488037011d120e2f086d101a6329437085e11bb21b445208991183a31c429e8df114560cfc5c4820f24f22c3c07b88a70c4e0db410083bd077e318c2528635090537c629e86e10bc2376436886b903b60cfc07d836f1712083c5878627260e1bcc100855d0ee20efc0c58c6302c24ad26f7c5490e0137663688dd9192a17a45574227844e0dbc1ba8b009bb7009c00d82249bb317842f78ab09bab52fc1964cb38a8e32ca6e3d52b090a36fa6e2c54319f1370e26a840709b136fe2a58dbd8bb203c429b4a858c322a126ddc6ff11792d565348b5500ea33626d6c53d0a862af26ccc0a724b5295e315865b0d3927ae20392428e271c8c38944d793d617bc52b403787aa105c01b84d69b2f128425980b89b1f544c4454d8d8bae1a82678ccf119f1362e298853921ee33ba6c4c6fd29a535c61ca8397017135568c384109a67189c5db407f882a01fc8524d2d81de0c62695cab90bde3272694c6350ec122be39188af017244c43504bc1821e2f02680c07d01712ee63918635177133de40a9278933b3c3426a41898e4618d4254818905722672677c6fb0dee1a7a05dc2f901750b0e16185050a1a26d2458c55511621d62666c66307ea1772665c171209527066658d2d0a2a2702665c509283532c620c84ee98f74ff44554c4d8bc23282520ca410bc217ac3688ca0988715c405c4c0b8c4e24024cdc6e513352f9e5f38d290a1a271a5f3c5150a1226f25f1c62905d12f060838028976f12e40724ba582de03d25cdc53f0a7a32ca327c64f22492d2e1c2827306f12ca637092c894bf1b843718d7094a7325c92a8c9c948b03bc5714a41993217945b54a179ffe151452b4a07842a281682d93d513fb03c408949f9885200aa4f8c3bd01ee3c021c7c513071d26be0b8837b2572489c0ea90ea934718d489a451b8a36495a4cec7230952154c2d6499b86da280a4b1c4310c1924de042855b034d242e31a8dca896309d42584903870e40543db903f0aba0d540b0952a91fb09d40f0466f8e4a372a336c66d0cde02e2478cee11c26050c7ab48ef80ea0272433c65d0c564434433836291db208441e917288e71c7423985730d6d0d361a683188e2f154438e924322ce15cc503446d8aa2490c2b9846c85e30bc417b80b888871c5c0e3936e886f071409c40c3815602d40f5407980f205240618dbf086e110c6de48eb9c4a052477a48e9810e116a473c0751cc9007e00f93ba91cb007c50b4729803e1ca2238c01f08e11ce600f87388573007c15c48e1803e2e6a038c01f00e1032600f80c891bb007c997411d803e047246dc01f2179)) (q (ReplayFast.packedGroup 6 0x2e9432086a1094a12b470dcf0b14fe09d455944ad9c1e33442568a7c99f3003465f8e1919f12a0e3138a82953f003454f948e9c331d149ea804326f64eb41688eb499f31b245468d2a977f0c640b1955e953f17bc2fe4a8d951a2a464fa8a0e951b003436b86b90f6617bca478a8d061e2acc9628a7e951b17bc0068a8e93eb0cdc54f46af8d5e27d2507c00d151a17bc5df44ad9c160dd435c8a0f001a12b41748263152d283e0068bdd0bde2a42505ca0b0a7e283a542d041252925264a48bd90a8e28324a4c5450a86282a486c9490a8a243250bcfff142e33e2541ca85150529f60068afb0bde29f2020d14f0081383e37086e3281e297a705c00d17d617bc5494cd1801a2ffc2f78a9a94c329842a38cd098fb01d463e4dd986722642658c55d196136c66df92429b5b18f48e14d8b97a60ce44ca4d2586722a3a65fc00d118132d60e7857c994b2c3464b806f183532861ba8b0c98fb03ec0004c4196260db46104a3f8a8a150c51f4c2f86ee4eb482d81cd282130b61ba8a7e974b523c3844b898a8a4b6a5c3c72313452dae0068c4096bf2e1429f8b7e849707f412545a581861692598c0ab06092bce169827087930f2485c41ab807e010c0d54ae7925617a44c84ad78dca1b8c60f4ad381a617945224ac380aa103a006c6cd001915de2bb8530957732fc29f93af1a490a5e29f90d7224500dea768532801b00dc14b800d0da2085c55d8b8d0bca2e2255dcabb0da22b0a564c9db0c3a2532561c5e5067e26421c4c389198e150c67d4abb801a507a545ca8b19fe14fc65c4a8b8a7a4242522cf7b19fe14544d849e98432081c01447619d9a1574ab04297801a1b4414b876092b31b845f149499576151c4f4490d8a86279a46fc3190dfe13623b0c76115691ce631d87388f170cb488794bf23da029c98f47618bca2ac2250c6e315cd11c629483b0852f17c42f48ca081ab2b4c29e8ac480ff2b5c29e8ac880ab02a405b84b6801b00dc006821d00aa003405d8a8a801b00dc03f8217006e0154319807f119e455c39184af0da20bf440992e901aa197c08e826902560cb40e6800d03aa03d4991811481ab18cc012915705fa204c25787230e4202d4243848d08ba125c06a41a1a85e2e0206ac1eb0a9216a203fc0370c660154545807f01930dfc91a407f806e18cc36880551026455c39184af02020bfca4980db0e8a2a2c36984710a02115c1e295db05961904974854908ae0ef4319872302024b3417f80db01aa41bc2d492ff0aba0ddc1a794ab0a5e243457080c900fe15149bc85471291032665285e9157101fe383888b0fee01fc6d8815504ce24aa03fcadf099a09742e48ac480ab00dc5ba803700fe084c02a803700fe1b4431988cf004a005c36b82cb0da614a406494bf01de04ac14b84a1006a47640d042978966491ca3640c98dae1b4c29486d100fe00dc3198207119e009402a80170ec203242628397072a365c238806704de09ae08e86a0819318cc4678ffb2956552c5d294ab014614a43198207119e009467b80f701922ea420a828f00ce09ac307832d0cbe047402d8baa81930ef425984091ebe5324064809922d625544c4898d0a7a0a5a250c3b1082a02aca3a95db09411d8601b863300fe233c01282cb092e0152250cf250116001a02ac07f006e084c36c803700fe085c36980370c6601fc46782cb002e023c42281150dae14a40f78a3728fe194ca9786e115c605847fd83bd09422e0402a862915d9015635c88650ff2080402a80fb12b1128619f8b5e8457316c3148b0680ff00dc5ba8a8b006e08ac22b83c511761b5c01b86d1151608ac3698529041a115c45a821d0442237c16581ef011e01fc520890c80ff2a2c01b822b043a1b5c36886d30a521d84250878b27aa01fa3c5ca8b006e08ac3688633041a0f6c19644a183de12823b0ca8b006e08ac110821d0dae1b440f78633041a0f6c369852908ae22d419684a100fe0e5c238805d214a1bdc6cc8f0888e30ec420a80ab085e11c203fd4ab2102552c03f44a1806e18cc368822b151608341ed832d0dae1b4c294821d08ae0b2c3b08491094212cc2048d71013252aca5d90670f4e37d4320893b12662e5c49843dba5a65234307422b806e2a2c319820d1476009445d8037151618cc1068a3b043a08ac1bb83db20b50b3614882cd284508ae5458037043a314c11086d70596023c36881ef0da614a4319820d1476009446f890d14821e2c11594bb21021a84aed807e845707bc196822b062a02623c5cffb094222a4204878a948352fc522490d88fa24342f4891c8f17314c0f780990f1608aa51dc8b50b81267e01284968ec31d841c4853d0a7e25262f48aba8ec31d846d685430bd2331a473c24b291a2bca46fc0d30bd2237c3b08515125d237e28794268f1752b483c8d8a8ec333ec2f48ac28ab330b42848c2e8017002ca14447d86822792115c6331ff60ef4106821d065a4b4ca4693ad28ba1e2c11389930632195c4c4893f0c3a03dc100418b88fa15f201bc6cd006d06265dc863503161d8201bc1890ab208ac01b455983121b4401b880b0bc20e2e4c8833f171100de0c480371bb21b4452085510e4612bc3ea85230392030c47084af0faa455c35081ed1cb5062652080370e46376436880bb0ab206242aa88df11ce0e2a48dc65f023a15d446e4897a5f2) (q (ReplayFast.packedGroup 6 0x32845144949801a25242f093fa929300346ec8bce9223524c9f441df8c6a12948df8557079a077c500449780d2003424b85e91a4a2b9a486cc2d13c923e682d817902251ad65158375161d125e5588337179d032e08d831880d3032c034880b197d08de1b68c1880d31b24065800d046e18cc03486b5246901a611b8ffb078a032c5ad8069001a1c4c24b88a1066610765c98b9f0a862e5211bc0690196003420e8cbf06b208dc3d848af98f2150c63447b18f62266211bc0e5197e003415180cb083a039465f8359095e53c400680cb00d21c8c257823711ba15743d88009207e222c3dc87b397fe25723d8c3390f532f1c2a18bc48f2b33642a18d0c8edb150c630441d883a0034034871301960bcc2b6441d883a039406584a50dae1b3c294873f07820fc4207473f840a33da382cbf70a7a2fb220ec00d00d21b5c20e44ad999e37b42fe873f0e0a12b4389cbcb0a7e14f45ec46d9992614f463c441da6d214f45bc4077883a1772034c6c9019601a42aa8723001a01dc31987010d6b0dfc46044ad895a40fa124c3bf09cd01de00680cb00d232fc07283590d9e12bca788723054608dc46e855d00ee17bc19c897306da24fa03bcc5325f21ae443287f9049201dc54f42498bfa002419c8bc9178a01b45e342378cc60fd435a40e5801a08dca7140698d921b6406580e5049201a43198ffb119e0f1424b44ad994a06243898dec80d3032c179800d00d215b42f7406981960bcc00684ad0d9e032c1798c5304924be435c88810ffa21e43db9015197e0394006820519ee0fc403486410e1237b42fe873fa8f21c4c5e4912317951c4e1c38a8300da305a034c2f318a61ae435a80690922449c2b6855f179112b62b68bd681cb1b2406582f316d60dfc0728ffb078a22ea072c00d095a039235ac6a110b21772124c0cb16b61b24179800d0ada09242f7cbbd06da2bda2b6c339131a264c4cc8973127e3bac4c4424985e6314c252800d0d7215b443f8795049111961e083f1082109262b68635179a2ef45e88af704ea049c47c864108321a8497e82e316790396072873f066e27d45548ab3155a3bac53f40e598a6003435c8cd114fa283c705856d258a0db443286b50db243ea065c0cb0a7603942328249095e1c8c38985230faa53c40e481eb018622bc0338a908493032c65f853b08ca092451345d5941615042a38bda89af135c52885431485135e2a2854719791196065800d07cf0f9c19c89130a8a26221f3ca090a8a2f1a174cb8917d2150450640e5819614ec65f80e516ea092417487d519f2383a174cb4d0bde0ba42a0853f13cd0ba65a685ef09ae151c55e42498c6a12941e684630e5a104420f810f010e17543d440e5819600341248b5b01c90926065800d0dae1ec43d985450bde2aa20d2c5450a8628e2072c949066e2432065ccbf01ca085c364800d0dae1ec439f80cb185a0dd491140cb81ca32fc319820d14761b24006824901960ddc87580f127a9032e12486b901ca2dd45ad8ffb077a1b6465f8217001a1b5c36780cb0dc2069444587b10d920f9c3208709174a098c174424981ca092465f41a58fee21247fa81a485d31b8435c948f1bda0cdca4282e917890f9e00680e50d9e11945ad8ffb078a10cc364863310260f9c2be86af8dee14c2124c217001a1b5c36780cb1ff618cc1068a3b16ea02cc3a2824922ae1abc320876d06321d042488409172e37d4556476d8dae03bc443852903de37d404c892a8d5f18cc2ee93550d41039636480e4874f0ce450440e5874e32fc006876d01ca1abc1d38cbf001a1ae451689ef141228cc37188790f6e01bc1518a1281cb0e9c65f800d0eda0e9c65f800d054603920c4ca8d160d039662980e5095e003435c81890672266419c86b9060621e43db8bfe83130c0c43f879510f220f45de8bcd17a22bdc2d8827503124b945e2864100ea4bec350476d8546089a2c9c91112bd03961d38cbf001a0a8c11380e485470ddc9ea826d20b603c43328243177621c2072cc5301ca1b6400686b9060621e43db883d05460ce44c9893f15f62662151c303177a2f2c5e68bd115ee16c413a86030c821a84248859312b903961d38cbf001a0bd41368227001a32fc1d382f504da314c17186b90606039443c887f0f6e1e543b68a9f05460ce45ffc993127e2bee037897285470c0c5e682a315ed1db635c8c53060621fc3ca85fd1bda002419c82a3977a2f442d882750eda0a8c20c807514022f122b6c56d15f6186457e456d8c3a189c5ff40e5801a0bd41368c530db21ae4181856d153e039419c8989131a264c49f8eeb12e503965de8bc712ba2f4457b92c50d6a039254fcc2517ae2c5c96b8caa8adb1ae400682f504da314c181887f0f2a0b8c6f6800906722ef42b68bd084db0ddc225826d20b52a3660a806f18e52a0e609806f18c9112e1bb920906c10c0e181844b192d12b654f8d2a874f003436b87b10d9212b465f800d151a383c541837727aa416c087937b0d9e45949d68c2f199a07341d3805b0cca31ec2774a83844e2a0a707c4af0a461f5492186a1225a2a462ea8414950734ac5488e0f001a1b5c35c87b30bde2a0c43c87b71c362a3a67cc1ed20dd2a36695800d197e386454644ad997e12b41bb8bbe895b33e411386c9152234ac707800d0dae1ae43d985ef1506212443c888b0f6e) (ReplayFast.packedGroup 6 0x26225d2ce8d119600725cfc33729c12e6e5548e5d15552e5e65b853f19f92e265838c7518e2024460a4b6b927e0cfc5764b49982a09d45834b338e46244428f84af288a2c5e0e481ea92171c6c4854b11960a0db46094439a63210e43ed40af827249ec5d180a7038a02ba57fc1392aba2e8c0e28dbb0631214603486db10d62144460821717a2208c8fb8bcc90a301a436d886b11820ce44c98851042e4fe2325c5b30c96548a57ec3a712252bbe75b8c889387270c422484d8d7e213211dc371047507ee30b81fa8b6f187c2db48758a9e21d22d5c54d0b5515a607085688f6b1ae43da4ae98c3e4b723dfc6e325c9072e35d81ca8bd31b843df42c58a9a0b1209dc627027505b629e816c8b0305248f441bb837616020cec6fd0339049e3718126805b10ec016404f86fe013a164c2c91d3507ee2f481fa952318b481744498c521122541c37115ed194630d86191d6e1942538ca0903b62f2a526c72315dd1ea6583836d1829036636780d900d2083c52687a894bf268c2868a20949b083c17980d90da228ce50e83391443244c1ba893e943b28241ba8af693472c241ba8a2492d73234639926519011ea646e87a92042085c24148dd96220db460f489d960e0dd45114851904647da415ca2106ea2c123ebca3306ea2c5a3d8cb1106ea28b23d4c6d70f52202ca2d47a98f520dbc9c7850d12251ea64b9850d182d1e464c9833917a1198e6df8433016a046c6e3456d931a14f44c442d7808a0f7206cc20f042e1b4406c42a38bfa189c6f64189949a4eba06cc2d7054603640c487d70d921b3c97c856d10a22274a32456d80d21b84371944714be0b0c43b8ce68313036416b82a30e4601a436786c9031212a45dc89a329e25184320866305c615b43c893770aba23741f3479180d212a4a3086db10d61e44376896b162e0ef4918882a8313314c97c885100d2518436d886b0f721ec40c487a890a301a4a3087e6831306242a1885081b30b5c15185510e46202c29184af0faa07240f580d915224fa24b5c069193a401c655485195062c122b6cc5300d22872256c7230acd0a8e151856d095a0bcc1f344ad8ada0a8c03486d70cae1b3c05185290d920e8436d8fe510d621a43dc87f7202a21442564665a8f231e22b6c6d7054615b433282f300d22ba450e46658d9e028a2b6c56d0d9229c22b6c6d729b6174436486270ad90a8e16b82a30a7625ac1798afd04da1994a78824301c92bf61bb871b0fb2289a4b5c2a30a76202c4b54a1d86061f9a151c2d7143a1b241514a1d8d9e1b2403486b918a629c428089b9143a21fc4bf882717a202949924a71860601a44bf849917ad2876280907f25f10b5e36882d694232ccc5f749f7943a29c450889f700de29e216bc2d71b15292e5a48d5b17f2358c0378c3e94372fe429e8bee91fb323c29e8c74918733f42a08a4a8eef357c29e8d1a8bab2fac29e8bf485af1b442ea82f30d920b5c03486d70d9e286c3bb88fd1bda2bf44618afe91fb01a45e886d70eee1b6c435883f17ae2ef447e8bcc9437286c19c8992943701a4a3086db10d240548108a1a94a72e244c445d585ae1754503c377140d175616b83e70ba9286e2fe8a5292ff1ae462988790f6e0ce44b2c7b31331175601085d518a60b5c03486d70fce1b3ca2d45d585ae00842ea80690dca1ab43718a1b18660e3c4bf45d580d21b5c3f386cb28b515b635c8c53109221ac034856d12ca1b6a16bc80b0da217549ea820517820fc4364826d185e090c16b4ae983de1b8c30d8da08bab175456bd3af14ab0814526c3c317824e322eac06915ae175401087e70a7625ae51383cd083e16ac08388708bab1b440108501014a17523dec53b09a51756280907f0baa1b3c4dc45d58d721ef42ea8ae917ee14544b547bd8d720ce45138ae913251dd63de877493870bcc8be4929949a295497789208be30bcc2414069997e003403485f116d6270c69289289387085c00680690bd62dac5e649b99372270a5caccd90a8e29a2428c73f07e20f044284b6b80d22dac2f593f8972717942f58c949713143c9024b6b997e085c03485f129c12cce68b8d1f166601bc61a45e19aea17846be4b0f87821cfa184cb0f09990ace1598308961f13242a184b9198516966268c98871b15bc8ef838d0b4a10ca034c069001a2f4c19c80691329159e291939720fe159c6d883c3086529667cf89cc94530ce45e949bd98de1514514478f8f1e33cc28989bc94931574277496592ca143c28a89608c9f193c29e854514b1193e67d85411491125e24b93790c9d28fe51f8b0e94cb299466a44a18dc21282532c54714c9297652e8a4d0a8233fa52ec53d0a8a297259ec6451ad52c3e65c854714992bee206827095cf46fc2ab83cd1402118caa58d5495bf2f0418c4abd8742075e0f781d681cb1774a0483fb09a501a60348cbf157a08740724abd80d2083c65f4a9f88060c542ee4a8d882a105c1f883dc94fb05dc29c4a5182ee2dc429a4a4782ee14da232c4a508c90f8e33b8270830b0bf41f1417f95be05fc0c28ef693eb4edc64441a5834a27d2521d3cd19e125964b2851317d128ee45a8ffa80db01b463f4a3981a61784a6d44758c6a129423a4a0f973637146624a0d8bc23c6a505cc710a2626424faccb3148d125e9bc8a4880d3125c0348217197d01a6034894893cf)))) (q (q (ReplayFast.packedGroup 6 0x41c2928215042e083c1028bc119561c943808cd50c7d356e6cb869c981b0604489497193be27244df89e31f5a0fda481c9710d763a6443c8d8518a2240c606497183de2bbc6a78d771a6a3674480496da7aa27f48754133891204ca4b4c5472085259e4b6896912ce09dc4b849cd901a362a2ffcfd51f4617fc7f3464d8c9a188431289cc9aab3964489415f82be3b840a48e1282bf05340af8dd69aa3184439d828e9a9b0f1c4384d4ba54209c269fce1302b23d5a695c3a103de2bbc45685fd19923d6a692c069113234064c1896f061e33fe0348009129e260c4e789dd0d764b1267ecc671cf23c4473a4cfb9ea6051476e4cf99dbe05147aa4cf599ea05640a28dd699eb3b0c0a48de899e73d0c6ce8d9f1eaa3d4c7979307013533c635d943c99cf4b844894cdd804a044c18c4cd9939e4fe44b349f9878e27e48e144b58c5612d43064cd79012257266ac0250a9610c42ec4cd38166029c1824cd1a96a46641b143a7874e28c2666c3a103de00247ad9543132a2bbc13b89908d0f3d0c7ae86871ea933267a186891ea9331677281451eb532fe2df9267077e337265cc4311b7d135e5b084d713bd32de6a48d651a42140c6444cb39092222c92a90d91aba157c6a04cab8b5600a2652c6471aa5328694090432712499c1df8d0e8bcb0c9434645e18bc217942f58d6a993f19b42ee4a3f851e000a26bcce91a3a29dc6b983511a89127e6a48ced1aee34841a88a7a80f31ffc03c9052834b069451f849704ee135a1fac0b9093e0fd420a4c8f84de0ec2644cd8519da348424a8d768483090488749cb878222dc207954b07da340422d49c78852472a4e2c9c9138e272c9fa89c499031aec35e8d08967b190c59e4c7b881609c2635c5d70cda31960338270989f313c2994c0f87e231841dd840f00ce303a630c2710bb6104a62ac0670cda2a7a5ecc9d71a2614446ab4b9f8ed2278a32ac65513bd0b3e5cf92910f6a0b3c53d8d7f13c635dc6908bd919d92e7e9488b9e859f1b845338b7b04ee0b3a5cfcce91ae635ec5cf8d1c94cf337c0498a6c859f353c5338cd7059e222a59aca7b166a33b41ba88ee989b0efc68e4b51948a277a4ecc6f70dea1cb4206840b08c526ee4ec89bb24be26b2591c3c1116e1042546c4b715192c7659186230c42187c58e4b2396462d443148cd4964718943138b22988b188c3138d72987f0fc436a4c0f885212da4c0cb611b0231546b08c0f1a3a3bac6c34921924227844b68f3d130130f631186271399309e7cb82551f7d2fd61048cf697bb309c5ee8cd3163a3bac66c48ad96a222b46a64b4597ea30f46a58b4526023542456cc011aea34246b68eeb1889220e6d9825b02fd19ae8c0831883370bcca8f819b1105053e03a94a0828719ac0a781431d250d5e1ab88ac986b18ac35348eb9c4a056447591ed1ed130ce92f89be827b04f46ee4c319ed2051477a4c2f8ffe30bc454c8a91bf217147014c2f8ffe05640a48ec50b923afa15dc2bb236130b69bd860e93b71af45f140038006183a497c931125e24cc92f893a85b30b6414748a98b8e37aa228c45111510986130825504b63832130cdfd04c23de2404c80906420c7477048099da63e023ffc7ff1011252e4ed86231295307e012801b02251c4671287111d151f2e3e58c1f04ba30b23e5c26704b61f2c7ce85ff1f211f063e091f6985b37cc6fd4c1f9c42381c2ff8e26980b20fc9e042bd8c8a0af25ffc77520163efc343900097e333d408f8bf0965b30c413a8b2c966b278c6b281db14f50ea613a8b3480b7075402d80b707512fe618c8043206d2fde4e98c05023e34e25f7cd070a0634c25f5cbed0a062fac69c4bed9a1e09dc68d4beb84ee350a5f4cd5b1a7e345c92f8d8297b303ec5dec5df173f16bc0754b97895e1c8c3ac81c923a92c6e62e850d130d2a0e411883f264a47749e040a5814a0edc29b4a5b8dda3b3444a8419290d15de2bb9395084e05bc0144a53a62e3a3400e81ff29922362505cc5f077e31b24bfc5090fcd230e52985150a2631b2460ca8316cd214629e8bca909f230c29e854514b51fa65cb85430a7a33223dbd267193d1ece435886d1046072a3c8c549109d1d2628288768c3b1534380451b8c76233a1f0c7e707c2316c29f8c6c87c31ae4424816d0a86317a1c6c54316350cce05583e0846f08dc58540d998ba0e4463540a5a94a54aa034c79100d2257403488510a262f1c05288510a2a1434034850117922f2c28d91bf07860e32052c8510a2601a42808bc70f1a2302034c0d9067202945ec893f1312244c510861d0a8a01a436b885128b623045de86cb12fd01a606c8339122602944c4854517b228840349281131d036619c80a517b2214403486d7127e516c30e86cb133223045cf837f01b2282c10b898f23ee208480a87b7107a2e743d940a5814a230410b8b9e814b0ce45ec8069131e0c0c05287490a361b2c1de8999264a208419b8333202a1edc41e892b12aa1ecc06c8377173a26423a4cbd90672214428088c10f1a297c48987490a8e41fc4c3474980d24a02052cbd9067224fc428850100d22634284898b237e261c29f87e912aa1e3451080a50e912f66460820f173d01462a4805090a32f64428895c97b71294a0c485197b221441a08a8e97b321445cf4bbd86ee08349ea88c7044227f207cceb901f2) (q (ReplayFast.packedGroup 6 0xdd4518445b83de03dc618845b12922fc222dc1ef013213fc1ff84030d4230d432084670056116a1f9c215022627f410782170a020fcc137840d0d4230d432089d908b7116c64d8c9d1292217222dca370f6a116c37787d70d6a20ac38485af11162234411886d0b7a517c2edc3bf18ed116e22d8caf0eb62ca222dc94910ba2c9c96c43f381660f8c0f787ff04e6085c3da820f129232bc37083f308021a5c2528c2f14ce2d5a1f9c5290c56083c167869d0dee1e0a167c4670a7109ae367865b0a5202641378a9f0d4105ce0998217059a085410781ef0742089c0b982cf001233641748bf9137615741f9806704de0c5422d826b19ae028c46184ff1392100c5d9426b881a09aa22dc3a10bb6116c0518cd687e70b34107821702660e841138173059e002466c89bb0aba085417481ef0e561da406583f301460ccc0438ce687e7032c10a821707e526ee3da848f0ba2189c461803121b2278a3b4c72b059a083c10b8215059e2fe409982e90c5605cc10280b3016a0a3c1f1845b07621a5c307445b863227f422d472b859a083c10b8215059e2fe4174800902e604cc28085290bb6032c247855d07e70c641f98112891f265c4a48a0c87e70fcc13883e305ba33bc29943f385ea0bf44708d97023a0fcc2478411084a45c22edc5db157a27f418c45db8af214a2167c173041e089c1d08133042e0b343da821503de35cc61f82bb00ce09bc18a8bf9198a0b3c53880a30ba228e40188bd90ed20c64965811301e2116c2ed86a10c8204743848d6f1406222a2edc403094a13fc3ad93ce88b715e455e42cf874204cc0f782cd041e085c0b98d73042a0aec1378bf900ce1cb4294840d08161a8467c83190226307c07885db023a01a422d84f1256e0b3a22dc487059f116c16745db8a5213c455e42cf99fa0e9a15dcbf919e905ce0998217041e0814166817305d2515c1479023254202cc5d48c5504e105ce10782270742085c0f782cd1b022fe4367809901460c545388809178e282457b8bc90bfa214c6994133842a085c1078205059a04cc9ea896d19a203dc08980b3016a05cc5b8909f19a609b41b18365070a09cc15d827b1b0e19f4167872b0bb62d446b289bb15a63dc24ddc1ef1332191c13b8aef1ed9176e0f789c50bb627344dd8cd9129234024e6c4ff08062ffc4a489de8e571404205872b144235ea167c1ef18220b3c27f8403139a034c5ec87690caa191c13b8aef0cd23db2069c51301a6536c28a8a4504ee340a4e6c1ef18622ffc4e68cac859f07bc280840d059e25245468aef195a2fec7b34a8d8cd232b2167c1ef059e1b6c6b6886b104635ac50b8aef13ce11566d087e6857704cc10a82cd27aa044c4b6817306c60e1410780b304da334c84f80b5014e03dc6688725042e07bc12985c30d9e14a40518c1108aa0c542ed82bb15de26542f59543136630cc4e442bb9dfe3ccc76382bb1e91176e7b48e8b181a3c9a22ac271151a31842ed919508aa1052608c0a30a5207bc04c8315186227345f8cbf1074e2fee0ed8c9097e33ccc763832117e230445fd925f17e527360f78d8b0bd62bbc7998ec706422f32099c217026633644e68a59999a29644eb8d018bbe277a52cc5eb14b12736166820f042e04cc1748cd900120e843928d810d9e028c7f2886f132a28dc2f5897085d301a40188d008267083c11383a1042e0b343da81ef026609bc18a82e9139a2fe46b98cc5187e29c42e88ad31b3f31140188bd90ed2510432a4a71901229c47ab4d73a91219942898d9e939b0e840f78501081a27346cf8cc5187e33e43be8aef27f633246b9477d844e36c4018877d0ee6280c44587090d0632b26d8c5eb0b49367e11387151bda17f4a4484d10cca189c2a280fb12052736280872d044e0e840f794b526fa2732174c315041e089c1d08217059a36045fc86cf014620241748d9d97a62f546c1c80d179904ce1d08217041e07bc1668d831b02361c09987ff09a233d26c3c0b319a60f8a6c1cbf9013136061668d7d8d9e14a26bdc2cf133235b432b84989aeb1fcc6864d6da56a2c726b5cd6b24ce193c35a92d8859f0b3c3be4d6b8c4e187c5894d6581a6275a6b1c5af13ad27364e68d619cb20e9a4e6c5fd2912195c4e64d258d762bbc6ce4bc392f626144bc925f12ed214e0f786e10dca550c6438853178532e66438bb718f1315e6418c750dc21b9462b4c75976e31d2655c5eb1b1530fe0f786e12a86367a506c7531331240e3f987e6859b08140c482cd19551c067d28fb5053a3a02268c5fd141a5222267c3a1198a37b42fe8f1b0c4e11962d78cf0859b1c0410782050a4a147423284cf081a09bc35084d104da0b3416f836089a3196c36a44cf88ca4f5426784d1040a2f04292851d0e02083c61f84110d3209c413d8243077610c413644658632083c28e85250a021c0410b820509a2133c232872d081a09bca0286a10c82041c11383a11782176465c841900d2314c97c94891132240a232c51d1746133c26885250e02083c1028bc11a4a11940ef4d25842e083c61f84110d3209c48118d2524a218ac349860e9a4b0e840f780691a4a522467a47018e0232ae102831917820f0c9cb47018632133c26885250e4a147410b820f040a32ac3808bc11ac2465413680b3016e15f421384ee9ac318fc61f8d5f88620eea655c319099e) (ReplayFast.packedGroup 6 0x1dfc251809f07fe516c18442cf8a76085c1a9809d059a0d7c3bf919513b20b3a1afc2cd07cd06de166821701960a943da8227036e01a42298fdd1092222ca2d83479fba0d7c1f992551a8229cc5db8d18836f085c0658353059a0a9411383a1036e057c18a945b074220241a88bd4836f0b3404e83a10196085c15283470f6a089c28081b706a20c5420281bd1092222c1af92c90c8217741f98b7b1a7629b45db8d1287e7351468e8bb714ed0d7e6a48d21176e29ea1a9c489026d06de113821701960b3404e8205042a0a941d083470a020d440de87b5057607640f6866b0b42167c2cb859d2066465426b81b72592127c5b241b7836e05540a482e51e123a3a1a8c3391b06362a1a3c2170afe2c742518553232a2fe4167872d04de0c544ec809f07fe0c241d18c450c461e3a184cfe51f663e047ed809b1f950b3e15d85a102bd0a9611387151bda17f4a44862728b60a84374854528f232e2150c80d18ad032e1668217042a08141d0809d0a3e2fe43678d73019606e60348675064a3f9c0a68ee6819753642a4856f01961e0c17241678bc21dca050c9dd1306277c4a7926f13c5027e251862f20690276166820f042e085405086c5013a288404f93d512da03dc4fe8b7120b60d8c1b2838504e604cc152816722921c7c315850124a214ec53e835f0c161a7c17181b905421e4c3cc87f90de61b8435684c7136906e631394fa82cf085c152820f0d8a4f5407b8385026602d460f82150d860fe413980a70166044c5108cd30cfa30f49148a3722e212dc20781b90a02059a152c6bb0d7a26aa0dcc1ef0dc21aacaa189d113c219a43b44167987a288443286f3104a1fe43cc82a511c6059c94b899082cf4e2c18489b082670b3c4a8409f8632085c1d0809d001209ec1078a21014208541668c1f13fa027c099871f0372059c2ae899921b214ec9e48a36865309d430d41b98c2a4be42a6924a82670e84004827b187e288401086c3199a09ac37987bb12c9027e10a82cd022627f404e80a10d8a085c10782050d861a0c1d0800904f633344b3809f04d6002407b8bc3061e0e8461f8a2110921bcc44587bb06a609cc16281330aba40fc4cc41338742002461f8a2103de3c2429c86fb085e1e0451f8641205a015449092c92a86332204fc2c50c99027610a820f059a0274502809d026602841668319041e081414a8c53044e0e843628215042e07bc60f8ba313fa027c8a48911010e06e467a827b04de1034a8486a1146e4be432092c92a863d0c7618e611e720a743f141b98e3e1b140f78f1b0372473c19495091d1214dc37d8cef0d4e1234a4594ce865309bc13482f529d630ba0dcc71f02cf14cc29c86fb08a2500495b409f842e08544fe86c51746307c07b820f040a0a541d081ef0cea027c6628cf500ce09bc18a82e102ce15748e781b904d7285c52e85df0c9d06e61d0809f04f607bc66286750042089c13590d9037109ee0f78d24837307bcaa181b91ea617147ae426b874207bc04f8cf5198a00841138329081a34ac67986bb21b2550a0b3c09f0cea008455e85330a72236c37b854d2a9634ac36f850106a1027e32b85fd0d760fcc0108c53044e116c3798c830f76141c508409d8266028436286d7042a085c107820503de0b34129826b068e4f544b68cd104f6044c60f89fd016a06b45b880e706c60d941fc809d0d02452438f862b14fa182c34e840d0ffe027c61785f7106e20d43b187c902ce374c2e681491bc502769ea8113013a1b7c37b88f6837334f42858d58813b02d48d48d8719a60e1436293d5183e0fe484f80f703de14042069229146e2c741a88aef13ce027464a85cf0cd232040dc90d886a328dc0f783510fae171a1a8c1ef2a86214c2e7866919d62d8c53c8d1f06a2351a429cd3d14de2d6467083511a29171e35d86e11092219444588250e12214c93385c50b8e3b440a28f3090a71aec44087fd18e208049778dfe813b2d5404e8a688faf216c13b86b48ed33684678426b863204cc05086c5042a083c10282cd13fa09ac341c71f0c56494425a88ff051e183c32f86831b2e238461a4683974614ac55e426b842a27f43628217041e081413586df0dea1bdc51f80b3189d116e1138ded0bfa3c6c42986270b5e177c6784329874207bc1f98a7084d70e843628ba303de06bc11382530a0209ac1f98cc519ea09bc18a840d080a33e41628c4f146e1bec22d8b1d15de0ca222dca37074230fc07b822703de1aec22d884911161a0c384954306533d0c7a98cf31e5e033c1944683844e22043fe86410d06183c494827318ea2cfc0498cc288b70b1458e43f3844e37b42fe86270cae05ca135c5011746307c11383a103de02cc05a8cd31b0e2af412883f9081a15741628a37163a05cc6628cf32a862bbc35d90d882e71c542fe8f1b10a616bc67885df18ad04ce36180a1842a085c10782cd0f6a04cc0b993d512da03dc08989fd16e2416c1b1836504e609ac1f9845b0ba255b446189e30dc2024c1af80a088b7265c66c89990dc2252436d886b06be288451b89410fcd0fce51083850f6a1b3c32d835f11ee28dc67782e313321b84167901f0e9e53ea167c943128e497c4a2426b82e60b3410a93d513fa0d8c1c28133041e416c1b2896d16e2334410b820503de09ac13d83f3013209bc22d80a309fe100c16786a08e57))) (q (ReplayFast.packedGroup 6 0x2be107809d04a202bc3b5882b0c9a1b140128027116a4b541de880b036e0e8414a86dd063204dc07b84c90b9e171425b840904de13044568b4517de1f0c59e8fe10d123eda260cc53125220844139015107a1304667838914b61fa2260c92110fe130462049298b7a4a542d78be917d6354a490c7c311ba410a25bc4b7082917167f28fe71dc217fc7e585c517ed132633286090012141c264487da1de1322326c025004e22d44058069074252241928fed041e32ec96a89810912177c19e864c905702bc01280270ed622d496a809d1016314c03486c30d9e522465d87b5041e0c64051898101ee17c46598c888ed706dc1dd4687999e2a2c13b8388896f01543b583e2836f0edc0db86c30d0e019c25b820f0db912de1db840f085a12da36ec1b7042e02bc31f809d0dba49a2343c41108f64af402a83e2836f02740578217041e06da32ac3b7101617743678529062a09a463041b78e4a18fc93440af8036009401382510862183430986fb0c620a3c05980b705ca15f4362801b04a20094218860d0c62184c8118027051e02dc05986fb013a02a404582e50afa1b3c1dd83bd00aa53049e983a1101631ec138954d015e2da44618655036e0574343478d963a17f43328f1b0c1216bc3f6878d0bbe31023c6c7ed01d62c42260c5df06790e464a486db0fce21ac24187a907222c42128c09d0e7e094404e83b907de1e321dcc3b90e7d12266238d7718062d4c68584891a9d080643f820114d6209c260468f8dda2d7435944818e7e06560ca89c684a31204347809d161e0942347c68f01391f260a28f568903027412884270e7d094604e825109021b143c6c54f28e214dc2468cb4899317f43328f1b0c1212e42d78df1099119f615f80b7147d17be05480ab0cf91206107809d0f921e341288641090217bc01a882b0812081410b826f0f6a12d40348c5317320a54a448cbb124217445cf887d259124861d089411f6639f414e8fa290570274128868f87761cfa2f7c09d0f9212043478414890302743e4878d04a219044948065006a12041de8409042e0c543da8b1d015e028c5b486cf124102be58e83a1015e17bc7ea8fdb1fca458c73e45ef89a220aa057c09d0f1a0e8436780af10121c4c2f78d9c92870b4c1824941874237b47ea8fdb1cfa10ec58244818902103a494c41505ba175c3b94921918606f465d8655173e2f649648277090520ae2fe87eb29111206240882a8f93027439f820f0f91241670a81591eb51f2604e880b04a21f2401385010c82085c25a806929120c6465d8b9918a61ed407b8c890be24b223e4c2510f920eec20582dd920a0b7457949058cfa2cc41f14853891a49ac33e82dd18f51f2604e880b1af90b361af899684a3083c04e873f076e202c24384190632085c07b885304a20b348a486c3158619f2166c64101461b5420782cd000a196c6074251804e182c1db84190c820e8428085290d861b743e4825125f21e642e785f111c6333c1c48b2f0fd1238e3cc88e28be317c43d488dd092a2c42471d2f918a64b2447187ed18f1238e6a18e991a6d173e35d85ce8f334be400485fd0cca18243cc8ccf0e2614f49c1479998a64bbc3fd8843278223743f646098f32321a128c6090cc24bcc128800515f5214e04e873f063203dc10b83b710161b1436788530f921a3c207487d8f5208dc1b6851112e5214e20c86410a0210c4166c7b500d2314c97c8c89291232ec38492c9059a222c60288dc8d1f1a3c3499268905712dc03384128c17182c14a47e39882120c2f589968faf17f465594888f9310c433a479997920e1c60b47939a3e28bc68d47838dc240923c0c28b138d1dce2ee800504e10aee15d87e68ed7038c1824769a4da1b6a359c06929120b322e6c865120a1732355c62b0cb6204a341cbed1a2d19a638a85450cc9193e64e8c9916f63252326cc5300d21aec192948910ca21e441290150e12361469081671f7633b225ec6bb10ca20948218cf124ce1acc9c087e7097a31c22f0cf1b09a216bc67886e10dca309225ec4bd077e394c63145cf8d7a368c5968d068b9b3464672876b1a810b366238c031ade0c3c16645c7804a10c42ec86fb1aa1167637086e51b26287c615807516050b6631791cb05b2183226bc53b232a28da24fc07514f512267758d6e859b311c9628b52813f3354438409d859a027404f93d5042a044c4b68b7108b7152447b430390b6279c415887d11390aee37092d91ae9027e04e8527041e027a152ccab19b1027e10b82a5013e027416682bb130626cc4b78923061e15142718cfe8577027404f84e300d10a9610b82cd013a027c257872307420a941a982bb00d25224181815f00ce09bc8ab95b50df62c5a181c0691fba089c1818501146231dc5db8c8485770b3404e809f054a0d4c2578723074207043158a57186a204c137865f0762167415d84d10ffd0a96166809d013e0e8428f8bf90d9e0a940348b3329121bec0af826f22ad0a9628f8215095e1c8c66e8c3502620f741378416813f0b3410b809f054a11461fc83e71366151449143f9844e265ca2d835f932a203466c42a580121b3c065c0cb036f277c4eb8ea1139d032e4b38d8b19b2376413b8998813f085c1d082cd01960a940db809f00d20e9c167c54518ed027e10b8353013a15fc16682cf02be1cb4137831507ce) (q (ReplayFast.packedGroup 6 0x1b3c37f84db042e0dfc1b48417229a0e840f780a3054239f469f8f571d5e0e7e0c3891285431c542fe82a30cd25224150800886db00b418486ff09b235f21a9cafd14610c2618b802c85c352d46b04295a96a08b4a95426d8e764a7c30841bb98a62a1435940af94e2335a016c02d037602bc121c5270da900b60168318813b0a944cb402d805a02bc25794f1013a155412181910a6615c42cb88b0848712bca788555117a15c42ba88e10172363463241bb815e00b4257809d0aaa1f12016c09d005a083c1218205052506e6618814d02ba3b2a076cec306423cba016c09d0e7e009c12180ed041e0a5403480af0a4e52241d0802d0cea0c94759802505c2028409b81411dcd03b604e8243015e009c01682e1041e01a4293948907420c9433a8ba31dce15fc0be8295014206e41368145081a10147ae8fe11fa206442cb84691e323fac07684e903750b861218069015e149ca4483a1005a19d419280270a3e083c7f38295014206e40ae866b1eb90a963d187a084db3b9c0a48e16848702bc293802d0daa027418c8103042a081405785550ade0b9205bc405080616b2016c09d005a1cfc10782a504da090c5dd80b70cf64efa152c09d005a09460db873e83d30f043178429094643fa0f3c6db10d6541466c402d813a1cfc1f880af0d86027401680692912083ca5b8319021a1b3c10b83530742079c0f485dd01420c540af41e984a253d4a7981e904860c541fa41e9a9120e84170945b0afe0c2477088090b3213945f941e7841e027401682510d9e02bc3618319042e0d4c0349489296e0eac1d085c30aaa15fc12981e7062a10342ee8641054a07a40c885970a650b361b68c22854b27744c189cf13c612c44a741e999f207a466241e78aaa09c412185d7014233d40f385a11646510a128c2690bba53d44a1402d87e20274057802d062a09bc2ee81bf18d507a667d846907ca1f4486788390fde17dcad08cc9028a3b62016c20f005a07a481184130bae09420f4c773082900b604e820f015e00b40f381e90b3e327c3368411204609461db8612805b1b0c367809d063204342808217041e0d4c01690230bae1de2016c3a10b8605f413885dd0ee64a841698411138e4e1c1db8251001200b43f182cd054a26cc2a189a485c3516c14fc3a105c2002414f899685c30e8461882e10f923b82170d4890bfa17ac514429f854a3f92016ce151fae3f3c7ef802d1d0109461d087ff0fae33d2057c09d015e1cfc10782f3036f05c42a784310a6d02be04e873f041e02bc10b809d04a2130440593e90036009401383a1052a0e7c0db8b3722921b1404585010d8604dc18c80f70be20b847d38e831dce0a7c1da83b7080e3f6421d8fe085c317c497c83a1004e0a542e78c5307de0b8421f8475077e080223ac7ed1a5e2ce469892cb1a6d10fe6298435087e1924634443f8fda330221accdb163e30a46638bdf1dd633821f7cccf071219243f442e1804a04dc0138295074231e486c855d28e22eac21681f30172238417086a1062a124467a89a707ee26a214fc3a10b9e3f247d38e831dce0a7c1da8543087e238a1dacb05053a3edc13782691c2e3e1c0a4832112bd0a7e14f8b490fd10a7e97c8c532592238c21f8cbc836f02741d08251015e13040138295073e12dc629806910164fa42e784890d1e11d41de83c10ef632ec14f83b507de10d42d781b723210a7e62983a11f4e3a0ca4d92c9053e2c5223ac09d04a202bc260806910160e841cf8027052a12dc23a83a10b9e1a3c2448c531976161c1da83ef086a16bc0db887f104e319c1df85bc8b0f314c7e48fa729360ea41df8b11259112de034880b004a1b3c1f886550bba0c5405181370a5212da1cfc09d04a202bc2608c5300d2202ca448665042e2cdc8a4871f0d8a0a8c28086c30c120c6478d84b901ee21f42f883bd073e161c20c87990c9222bc3f6458787760fb420086a10e42238437d9298873f1fa41cf44c18c56258a25bc15f0bfe277221acb571af235fc6ab8eeb18110fbe68c8d130c9234821dacc4b18b106de46e864929462d92057c0af07820944057809d096e06dc21a936d00d20e841f786c5076912de04e8251015e4db403494890d8a10d62ad842723f214c40b594cf24a507960f2853d0f3641946528776876b4db41928fd1086a1374213846f1fb10ea668c83a9186d07963c98d11243506de0578251013a0f041f883bb0d861952057c20f004e02bc1da82170c9a0fbc04e825107720fb40db858710160e8414a84b7115a2d146378bdd09261b743c68403006a3f140f28e7a896f0e8405783b5042e009c32683ef013a09441dc83ed036e161c40582950b9e4b5401284b70dba0c6409b80f70ed613043438c530d060efc588886510921bcc3fc888b0f761f0c2ef8cdb24aa33823e1ccc324ca292a341cc530f521a0c43f884317111e3620b8d8700aa21ec1f1476b8bfe3b845f485df17ed1b762028d870afa51c225bc29518a6202c1dc83a11fda1f0c25b87e910fe209c3418ca1197d161e04e880b0772094433286090ed6083c78d880b0bfa314c14a85870bbe2a2c36e45878cca17f462985870db91dae28380088b0f1fa429e8a0b0b0d1b76877878c8c9b0fc405745c59a0a34343238d08896f310446e8643067906de00d8025004e183430986fb0c620a3c059857d05c9) (ReplayFast.packedGroup 6 0x13741f28501005e25240f783a100c233d44cb406189e614a2017c1ef07423f1c7588f5b1c2a2414019802f00c2123c78b8737036a479c3aa94af1dc9027618480a1015e12bc016837f0dfe1bf48ab8b970a3e2bfc36183770d5601a4a4483a104de0272057c0af005a1b0c050837d06fe0ddc1b480e5077a034c0348c530062085c3da82e909121a3c0dd8d5d1a32144410040e5805a0dfc0f786f90d8602bc050837707420df437f8369042e1ed418480d300d2314c174868f29121224018829f10ca52d4412821501ca0536252879d21a65012072c069011e319c72c8a7325c6293a069c3770cb6515c9508d88815f00b437c86c301420ddc1d0837d06fe1bfc37e836916ea02bc0348c532912034c13d80cb0d1e0f0c1e68899195e4b24320869d0cc627aa069d1570a462e5a065c02d0dfe0c2426c40af8cb6515c52b902301c90286057802d06ee0e841bf86ff0df2032c293814d01a6059c03486750141059e0b380d3005a1be437f837f015e032c0a6852706fa0ddc37e8369042e0c5c10283e5068e05cc8b884a30b464904aae839082e7236433e4167819600b418b938c81a7032c069802d0df21bfc1bf80af029a149c1be8377042e0c5c3678352829b019c205840903d5034e52a80ae819702bc016837d06fe0ddc37f86f90dfa0da406582170d8a1b0c36f8501081614940b38c5300420f9c18b826a819700b41bb83a106fa0dfc1b4817303ce032c034867508a60c94a448da70299032e0f38173005a0ddc1d0837d06fe0da410b83ab04da0d440658c3f03de034c1d3872d1a7d034e3da85d101a6367a1a8c26d042e079c0b980af08160ed4294426d805a0ddc1bf81e7042e0d4405741e7805a0da41bb837f06fa02bc1de8173079a0f4c58e81e703de0e8437f830904da0a7c016837f06ee33640b98a5884db505409c80b319a6135433b8c7a83cf1344a448009144e17f43d983390db614545e54173842e05cc016837f04da01a4018837706fa260422983a1015e0ef40f38c3f06d21ed41b68cae84db00b4057817306ee0df437e8217042a09b41db842b07b90d460228c1f058a0f720f3c37d06fe0ddc1b487150cca19a4a44800916d203ec26687fb0ff2085c41385fd054632ac0e54173805a0df405783d3079a2c74367837f03de0ef41bb86ff06d20c5c26a8501081605cc14a88fb19b20d4444c86710bd6079a1a8c35f12e105ce28094890012289c1a840af805a0ddc1d0837d06fe1bfc37c86fd06d2085c05785270d8a1b0c36f85010a4a05cc6298021062e0f9c13d826b0e5a103413784631a5628dc341887f0de608041df8435104e1eec94b938b198631d44fb426b874209ec01081ef1b0e04e447d8ccd12ce09ac62988490de6222c3dd8c4f02c20d544bd89850e1625e21f3c7150cca18245db800885bb3c247448dbc82e702bc01686f90dbe1494280837f0a4e0df40f786c30d8a1bf410b837707421bfc1b481670e5a10342318b1d146e0c5c1028a3f016604e40b98c3f04f6219437987f90f760a7c4b38c4f02c20d544bd897d12ea25dc11c8978853f0a7c0a881451d1d0a7e74f81411d8505ce0b9800882cf0b7430790231a950286a44832506fa385c18b94b71d66055405040af853e02bc01686fd042e0ddc1d0837d06fe1bfc37c8369062e13641f283ef0e5a019c0638b1d0b3a06941f881eb0806059c21f83f882cf1ed40d2884911160fcc27f855d207e059c1f343f3a96a53621f8c7b510fe209c1f285010a3e032c1a88c9b1a460fca1f7c02d06d20ddc1bf837d042e0a7c37f831709b20f9405783a1068e0fbc1c8945b027207141f843ef805a1be437f837706fe0df410b80af053e0c5c26c836907ca0d1c6c3856f0d6d0f9e3da81a51092222c25e864e868f147c1c88d87027107ae0e481eb0b590a7e057802d0dfa085c1bb83a106fa0dfc37f8369053e01a4629802129120c2426c87b507de1cb4063877f132e212444586cf087e14041a3429f815e00b437e821706ee0e841be837f0dfe0da418b84d907de1cb406386cf053e10ec21f83f907ce1dfa21fd45b074f3abc0a083a71dc252d4789443b805a0c540338405193e08141be837f06ee1bfc2e3857510e20fd60ba853287df00b437f80af062e136410b837d06fe0ddca2883538dfe1be41b4829f0722557409c8353038a169a1c8c3a1054a11421a9c6ff054352d41168532853f516c150414d80d2522462980311092222c3848352815f0a7c016821706ee0df41bf86ff061213641c883ef0e5a0eac0f783a1062a0fd48f380af087605740a68ec2815f07bc05743f583de39641fa83a719cd0fbe1c8802d0dfe0a7c18484d9042e0ddc1d0837d06fe0da41f283ef03de028c1f843ef805a0ddc1bf8217053e0e440f783ef013210ee52c8cd887eb0e9cab643f19a7e032a1f7d4b5005a1bfc27d8532872300b437f830909b20e4429443e58bfa0a8c33485e08723140401686fd042e1bfc14f830909b20ddc1d0837d06fe0da40f783ab187e0ed4396840d08c62c7451b83911936032c27984cf0efa33e21dac02d06ee0dfc1be83ab07421bfc06584f305490e4651b83a1187e0e421d5cd7300110db63678cb286a701a4657429f861200b410b837706fa0dfc37f836d09b61b3c1d5872d03de028c14f813714820d4a1d5c02d06fa0ddc184836d042a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f5406c82051782041c1a880e51016003413d8021029609041c2802106ee1b6c4358869107e405415d8c9d047a1d4c2138a4884830ddc10281b50482112a11eca61112e2e742a38a6282971b6c0a5823c84f703642a581a527aa08145e08215020e0d44072880b001a0a8417284310da62c742ae86db10d621a4411901505d208f413d8b9514c248ac532427b8db621a4400886b104615740e585bf24ce1ac41de83bb07be13ac55d423d89324b6464e41a581ca00340d280210db621ac41f82bb06bd069606c8215040a0394405800d19aa2f040d2842b05b106962a584d9077a490c66a8b1d1e4206943f58b4c839751242dc41a583de089c0e58aef08a9036607286d1034a081406c8cf7036e0a4a06cc1a5047a039400681a524f203dc1a8827b01b20cf436d886b107e0d7e64c8c1b161a32540488c9686a7225c3ca433d834a153c1a880e5040a49e40848103001a33dc17281950aba1cd43ca87070eda171206cc00d01b20aee36d902110d6208c3db40d9840a153c93c81090206003436d886b10d2208c40085b90b7e1ac41de86d319ee0b9421881950aba0eec1ef84eb01b109ee0e58483057508f601084811639072e36d92d910d6208c6208483252e0cf20d2c0e50da209ec1a880e5001a072c1bb93d52ad2081407b80f106c6231c1c292910606069415d41cb86a2039400686db10d620fc11e835f06a6072c2a28a2a86a703940068351047a1b6c1a989bc86bf03941a8823d137a0d7c24b836d8856081416c435f81ca00341aac6db06a75454435423d844e08f21a8c6cd01c90ca624682be85d3279c42d92970d6908f600686db10d61ae424c88490dca4b6462441cb971231ca086c49115050396016810d040a01a4072821505c1043601680e500d2043400dc5550ae6532439f802700360b92086c0e5021a1404016871d0ae615243c88e9503da030c4729166821b00b4072830901ca00b4364827b044e0434194802d00d22224a3287e6821b0ca437486ad0dca0ba2072c069052204340e58481163a03940f188c304790d1e9338c70847b0ca41a386db07c221aa0e5c02d0d9201a4148810d005a072c1a88353001600b411e806886a709ec11383290cae1f9a1a8c22700d21b9c37286e9175e08f41a892d918350d462ac85050a1e30e20e5c0690522043401686cb03950d1e3728baf182a304c43b8c1a8397089c58e8a370d72072c372884910d6002c36d8329972616920e5cc1d1842305460b8c131836106c60c410d80d20a442a581cb085648f42a5810d1b79072e405802d0d9601a4148822703c6072c2808be713724e5c1de8a2706521b943e781838306322a194c6a51831078e364802c839701a41488227163a152c35c8d8b15fa252436d886b10da208c3f08a270652078c0e583bd09b236f420c8c191826112458043398aa211cc38b43298d7221ac42486e518350c26291871685d3284c4b9838f182908de60c853d18290396072823709061ea402b8b1085c315cc2a4845b05c90a8e317839285230ddc01682a305210b3601683770547219c1ce839b0cba18ac38d8d5a852309441484105842a08142c883c302090a861bb810f178218bc4fc4291946600b41508d8b05460ce45e5829117990a8e4c6898f101a1424365898a854308549ea83770a76195c51391950856041c6a6802a85231454406427b84f6188c3138c9884f72c4c30f8b0c84db48a4387886e84d74ea4649424784e600ea0f5c723095e148c2a881ea84031cac58a41e9932e2fec51841e78c6a12941e683b28377248c2a089c8836b02cc1488742830f1b844cb8c9b14622c546488c8517f60dd4605417391261c220b3cd130a8a29b20accca909562c520a6c641036504f609e8246829721ac42d89e72a1e1ad20a3c54312b5050e0a1815b028e375a0a1cde902963b0a09ec1e90e4903a61e8956a81cb31042f5848281a70f0c5e040cb988a2d8430f8b528143050c09e8dd0813b155c8ca4061859a2c52017c00500c21042016c0a1005a0df41bf86ff0df21bf404e8217005e12943ce921f05fa1d74243842b0e4100ce0198dcd02b23a7a019c15502a237a2017c02d06fe00bc1bb86ff006645c410288d90bb100ce04e80a1168600b437f8309282a1b52017c09d014200b41be837f06ee1bfc37c814d005e1b148a48167081a028401686f90dfe0dfc1be809d029a00bc8a483770d8a0c240b38401042e149c1d080cb01a609ec51b81ef0dfa44cc1b480e501d21a5c950860f02e606d40198e75030e3d420dac91d124a243c965891e81d31a7c7b783e280670e840f78e5923ce09ec51b869704d24a8430792f902e600cc0da9543030e43646dc8e4d1cee39a407484e90b0106d673080ed0b2505ce0f78e9f02662f0c1948eaa82cf1be437e80af243d0396016837f06ee0e8418480a10df20df437f809d029a00bc29386c50196452410b80d303de0a8414f40d38e2a199400485fd054603ec26483bf28de31a2017c0cb0142085c184809d005a0df41bf83770dfe1bf41b49133005e034c5cb915681a70e841f281ef01a625244cb81ef05c20a7a069cfe51d623a047ad8157073d00be016837f06ee0df41b4809d0612028410b80cb0dfa1be437f8253005e204c257851f015f4bcc030d54b2bb6122c01384b50e4100be188802f080a1034979402f8a52) (q (ReplayFast.packedGroup 6 0x32bc0518186825f017c1248021041e04ba124c021005a0c6437f834d09b24e3420583c303de21c412488fb132d09268f3812b189d08f63da887f104e326c11e8d69252e0922148c18901a509c61388cd3213a443a02fc6cb00bd08e669d8d1319be08e46ab424d9a6a342c9328d4e84933134674423d910221fc3fe88270b7a1ac42d784cb1a2507ae2e685db18cd02866568c9b1946319c6428c91083631da047cd3b1a26140c6ab405f8d9a1b0402f80a10042023c1078b99019303dc01e80d2814b0b5c4cb408f80be02842a485731e12023c60f8870811f1c742b3405f8d82083c11380a1004205640f581ef1132017c051821719360924148872d011e005c064405f8042083c5cc81590a96107c1de80a5040a085c10a824d1b860f0c18c80290dfa1d040ba805e83d7083c05080210e3a159c09741258576019c0f540a18d8208f40508217041e0a543668124852b03dc187423d8d820084107913301420bd2097d13305e902861078021042e028407b803d0d821d6c18480d28143085c10786c10d9a107c9218cd5042a102c2a58dc31e4207bc1de8021024a0a540978cad047a0282187c02101d10bd61488996849309244b742dd8322459a124c983061e0922126cc9b049a410a124c9a513ae26fc4d985af0972092216cc9df134a275c4d98bbd139d0b5e0f78b1514622f546338c8503d201d45b642bb83d6148c19940e981d232b2148cb151462319c63e8c7681a707bc44c820101a509e61de93ae849b32b411ecc9b0307177c65140a18142277c4a789a51f5a248c6d4844c82b31b943718c50829732b464d81591945032609b80a30191034e0698b14825f07bc35d8d3515de273c1268c0281d3326ca2d8ca318ce2ef463b40d39462319c0f488ee819314a46e740878c52188c6744021841e085c010405f88f22382017c3cb1781008601086c90da200b2010c14b0042017c366802f06ee08140da93d520b603c410a8029010e090404bc395040a24440698d971ae210b41f684ef08222294a0b4087805e017c102829300be00bc503405f82961b4c010805f025e5184010805f0c6a00bc0a580870e461b346e581f4810f017c01084a50c6a00bc0a5800d0dae14a40748dab0d9a244404b81ef010e19447b44097a4f2040c43883c1081e552c87f4087844e021c3f3853b109e285c04b940480bf052c369802100be00bc40584ad0296017c0648501005e08f4629880b044e4be400689b9030616bc1028cf10f7a06e6069834c819308f4017814b00be202c01084ad001a202c11392f918a6289c3f3405f82961b4c11e802f02960034064837f28c2314c97c81b900be120a0dcd2f90db61f9c4358869107e405402f8c950f2a0d4c2a18a5b1a0d017e36d886b0fee208c81092671a72336c02f8d0e819300840a5800d005e4be411e8c53044e03240dc83192ad2307c2a482dc83731c8c37e86ff0371032635c8a37019221fc52188272502499c69c897f1aa509a61af84108373204c25787210186123445e40c9946e1f9a017c205005e03249ea81b910160a820dcc02f019208549ea8251034727f4948412f9016077a064c23d005e00840a5803509020b1201ac4a5042a081418c8741243e0bf41348195023a04ac196835b01e900be10a8205047a0084315814b0da600d4017837727aa2f040978107072103066ea8362805f00d44058291005e09c4060809f820e027a060c8df08160d32017c021006a052c11e82910da6081431582f505fa09bc95080c10c1e034c34a802e8183202c18c88df069a1bfc203921f057600dc08e812b065900d60a586d301824f541bb8215004218ac00686d7062203248ab83430a52028c01a8e8b04a227f45fc81ef1e4e06e46068f6881930814315826f01920b5c8b888d9183e1834a6b865f0d2e11c2064c26f0c56032420984172a96001430640c98a520b6c39180c910264bcc60f95da8183008410282d9052208f40a5800d0dae0e3c13c82050c5617ec340825322ae0d4405780a3006a030494f90671752068c196427984de18ac0578279082502be29482db0e4602bc409438f847a008410282d90522052c00686d724f20c64899838f0c5617ec340825322ae362429480a30cc20a3c060438fa54209bc37c862b005e183a148c215040a08f4010862b02960e3c148837727aa04bc56f81070da60e46315854b04f60b942188a470cbe15f2148c38f0042408c1348215040a0a4418c86ff1b861d02148c10705210e3e18a826902960854010862b001a1b5c188838f27aa1b4c1a1c31b04a6455c29480a30666022c475871106861cf21c7c14b0da6008410282d9062a09a436b835106321d0413c835f85b6104a1a8c62b22ae14a48cd8413096a0ee460f433d823a183a174cd7106c50a761cb8dc084f3552c25a40c19f2e3a2c7d88fbf018207e414e827885b345c446c84b4857700dc887832d03a6479ca954195832a00a201bd0ad006d0a460148431235d09ee4b18028847b1b340a5c021005a01a432e862b0296204c148414b804201a4092c02d09f218ac092929e81cb10c425a402181ca1b4407286d3040a00840a58501069a034c0a58351040a008428080e5069a2f0440b8b1d1016297c00692570f7a26e44e086e119e216bc0c141a5913a14144d1414b81ca008406cc6d328c1008607286d1034a) (ReplayFast.packedGroup 6 0x26520f5c6d7008a006c55c86d7008a0d044cc41e38a1611120dccaa9066e2f1a0dacac90c2e252a0cac0a7242502de05b8ab6808b1b340224187a25a1f520b4c54719e1059e319915682b3461c82a82b4827b403c09e414b8296179c674807516c1052e66f807516ad04f649c8ad10a162b62089c9ed158201d4544410fa9ca51ea05bc0b71959041600d8f3a81d323b48fb40e58a9e05bc02740d38a7e14f458c40cb807e0aca064c0391be9011600d947b2432011205bc2e7162902860dc9396813f09d4093409d80364e92029c3bf00a5025e1be820915bd0256aa5840e81232aa45568057154d021e1068a3a806300c45438629157d017e89682352149011600d94e2807b179c5364035810e2c943108b608063188c3108a80804302644cb401b80421b4400d402d94620dbc611402183c6006e00d809f0d82006e01086d3003500ae24e9038803700c41bb80210632083c00d802d0c6a00ac9f2873f05e64db4214865f0d264bf40cb807d05d100b60188021041e006c015873f0d9a04f4179402b803600c41bb8021040a0c64107802b0a9a085482d80f110e2109c29881b50d9a307c6a681891b32533c474402b80620ddc1078215040a0c6400d82a10345008600d803106ee00b4010871b0c6a1872010c0210d9600b2010c20f0062008401582f28043083c010802b00620ddc01a8c1f03ee231c0bc88708043008401582170142017a015c0310056006c1bb802d054604142948169006a229c3c089ca806b4f54018402b803600c41bb802d00564f5460f81f70a9a10ac43782ed04da294414588d7116e0114831402b803600c41bb809d079a02dc44d8377013a043c215802a806300d404b801b006200d42ad8205042a15da01ac01b0062008401a820f24f2085c0848103040a065401e863506b21cfc03cc55b084e47e4a389299032e533c97e403d995a2c5464d8caf1946308c654929704ea49340f04035841e008401e801b0062242c01a809518ee03dc0308079195a028c58a8091018714f46484079894601e204ad279006100f6018801b041e120201ac80b006300f404b80c3012a00f41078021003600d410b81f501461ed40188187195d00d601a82c5003500d600d8095007a00b410780348187083c0658095807a00840618325041e02540648217042a1ed40a5853b195e114c1138c7702263c246de855d08321e0c0b38545147a29ca064c0950036081418b85ab15bd0256061820f0042085c04a80c90295030e107836d0035025691f801a807b006c01e871b012a1b2c06180d30a5200f438d801b0f3a111c2528667191d030e01e871b003612a4a7c80c30f3a459c47081752a6d034e01e80cb83be006a01ec20f007903261678a30816f155c26c403d8d96008410b80cb044e00f405b80a31462265c6428c2318ee1b945db40b7803608142d58bc1247d02962d78ca2807b006c38e84a30ae6222401e40a19c3a006a048c1590c461af443c883d0fda34ec61d80911a8100f6a7c80c30079017e17d814a807b07b433c84428037006c107803d040a0a4c01e82510037028401686c7014200b4369803d0142202c10b87b500360084107806124f203dc97c8c5300be32ec65b8849110221e444587fd107a153c126823919521d8444a405f8042006c050802d007a085c40592790aaa029402f89110e4612bc3ac85a3039247b4057831504de0cb438686a0815f519c1d840a5807a155400d80a1005a083c4059279040a040c0528911095e02dc05780c9062a09bc3c586a105be00da064c55504d23d7caa581bf188614c205bc9110aaa236420581bf0a623d7c62140a5807a49e407b80211016085c07440a1841e1b0436582170142008400d815900c22e6401e8c9b0d76202c65d80a303d5028601e837f23a6006c10b863f24f212bc03cc2dd29f1006e00d8079012f1b4c0164079807a006ca9f84310e7d006e01e8021012e006c03c802d041e085c93c82050e7e039407b86c7163a06f465d8061047901e601e837f00f21c6c315926880f3085c00d809700421b04050401b812e00f41bf80210aaa070400d802d041e085c93c80f70212040c102873f0d8e06fc1728431101e15c489c82bf032e064437a80a51abe02dc2ae80c90a02165403c82d8814b55542ae80a5019316b404c849113c6275c4e7856b13bd0296429827120461de200dc01b0079025e405803d814a00b4369803d06ee083c064905b042a4f544fe803d06ee083c064905b02f221c4052802d053a4f541208ad7012e00f41bb820f014a00b410b863f01a21b1c39240c9814a00b406986c7007a0ddc27182170042083c3ad80c927a9034e052802d0d8e034a097c6f7189d034e09780d3049104be069803d042e4f54010852700bd034e01e93d50042083c10b812f0eb603dc8998ad701a5029636586c1014a00f4107821527aa0ddc47c803d05221b341664291807a085410282e1014a092601082170141029636086cb15ae00f43668377041e008489993d519a20292097c6c70d8200b202fc0f701d100f602f802d013e1b4c01e409f8d8e00b201ec021041e00f410b875b0a920324097403d813e04bc1248c1f025e027c12480270042083c5cc803d01ee0a42124cdbd08663a2405a811b0a65027e02f820f042e04bc04f87b500421dfc3ad80f7037a089c18b823d0382))) (q (ReplayFast.packedGroup 6 0x25545c195030e9221aca97899b24762dcc1de922f05e504fe11d809516d6189c02b86d7001a1aec09f93af077a1b34368947f07161b847c5837112aa14345c1413f812a2dac00686d702da25545c1950310d6266c5b986cd027e51fa11dc05704761b340d086d70a8654bca2d809516d60034a3f86db10d60a7416c883f0dae516c04a8b6b0c4e00345b982e1047202842d88275077a181c0f0841909fa1a12170c823012a2dac313800d0da20e2c91c9068853b189c17087ea847702545b5862700ae1b5ca3e800d047614049d783bd07aa0ca4011823f0d9a1b440df947f0716443c83483851042405481f8b7b05e904fe74293d7070a04fa11dc00d012a2dac36d886b0476015c41184bb0c4e0a741de9069059d08ee411823b13e2241a181d241047a08e4978868485b30bcc742838505b10bd64318684859f1b441c542c3908a003496c416d8c4e0dc496c40578da619cc04a800d0dae0dbc02b88450ca615045b5862725b1015e3668673012a003436b947f0dc22dac31382c30342015c0b6952f034645f2161c00d06de1b6c4358869202a1b5ca3f82cf0dc2025435d82c304921d3ca7b42cf8ce61b5c29f952f058719cc04a800d247e03dc161833f047624fa161c6d728fe2e0c89186410da206cc4234295877a418a0e5c6d7008a006c04a800d0db621ac41182c30396003436d886b1046025414a854513de4fb4483923914590a5600686db10d6208c00d80950b6a2c1c9f6890718e60ef414a42c3955224344f28ab90dc2359a14ad31d0ac600ea0e5d0210b7e4b641de83690f620b3c18c41a598e614f464641a385ea0bca050c6db10d6208c483406d803651943a780a10346069416192810dc233c42d794690d5601b463140a1803651943a786bb0142069416186e120861e3c0e58505077e31720e5ca23160e316c9068be28347408496c836909c61ec2050c5b506064b6204ac6d3012a072c050837d0412535402184a306b61b44098809500360a840f58295001a518481081a303ea1ccc6398acf261a24d20d1c09503960a54a6a80430345072e369809500360acc04a829500360034368862528c221dc0e585af135a0d04562429581420254102c2090311028604a801b014218f41598631052a1b4c15140a1812a0824a6a86d7040a0284405810306660c1c021835e8667025400d800d06b902861028095001a028419986d303de1b5c05185292042186c7b443338dae01141be801b0da236b439284a515cd0286102809500360034159835d012a006c1028209052a028415142958c4a003436d902110d6208c36887b6840b025410494d500861b5c102880b020633dc14a8dcb060e0ad65d2869326d90a5604a800d0da6006c3688346840b17ec04a837d0412535400d8295055a1b443698204855b08241be82ad15bd0a5604a801b0566025400d82a10c4a07ac00686d10da60a8c0e586db0b5e21cc63f8c8b132220740f140958da61b441c585af012a1b5ca3e800d01761a1430f829528c2072a14ac0950dae51f405d86850c3e0e2c2d7800d056a0a540e542b5812a148c36b833328f90a5604a85230dae51f405d86850c3e16bc00686531c3a54bc2a3926710460ce4a3f86e1052a0ad467840958da219cc1c5800d06de1b6c43588230b5e1b5ca3e83730a52068402b952f06a63e3c25286f7012a0ef42dd437387160dbc36b947d06e60e3c7c78a010e361064a3f8a75031608e21c7c38b001a0dbc2d786d72a5e18940e543738716003436d886b10464a5c342436f975a19ca04ac09522f50db6a4692cd0d450b0e36b804505850d7e2528ba486bb0acc461902110ee31ca050c51d01410d6e0818ba4840b1b5c051800d03d61b6c43587f701ee55a45fc82050ea60e1419683db12d508162ae8204868f1b5c05186db10d6208c159862510ee0d1a151d00f06820a8c4c6435982821a4205ac0b3016a19fa156c557138e0f1c21482ad08c10d562a18c6c86a71a141c594610c3e0d5214ac82f11160a521a8c51701710d0e07c837312050cce1088203065322e499c40df81be2392146c37b0c5e27cc146862f078e10a487f40818ab6020448443118c5e10ac2b88575207201f43d280b8861f0ca43064307808a19ba172d1e508522fd215ec54f29920b92086c64524aa0af4086888a85eb10ac98242ed804e50c2146c28d09890ba612a882c85cf140483f42e1898608ea16ec55d14790b660a6885c831741fc291818a85af2114320920e855f12a439185530c5e10ac437845f055e00ea146c28d06c10b3e831931d094e4212025c42b0095062e215862f237e0f342779291039e062a166c8f511e61d42162c2e317c50afe933930310410aee5578341131d0ad65c1837314490ace9108aa6854714244c542a188fa244a036c6e10c4a1ae4432882500da2c1c55493ab18e101b637086250d7221943fc805300d90a769d78b80831f2094933415782ba055c0c74295a45613849a842918a2612620b4c5af02d109c637487f2847b1c8c11e426d89761082134c625087909462838bb6849b15742c24249913e4ef2001c631050a483c6da866d000509062178014847b12bc2a48faa847350745c542358ae210bc277421787ae0f1426242158dca2a92107c28d06ba03d401442058a9a3c220fdc2d1060d07de3918dee83eb0d044c9899103f6) (q (ReplayFast.packedGroup 6 0x328ca3f8ca9095e192401585490c321aec0938e990f0609d420c855d18464f0c45e8b770a6900ae2a484af0e46150c2a2952f0ca618d45dc808102021c8405a84870ae21d940158193117901f602b804b0036022463b809f0da201f407e85490c5651fc3708723190a12e435d84af0176204c8ab8b150cbe0bf431388e11ae221940e48e850ff2140439784c681fb006c611947f0dc2321465185af09721aec05d8b150c4e21e44268b8e80fb18ac391801b0a861514a978653095210ac97e807d1026040448d409f8112012c368809f0d9a015c00d8ca3195a32a432186e30b5e060c30f8c770d7651fc07e812505361efc9648b4b1629049600d85430a8a54bc329817106f63a148358395072e0d4207ec057003632a463b8997171e03f414e409f8d9a015c00d86d10306328c656861f011231dc02586bb28fe1b840cb801b0a861514a97865309460c4491440898da61b340448057009615443688ca3013e293458a81df1952006ca3f862700361e1c2ae8a3d08324d34092409f80361b4402b809f195204fc0b6409f80ae006c6568ca328fe1b8402581470339022602b804b01121b441848ca3037e006c654816d28fe1924611809f0315077e31581cb8e4612bc3ea82b9106106fe61186e50aa208d40ce862b0382455c00d82f911c206fc1c1419d994632b413c87ce82db1864a3f86bb195a191474c8cb10f05022636680570036012ca3f86d1194605b409f801b195219242d78c230aa202240c5c0bb1629022637682750c0621045c7830d011104fe02b801b195251fc02b801b030632b4651804b027e3874a97413f8096006c35d854704d204fc329888b004608fc0df8b7b070a443a0b6c057028e32b42a881c10c56006c11a816d095210ac157819d070505b600d952f0a8e194c0df88e122ad051e00d947f031654bc2a3813f0ca6008c11f81bf275e443c1de838504ae16da09fc5510a8e194c291899d0651012e02b86d1194605b40a386d300ae006c64280a318ee030c2d786bb009632a43668619027e51fa025c0a300ae321463b80c30d9a16bc02b801b19221aeca3f827d2a5e04fc313804b162904fe370813e828f1b340a3413f827e2e3a0a3c0570da205b43698146832f1f3c0e58053077a1244831952e828f006c651947f18461b9463b80c30b5e324435d85b5190a028c294855f0972051ca978197195a12940ef83bd081e0f7caa5951b10060a5431a90ff04da21220efc6e502220c345c741978d76187c16c416d8d9a1b4c00d947f03ce05b402b86d1194632440cb8c850abe09f4a978a01094a0f3420c954b0822019c0ef8ca90c3228f20efc4a5140210946b8920b051a077a13ec55f0dc2006c02b86bb0c4a212486c8819070a09f4742865284fb078c4cb41e78da61b3402b801b0da2328c0b6819703ce18643128ca9031654ba0f3c01b28fe015c6488c850abe06f42d786bb10921e0c3208649171e32a431589971846142c186912713fe124437b86a104fa0be458a41978d9a006c02b8c910a7e54bc91f85410ca614ec376947f1402079c0c58419032e32a416e853282db015c00d86d11946324435d8cad0c3e060c16782c305c246fca978493039605b2170cc910a7e1504a97865307d6227c39242cf80ae006c3688cad0c3e324435d82c305c20b3c0b642e19922150412486528587015c3688183195a187c1618c2319461b9423242d9992251fc167cc850142328a161c05700361b34648853f2a5e48fc07b8183195a062c14e8ca88307060c656429d8b62187c5c7834518450a4663b88bf1909030e0618c7684e31b84a73423b9b1e448a0e5c6e10c8e4baa050c647014104fe25c87e50fd9044625c84e681a743542db40bd8dc2191c14b40a18abe1e0a04ac0d3071a2caa048cde91cc23cbc7a980bd1eb901b61cc920a803f48a40d9803b252236640e7801e80af02540068057003607ac08882a100da0d0453f890d0c4e0244554854505210246369809500ae006c036834114fe189c088890d054202440f586e10dae01140068aab0a1a1f9c2a382b303162acc13c900680db015c08880910da6025449f862700360a840f5800d0dae0284036945b0395028649f801b0c4e2884370800d014214049d7907f077a25a458d40a1801a1b6c43588230da20282088c0570036202c93c80f70da6025400686d728b61b6c368886b104602841a08aa915562ac42d7834a814324fc49593ab13210246369805703d61b8400d8095001a1aec15186db10d621cc40e8091054202843138ff3286a2ab2050cb091616078c49f409180ae003400d82a30db621ac3fb8823012a16d4405927901ee010c810937b0da225ac01d874f0122499c1a0899080af1b5c04a800d0b6a015c09f80a1047604445b582710d960c0ca3f42718c4e068436b8653108a16d4a978b41226601d41df8d952085044678792f50222008c114423b8dae194c2a385452a5e46fc0d040a18dae04fc3298095108a015c0068b6b0c4e028411d81a128b60d0c4aa8b8301f609c4128423b812a2dac313829d0a0211b411d429d812a2dac31382c281431b5c09f865300ae025400685470a8a54bc0d082e701422daa11dc095108a1b5c35d947f0dc22194412800d24ce0b3a0b6c6cd28fd028613c80a0827f1b4c04a8b6b0c4e015c00686d7047604fc0d0945b02da) (ReplayFast.packedGroup 6 0x23e00580030a4e326a046c07522660002039c94f134a0454397808d08ee248a005c00b00af1b1ca3e400b80ae19cc36686d30d8e51fc02b807300161b44006808f012e115c5c18847168d023e02b8073011e002c31988cf0da2009400b8207001a2e0c284855f168e1d4c5788641108e0e14248945d17521a8490f828f2a7a53ba005c6c728fe015c19f8073001a1b44052856d001a029400586db10d621a440086e1067e1ae41c589891316204425c855f168e0c4c27585cb10bd029619f83d30716262c22b8b470c9208e2047c6d30d8e51fc02b808f0da20034342838b0c8e2d1c5c1408f8d8e51fc02b86d1014a0cfca0f808f131502963708057001a0cfca0f8b6b13160dc4311897e812f0f3c1e9841c811f1424006855f26ee14fc5da864713a6007c4d0407380ae000ca1f405780ae1b1c64840578da61b3403986c700ae2864319947f162a1b847fd8c85079e0f4ca9780a318ee030c314933a80e71b4c36686c7171e1afc02b86c7143232146568b1528fe188c03980bd014254bc5a780c280fb081c10c83c9005101e601f87ac80bf182ca4e40578d8e000c64d40518abe1634930922a809307f41ed403780fa29fa016c6bd0d7e2e82001c6d10005006649c809713d9000e36980490d8e04fc022800300ae0064405837f24f203dc016818f026232a46338c7728b61252016c5b5000604fc00c9279021201242aa837f0d8e011402b81c1156e00b45fa8209030500b61bf855503820424022916526f60c0403c8df50dea461c02f929d214a3c7420685a90bde4ec200cc0490d8e000c02b8019006e04f43638057027e0114001802d00a2063a016c6c700ae04fc0228fdd000616d41008757011e00b45df80431bb6061c8b2937b026202946548df52972471421987ca814b27b457281691581023e05b8301031500de024813f006e014409f837d0412000c31883db00921b1c0228057195a08145fc832d070a32bc13b8ca2806f0064024813f0d8e000c02b85b5006e2efc55b855103820c040219165008a01e46fa86f50a46017a01bc019005b0c5c09f4019809204fc36380450006015c2da93d5063253540de802d0dfa1be437f8b1502c6189c0528019195247dc411885501924e3407584a9006e07f41b64037811e00dc05983a481d732a4016877f2501032665680b70bc902962da8add0276051c0e58939012f2b441288aca8033015c00186c7027e53542da816306321bfc37e93d50092011455b8079012e00640fe8c2d0cc212bc01b409782c61bf41ed84af0dfe1be423f8037806e023e887832d038a15d445e4079860201e411283db019101e600c81fd185a37d42f790a480931b4c368816d027e012410494d501ee064c3638057012e028c047807918ce31dc05280ea80f3205431b804500f1023e02b80030d8e04fca6a80f7156e028c294837d043627f4047922d06ca4e149698c26811f015c363813f008a030c2da81bd005a023c940862518ce05043288c731a8236144628d5c82831b1c09f8045003d025e09f80490412535410d81930d8e011402b880b020e025c0a08391195247dc414881d132e32446578c8503c628c20a0c0450d7606f401681970dda05020cbc63706fa011494081970c4a319c3ec82ad27bd065e35d81971ac633c20b6c05700061b1c09e40498092015c00186c70da204f655b813b8bc6328a039c6d11945012636986c7027e011402b8049101649e407b86d1162a189c0618249037a018404740498d8e04fc02280570d76080458a8627009206f40ce40498d76015c363813f008a08040018b150c4e05040f785b506ee4f540b18043177e03dc8b2813d1d2e20640b685af19e204ec3708fdd00e6012459a41418dd2065c0dd413d840207bc35d81e9027a2c5412a86271b36067209ec6bb15b22bac0a08a89027a2b443708c0a833b265c0cbcc91195e32140f482fb0a1624020c9c6d1027e1b1c022800300ae063a0c5c6750315063e6578cad156e02ec651418b864a3f0a047c6bb19e2219435885af0ff2344c04784c6830718c4218830f057905b636889d71aae29b46bf81e31a75051e4f685e314d9050656c854113d904fe363800328f903f629e84b90abe03f2093c33b130d01b603689e48177187c05d41259572497c55540fd81fa05440a2930f24c903f625c858f20ee206c0a093e081d31b8448081510fd902ee2f68647031e215c174868c813f31c429e8c8a81132aa429e8aac80fb4f2c576407b955a2e1419d898c80db244c19d89fa80571b8410a400380ae006c01580030d8e4fac50c80891846227c657806d19521b44651807b0c922254445883f22e609cc665407b8aba489a036c2f90c6e1e7c905828500f60e5c19e400380ae006c363802b27d628640448c23000632a43688057003602246118cad06d2328c0c1864300fa51fc590827301d1000e905806d072a000c17b886081130dac5c7407d8c921bbc1b482bf24e203a2029c6ef0bbe499c3238277105a208441182c7202a2154915868b0d1a1584845404b8972157c9a787f50fee200440c951880571b1c01586cb0056015c0448c77009608f400d947f00ae32b40298ca90c8a1b440c191df08321f02029c05700361b843688ca30306014c920952e80a71aec2a1805280571b3402b801b0da2027c044804b00fa02ec4888b1518ee)))) (q (q (ReplayFast.packedGroup 6 0x442202fd1c71155012602480578002043a024c1d920aa00e418a90a5014e037402486c10d8a149c3638d99008633e402b8405028a33ec76c8ee31d9e162404d40498072429405381d90092015e000814502ba0544770909b1d5d012666286c70091013e51581db191501262908043827204dc05391c8807f00fc92e8eae807f054c0ad8dcc800f013c0248043007e21d40278049007e010c0ff828f00ae02a4059872303e6001a027c633009e1c8ca6b8056809f07fc0308457116a013c02f827f042e365c0ea94c880bf013c78a81ff00c2115c45a80470c6602b402b86f70df20af407285692515013e030845703fe013c10b92a100be1a82027c0610c6607fc93a95710106153c22b88b5008e494402782330446021c05381c7286d021e8a8811d064e3192041c69d0d421bdc06581a7038e0ada03cc00115e9018617994b680af07fc14792a1296e1984315869e809307fc114801b26f50116069922a807b140c2af853d0972448c403888b11221fdc40e920125dd00d612f85f48063050c4784021aa8a26da00cd39105a24eb2008c629052d003e1ab8714801b2a3c08f8aaa800b153c62740018da60002001c6c1008900063688001000a49e4081800d010e000a006c00f00020014363880b000622eca2d800303d6006c93c800d0d8e03dc40586db10d61fdc00882b3003207d45cd8543155100663668003036e006c3168049041a087493c8103147e02cc887906705be5172008c639060e109c22e400f8002001493c81030006021c00080050d8e202ca2d80010036001493c81030d8e1b3400188bb043a08341e48c67016e0c0407b880b116a115c33a8325052652dc0078fa10a860ea2007cfdd162a32b43118061190a1fb463b40058002006c02b821d0d8e011400280f70032004435c800d001e021c08382b3054207ac7fd86e1077a008415183a3058a059a010d4650ed201e2007c0010d8e004402b821d0032001418b8221041a008400d9465008a003435c80f713fa0acc15081eb0dc2003c04680c106ca0e141398093074601e44088b3f27ea2cea010c6c700020114008800d00ae087400c8005062e083400d818905660a840f582a30e4a151c06886150c5a07d401040118002015c00286c7006218cc043810701de03c47fd8317008a006c0fb852900220174443812e8063000402b821d003244cc363804500360c0405b80310c5a19d41928fdd03163694739808f0226052c01e40318002015c10e86c7003244cc002831704420834041877f0036087405b8301008a00d410089fd162a00c463b8c6706ca1af4139901f0dc2127c6c84083808a062439280d080f3519444e822b093231e2010c90d09421f9a00ccb5b00ad00460f78020800b001400083190dfe015c3638011069a00645cb816680330c6437f86f90dfa4f54022821d0036020c0f5800f079e01e2007c6e128b60acc113800f0032188431483411299020e5ad803080f3031c25180790b590046002800106321bfc37c86fd00ae08349ea86c7008a087400d8501017200440b382db11ce204c869905529760404320832d20de52fc2d4855d014600349bb81ea80230c6437e820d043a4f54022801b00221702018cb15037a02dc6338c770d7a2f8c51840118602140411383cf081600646fa824b07b60cac0f68c53010623ec00789d71306277458a80b7002232b200cc227005600c40078018817300140008057041a0622051cab7110628c2007c00d05421f9c2a382b2800b000418c86f90dfa015c110820d27aa1b1c022821d003607bc05c8529014602f42e083cf116a44cc00788e700ba37d43a294b9298252ec1d8832d1b2e001452088ff0f4e0a843e58a72801f44cc051852906020324007832d04c24204852400f86020c54125948d01b2003c02a877513290326051852903de0324520800d14610366113831507b6003c62981b50cae1f9c4cb40c98602028c29481ef297e0cac32b80c904c2461c57182a1146103261138ab7156a29fc01586230fcd02f60f78dc9156e00347b440b987a6237a02bc0010007006c00186c70576326a000c00100ad02b61e985c0814b15342278536811b4b4ca29836080fb082c10f80288003000410980030d8e17ca005c7191cbd000636686d3000202345b586d728fe1b84001943f001a002c052807d2a5e18a405c863329ae072c28c80ad034102e60468b6b0dae01f4a97862928fe00340058003287e0294000868525d21b440d0838b0a864fd424c83851d0a45f203ec08d00062d6ca1f400180160234001943f16d61b5c03e952f0c5251fc422800d0ca6151c24c80750dc21ae4379877102ae44cc4aa92e9022a03e400040a5a5d2518203ec08d0dae51fc001943f28fa00340058639014a02f43428723095201f45c38d291772040417e8641090e02e442e812b070a53ba05ec0a5011a000ca1f800b0dae194c4228b6b28fe1b8400686230fce151497481a0814b0234001943f0a020f6406c408d811a015a04bcaa7024e2dfa047cb6114ee2f8c674408d8da6023c052863300161c8c04b86c7119e455c25781851026023405e9323114622940e994ee817b2344a64408d96b60232052c7df0d9a0292046d52f162a194c08a872f0119029604786c7162a32b4311809718ee2864a3f86e116b654bc2a18291132d025e04792e90015) (q (ReplayFast.packedGroup 6 0x33c2b282cc80c3195c4479255244e00761c38236800b1b0400d8657000a3a3400e842300c20bc47c98a5280c3195c04283810a7605ac1758937035251cca648116800b195c042853b00360e0424d800502d60bac49b81a928e650cc0314005800a02941e08060800b4794213872902de1b140024063a9921ca2030c16f0e51017e0008657070214ec109884b0e321b0c00d865700be084410182bc80bf18c42ae805708560c3a02bc6e90dda1bac5078a8b0e2610746678389061616bc2ef856b2456222c411885f20d212fc2208c5a809f1c7c02780570cae14ec1d740578cae025431a9268809f195c1c094d080831bc41c3870911161ee41238f0a807f2e0429e8b84806f013c4c84035806a3ab41c0893701e20214191807c806b02141918035070218ec934859b299201f201acbdb0c7600d4005830700f100d65ed80350e4a397a01ac3c900fa51d4a6486c528e500b63148a148047157c9e8912280431aec01640158fe21e12007d45903f5001e003800f24921c7c0008af524921c7c008c01b00ad003e319940b004214bc296800f0da2216400894c528ae23dc03840118866121c03b400f96ea4b34010852d001e0184297863328160054a648171175622844f492a100fa52e421994c70c1e41bc3a58641046606640098001006a45f447d8957001200440208bb112a50056010852d0c66005417c821d0562492ca3e401596ea00842968633281600540118063007e00dc02f403f8c66502c0038037007d018e0ba89e90e8900de8f3817b023600da01fc457082210cc13794b8806f4a840078633006e0e0c8fd924b04664fa4137945d03e223ec0348072806f4a8400792cd01960b8c319940b00c2006ca5c84330f4e531c117906f11f600fc004859d006e01046e480ec806f25844af89db1279008e8f392cd065900565ba92cd004214b4030852f05c618cca0588f702ee22844f49393002a0904a63874b20de004c19688fb12ae025ca9d806d12b200da010c0210df21bfc011853280831e14015c25d04ce37da010c00700561a54319940b090e10cc52b92cd01a249a400784d7004619047fd8363077a032c030802113d209bc47081d702560714077812d2a960ec428080411cb200cc01840418e2a00241358f1b02fe2b846d981db02aa0a9a010c00700561a54319940b090e10cc52b92cd24d2003c01183632542032c03080210e72087445981d702560714077815900821c5444187aa8083396403640358d8a338a010c00700561a54319940b090e10cc52b92cd01a249a4007802305a6032c7fd836300c20bfc837874501b600d48fd8d2d01ea03dc196803f00421eac1358f1b00121ffc0ed809907fa099c6f2402199ea015c362954b125e01040108f171bc2097c78240419eb637a412f8f2e804300840c08daf1cfe13a473b403f8e2a33d44894035914200d4009c013026900d608c910f11f600246aa402b8c66502c003869d00561bdc2428532805710cc30783632541008e297852b0c66001c08092ff0d3a0ac42338061001e3fec1db8035004615e40e981ad014e00ac1b3951128ae4b3415c86810b6a0bfc1c1825313d209bc0be80e729de1b5436b85f9106e20d43b1875502ca00fc6e981450292377a01fc0091d7a1f3409040358562006c18b88a105fe03d427d8d988057001c319869d1ff65444297852b25fe0ac423382b902020184011802b04de1d12015c1d3035a0d9ca2b92cd0562032c3a2825329de3a1c3ff80091dca3d6c7c28fa51c2a03341609176802300ac00840319232245c492823b1229008e242800f000e01842be874b09ee13c420a400f800e0184319872324921a7408084871ff60edc219800f29b21c8c52b80010485003e2a4852f01be22f2003c4af000212cc3198b6f16ea115c204804708f6001c03085b5006200d4011820703fe0834105945d067a022c34986610d2e2eac08c800f0a5a05dc1c192fe801f2eaca92800f03ad00464968933124e24c4008893a801f1a6c00787ab1cb2279201ac3fb26c212cc2038409008e0edc23d85fb11b20af406b80410a66549437b88ff1b2e018c34d812d0daa1b5c01a8697298500d6077868119de1e2400780350cca002430487150a0e290201ace59006a00fc7ad8de910763982007c00f0119018e27f91490da901060ba80f31b2e13fc47f871f0da900c642c81fd0c0a236497b94570dee0fd427a400780d6235422b852f077a157424880610c660fec204840716ea12bc2598d97299e047419e82d505120a0414586c50da609cc46c8007008207c427d8a3701ce13740d780f501ee00c46f6866504d61c5439386650d7a09ac9e2850f19da06f40494031806202340318fe71f6e385c77392b10361018e04680910106048c3af90470fa61cf40318e111c2a22a41f44063818a018a041cdd71dba3b3c05f82c880d7115c297852b076e018405981d30af2101c5ba8083010e196c34980010dbe1b5201ac06b1b7239dc7348e6f1cda3a042e4803503f24734235408da9220234132825f1ee9023670482591bed01ae0358e111c1238546fb8e050b921d9a035c06b10761c02043c0b30c66183c34f8d890e3e0d8c94f821d00f1020e22b80470c661a5c34c860f05564164003834f041d0186319871b00c2443432e869d0d3e15ec46a40618c66502c2198e89090e) (ReplayFast.packedGroup 6 0xc400480ff008e04ca01dc71f0dbe18cc38f86a7080e170201cc21d042600ae01a8681001e01ec8a480750d8a2aaa014c1790a71009e01380231311009e00d800f1551006602b869e80271b04008400f80220004007806b0d860272007c029003e094c007825d04aa0c7400c801306023ed2009c00f04ba007c00c832104aa094c00080271bea3b6caa7801323f6000c9ea83a08027003c12e8255003e0c840138edb03a2004a013c0290032094c1804019803e0cd40308955003e003c190825504ba094c000837d0032009c18c8df52a9e3b6a00cc01f001e0c7412a825d005641547da400f803201640074019803e0cd4030895500060064700801f066a094c00080392a9e4f541d080091f0900e600180191c02007c1298001002a516494d4019801e004400f833500c2255413180390d82007c1298001006a00ec852929d20aa029c055945901ba3cb4362857d1eee04e42c48db6801f094c6fa800f007a00ac014801f066a0184129830112aa0aa4158800100320022007cdf5003e0cdc03082530002003c0138b8e801f37d4014825300021b04007402980520042026c4b90abe17a2014c01f066a00a44c786c31322178c118806b0006266438f8001006a00ec36f86c51316157c026805b13260ddc08288ff2721009e00183a128b2009a014c633006a007c19a8253000200442e9898d0d861c7c360824f043a1b144cc8ffb131601742af802929721d1409c944f0afa36da035c06100462552030c25300e500f6001801d803a008e008802322921494020801f0662004401186c117221b145c1855f0afe01c438f86591702001425c803d00c201dc32083ac8047007c1988011171a008c3608b9100d6190432281b3171501ae020801f066200443608b910d8a2e0c011803d264e2e02011c01f0662004401186c51705008e00f83310022008c3608b9080470104285801f06622e345bf8621092615fc5af86e10abe008c03583f7276a01dc5c58385070e20643548b7310923a1416b40798e3e18dc92740778a16379a02dc01b125608c404e8f9900b608b400a4075956a01d43608ab880eb149431985010e3e00144ff87f715524fdc7fa407380022ec2038c01f0662004436280410a162e0c19a806f80362aaa036c2bd208900ae0158e1504b63e12035c645004501a6292801080c7124c0204057946a1a72029c71f0021013644a834905dd012e36294ce808f0dd403a814f031a1dbc3cb4041806a00045d3803b006a2e1201dc035131a006c00f803521d9007e01a8001003e2f2a016c5250009007e01d8001008e00b402586e100821aec00f805715ee142c2af862700c22f1c026880b14122874085404d80022bdc313850b0d762d9c4608a03260e1bcc401814502a21ebca2a84ec803f015c008804b005a011c01d80350002142c026871f0c6e27fc00f836901fa42242a58bc6803f137435d87030dc221243a38619003e2f42026c04b0532011c026804f8d860042026c6bb0002013446488cd17a62f3c30f8053014101360008bd301762f3a025c0110d82013a016c0470076000400886c1005a013c02683c9169e22ec5e38b670a22017c0258bc8809f00045eb404d809e00b4000804d0d7a1afc5e3880b16cd013e0008bc4809b0044023803b000201340a2815d00c6013c0008b670022157c03487c7178d01a693993b280c7000401d804d02ba00b4023821d10162bdc5e3862900be2f24030c0fd01d1017e3628010809b013402bc0110002013e3628bc8809b0044023803b0002142c2af858f1032206c3fb88050f8e2f1c1ac92ee805b00443e38b5b00221b04023803b00022f145e38a0917ae1af407d81db0dc200b410e8b6704262ec2016ca09143a00b457b4047802200d4002853f00024c9c5e2404180022f3201fc40907c500ee000895c806b149c008401d80020072008c01100f100a61278df4804f0ddc0268018803b2ec44aa400b849a162c5f240058cae001414c802705e6002c18d8069046e069406186c10db21b0c00e806f013e1eec3248172804f195c02b862f004e2214014800b007e0cc42b640299b961c64183402780ae001414c86570346002c02b82370db20534020400b80020182002c05700160014061400b801614f4002800126d2006c0dc400b800a534431e86570a760004061806916f20b94023830701622fd4013802505690016a68804f00c614ec32b80570c7a00d4002838105da4e9c005802903ba02040d5816b01c207ca005c0050cae015c01a800b00d607fc98b803b05c61b0c0f286c70dda175450d805f0e0a17b4988406b80c600140359553011101ae29e8089065e2e02031c65700ae00d44fa80630cae015c00586c7135e0014375806d00fe1eac038853d15462b6c0358ad50b6249544458823048a12fc94a40718cae015c005853b0d8e26bc002806d0f5601fc031863d0dda2b34550806b158e04342ef86c301a901b647e80630cae015c00586c7135e17b431e86570a761bb436c8237003a04340d2806b810a532c31e804104360824320827a80c71b1c030c851178d017e549853d1529015e693835518bd00160028a8b00be00143f486c3071216cc000871300361b046678657133e0794376851b141e015c2ef855d00c2209c41988430e6216dc9a8864b0c022ba43ed868d087211a423787dd0b06))) (q (ReplayFast.packedGroup 5 0x244ea4007800e0042015d149002100968288010801b00040068051179d0036006855f0e99005e0088009000600744aa86bf002e004c00380792292017c4c78035008224fc280802f13320dc4313802d04e1005e00880030012005c4c7801f00621b044cc84df0d86264200bc011000600c400489550d7e00743608035008226640278991004a006c00b853f000a2d3c4c3401b8c46006a012c003003a00244aa83710037084c49f401780220284362802e802b004436286c3082a1b7c057954b0d5d003e1418378801b200480a855f002d002601180038002004436280150022000c00683a127aa03dc01a800f0012006c292802b024a009a00ac003001a0e849ea9459001e006c023892b00724a6c04c400d801a003c004801b12562e8c019400d801e006c495800f00360034004801b002a012494e8ec2802b002401a800302be0a9467a81ef28ea067c0c892bf0a6500260008003003600940088385273a4f5407880090a4a05c4aaf400980224f541c293ad03fe4e740788009116a2f8436f400980220e149d6801b020a4524aa8939d0d8a49ec01e8015001e0ddc001801b00762a6c5578009153900f60088385273a1b1493d86c3275a006c8a49551006a00f4404800f00762abc2ef801b18fe322c285892a80871b7c0084039903e00e2019c04b008610dc019404b854a4a7414f4047a7aa0ddc6684017802e1c2a01ec03d1532301c2f68bfc807b00f42f385e3180100f655a85df152d00e600180388077006c55a403986ee537a018c023132900be4c5800f00de008a015c00f155900a6034907e804b003c3d540098c8a47dc41280088033236c2984017863e13b2004c841111a4c6c0f04007859600940018009006a001c00b8af9091a3e4a00bc007004a000c00480350095001e01286c30006006c00480390e3e18cc05981cf03aa001c00b8018804b1b04004871f006a18cc01286c51b32533c4514025801207540e981cf0c6600ac3e382cb119e001ca3b811501e9006605a80188013000431985c100121c7c20386de8013002401d80390e8a004ca2786c30e3e2be48e280290252009454894ab002e08340cd802f13f900a601d800900721d1457c8013289e47140128a9127aa52aa012c3cf000d005e01c8a91273a52aa004c71f0dbe148401d80090d8e00d436080170596001ca3881ee802f071ca27400980121b1c5be86c105961f1c363803b0c66513c0e688cf004a005c103801b01ea01b408a4009840e3fec5a188b50e3e3fec1de803b04de1b7c28086c10d8e006c1718039006a0b2c203800715f2190400294710a7200a408a816123ce23ec4aa8989130e) (q (ReplayFast.packedGroup 4 0x1c016400980be000c0118035002e013c004801f0006255400580210a020c2c0078015132216bc02980050dc200bc4c680270972044442f83bf13fe18d44c34015800600ea007c003002a003c26f803a802f01a400540098012004c4cc400d80060072005c003003a00d400b84bb000a00ac009800b009e000c00c84b9004600c402089990a06003200cc05f005d005e02186f7000200d402f800b002e013c0158013004e00a4269805508120f8c07180188017017c01c802b0026000c00580250046010400f803312aa00bc4cc898f061600a435f85af009a009a012c04f002b000c008c0231321003e0018030801700ac001803f001e01040188491004a00e4001800b0bbe00ea007c0010922010c37b803d002a0ffc01f8533296a14c40338065070a1be40158013006a00940278c7f19163c6c005801106c23a140bc8689006e232c7248287001e0c1201fc03d077a00ac0098039009e000c2ae80230062263c4c88045133100f6001802b0922010c37a86f7009e103caa58459006500ee011898e804b013c0098043004a017c37b947528e651d465385310a66070c469954d0761006602a819525860062019c023006500e600080430056013c01286f50b8200b6001802304262d6c0168017006700c40318986805b0154919803e8023) (ReplayFast.packedGroup 1 0x200d400680090032084c027800b00d200140098003001e115c4e1800700460044018804112ae006c0508998801f00d40068009009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39527 : (runProg 6 (evenMask 217) (s39527,get4 s39527 0) p39527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h82 h89 h96 h100 h109 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39527 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R Z7844 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4946,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1849 100),Z5496,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2740,(R Z6816 u116 116),Z2740,Z2740⟩⟩,⟨⟨Z291,Z3877,Z291,Z291⟩,⟨Z1053,Z5062,Z1053,Z1053⟩,⟨(R u71 Z2013 71),(R (R Z5621 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2878,(R Z7007 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z461,Z4614,Z461,Z461⟩,⟨(R Z1230 u96 96),(R (R Z5222 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2242,Z5772,Z2242,Z2242⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),Z7304,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨Z654,(R Z4823 u76 76),Z654,Z654⟩,⟨(R u126 Z1546 126),(R (R Z5342 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2455,Z5869,Z2455,Z2455⟩,⟨Z3503,Z7601,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z910 82),(R (R Z4980 u32 32) u96 96),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1897 u45 45),(R (R Z5518 u32 32) u96 96),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u62 Z2786 62),(R Z6872 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4010 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1098 u18 18),Z5105,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u100 Z2062 100),(R (R Z5644 u32 32) u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2927 u116 116),Z7075,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z514,(R Z4748 u76 76),Z514,Z514⟩,⟨(R u28 Z1349 28),Z5264,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2276 100),Z5788,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3302 126),(R Z7381 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z699,(R Z4854 u76 76),Z699,Z699⟩,⟨(R Z1601 u96 96),Z5376,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2499,(R Z6343 u116 116),Z2499,Z2499⟩,⟨Z3548,Z7642,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3805,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z948,Z5010,Z948,Z948⟩,⟨Z1935,Z5571,Z1935,Z1935⟩,⟨Z2825,Z6898,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),Z4298,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5146,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z5721,Z2145,Z2145⟩,⟨(R u123 (R u121 Z3045 121) 123),Z7191,(R u123 (R u121 Z3045 121) 123),(R u123 (R u121 Z3045 121) 123)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4773 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1414 28),Z5283,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 Z2364 62),Z5812,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3359,(R Z7432 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),(R Z4875 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1739 100),Z5427,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R (R Z2607 u113 113) u116 116) u122 122),(R Z6729 u116 116),(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R (R Z2607 u113 113) u116 116) u122 122)⟩,⟨Z3610,Z7729,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3837,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u28 Z987 28),Z5042,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1975,(R (R Z5602 u32 32) u96 96),Z1975,Z1975⟩,⟨Z2855,Z6937,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4446 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1177,Z5181,Z1177,Z1177⟩,⟨Z2194,Z5746,Z2194,Z2194⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7261,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z599,(R Z4803 u76 76),Z599,Z599⟩,⟨(R (R Z1495 u89 89) u125 125),Z5310,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2411,Z5850,Z2411,Z2411⟩,⟨Z3441,(R Z7472 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z779 u32 32),(R Z4902 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1779,Z5460,Z1779,Z1779⟩,⟨Z2668,Z6770,Z2668,Z2668⟩,⟨Z3672,Z7790,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,Z7850,(R u1 Z12 1)⟩,⟨(R u82 Z895 82),(R (R Z4953 u32 32) u96 96),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R u100 Z1857 100),Z5501,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2748,Z6830,Z2748,Z2748⟩⟩,⟨⟨(R Z295 u69 69),Z3881,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1062,Z5071,Z1062,Z1062⟩,⟨(R u71 Z2021 71),(R (R Z5632 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2897,Z7031,Z2897,Z2897⟩⟩,⟨⟨Z483,Z4658,Z483,Z483⟩,⟨(R Z1234 u96 96),(R (R Z5238 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2248,Z5776,Z2248,Z2248⟩,⟨(R (R Z3233 u59 59) u64 64),Z7329,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨Z669,(R (R (R Z4828 u32 32) u76 76) u96 96),Z669,Z669⟩,⟨Z1568,(R (R Z5347 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2463,Z6029,Z2463,Z2463⟩,⟨Z3519,(R Z7610 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3782,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u82 Z915 82),(R (R Z4985 u32 32) u96 96),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1903,Z5537,Z1903,Z1903⟩,⟨(R u62 Z2792 62),Z6884,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4082,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u82 Z1103 82),(R (R Z5117 u32 32) u96 96),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2070,(R (R Z5648 u32 32) u96 96),Z2070,Z2070⟩,⟨(R u57 Z2936 57),(R Z7105 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z519,(R Z4753 u76 76),Z519,Z519⟩,⟨(R u123 Z1386 123),Z5268,(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨(R Z2291 u76 76),Z5799,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3322,(R Z7395 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z703,(R Z4861 u76 76),Z703,Z703⟩,⟨Z1605,Z5381,Z1605,Z1605⟩,⟨Z2504,(R Z6683 u116 116),Z2504,Z2504⟩,⟨Z3566,(R Z7665 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,Z5016,Z964,Z964⟩,⟨Z1948,Z5576,Z1948,Z1948⟩,⟨Z2836,Z6904,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4317 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5154,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2160,Z5734,Z2160,Z2160⟩,⟨(R u123 (R u121 Z3055 121) 123),Z7199,(R u123 (R u121 Z3055 121) 123),(R u123 (R u121 Z3055 121) 123)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4778 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1449,Z5295,Z1449,Z1449⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5816,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3384,Z7440,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),(R Z4887 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,(R (R Z5434 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2623,Z6735,Z2623,Z2623⟩,⟨Z3642,Z7775,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3858,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u82 Z997 82),Z5046,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u7 Z1984 7),(R (R Z5607 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2860,Z6962,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4454 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),Z5190,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2207,Z5750,Z2207,Z2207⟩,⟨(R u62 Z3182 62),Z7266,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z628,(R Z4808 u76 76),Z628,Z628⟩,⟨Z1500,Z5316,Z1500,Z1500⟩,⟨(R Z2425 u45 45),Z5855,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3449,(R Z7484 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z799,Z4911,Z799,Z799⟩,⟨(R Z1790 u36 36),Z5466,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2675,Z6784,Z2675,Z2675⟩,⟨Z3679,(R Z7794 u116 116),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3755,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z902 82),Z4963,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5508,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R Z2770 u113 113) u125 125),Z6849,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z3885,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1072 u69 69),Z5091,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2030,(R (R Z5636 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2908,Z7049,Z2908,Z2908⟩⟩,⟨⟨(R Z487 u76 76),(R Z4736 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1288,(R (R Z5243 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2255,Z5780,Z2255,Z2255⟩,⟨(R u123 Z3254 123),Z7362,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨Z679,(R (R (R Z4833 u32 32) u76 76) u96 96),Z679,Z679⟩,⟨(R Z1578 u32 32),(R (R Z5351 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2479 u64 64),Z6059,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3528,(R Z7621 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,(R (R Z4989 u32 32) u96 96),Z926,Z926⟩,⟨(R u109 Z1914 109),Z5545,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2807 126),Z6889,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4138 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u82 Z1113 82),(R (R Z5122 u32 32) u96 96),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u100 Z2074 100),Z5710,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2945 57),(R Z7143 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z538,(R Z4759 u76 76),Z538,Z538⟩,⟨(R u28 Z1397 28),Z5273,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z5803,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨Z3335,Z7416,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z710 7),(R Z4865 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z5406,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6715,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3583,(R Z7683 u116 116),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,Z5020,Z969,Z969⟩,⟨Z1952,Z5582,Z1952,Z1952⟩,⟨Z2847,Z6911,Z2847,Z2847⟩⟩,⟨⟨(R u71 Z361 71),Z4359,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),Z5163,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z5738,Z2177,Z2177⟩,⟨(R u123 (R u121 Z3059 121) 123),Z7220,(R u123 (R u121 Z3059 121) 123),(R u123 (R u121 Z3059 121) 123)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4783 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1464,Z5300,Z1464,Z1464⟩,⟨(R u126 Z2386 126),Z5842,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z7453,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R Z4893 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1751 100),(R (R Z5439 u32 32) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2634 u59 59),(R Z6746 u116 116),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3649,Z7781,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5051,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1992 7),(R (R Z5612 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2865,(R Z6990 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4466 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1209,Z5198,Z1209,Z1209⟩,⟨(R u123 Z2221 123),Z5755,(R u123 Z2221 123),(R u123 Z2221 123)⟩,⟨(R u62 Z3193 62),Z7278,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4812 u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u62 Z1518 62),Z5326,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u109 Z2429 109),Z5859,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3458,Z7574,Z3458,Z3458⟩⟩,⟨⟨(R Z808 u96 96),Z4927,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1794 100),Z5471,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2684,(R Z6791 u116 116),Z2684,Z2684⟩,⟨Z3694,(R Z7817 u116 116),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z906 82),Z4973,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1871,(R (R Z5514 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u62 Z2777 62),Z6857,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3986 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,Z5097,Z1076,Z1076⟩,⟨(R Z2055 u36 36),(R (R Z5640 u32 32) u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2920,Z7061,Z2920,Z2920⟩⟩,⟨⟨Z491,(R Z4744 u76 76),Z491,Z491⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z5258,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R Z2267 u36 36),Z5784,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 Z3291 126),Z7369,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z684,(R (R (R Z4837 u32 32) u76 76) u96 96),Z684,Z684⟩,⟨Z1592,Z5368,Z1592,Z1592⟩,⟨Z2489,Z6175,Z2489,Z2489⟩,⟨Z3534,(R Z7630 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3799,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z941,Z5006,Z941,Z941⟩,⟨Z1926,Z5552,Z1926,Z1926⟩,⟨(R u126 Z2815 126),Z6894,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4254,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5126 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z5714,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7167,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4766 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1404 28),Z5279,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z5807,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3352,Z7425,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),(R Z4870 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z5413,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u18 18),Z6722,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3591,Z7708,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨Z977,Z5037,Z977,Z977⟩,⟨Z1971,Z5586,Z1971,Z1971⟩,⟨Z2851,Z6923,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4434 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),Z5176,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2187 u105 105) u122 122),Z5742,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨(R u28 Z3091 28),Z7239,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4790 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1475,Z5306,Z1475,Z1475⟩,⟨(R u126 Z2393 126),Z5846,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,Z7458,Z3425,Z3425⟩⟩,⟨⟨Z758,(R Z4897 u76 76),Z758,Z758⟩,⟨Z1755,Z5454,Z1755,Z1755⟩,⟨Z2658,Z6760,Z2658,Z2658⟩,⟨Z3665,Z7786,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z269,Z3873,Z269,Z269⟩,⟨Z1046,Z5055,Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R (R Z5616 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2874,Z7003,Z2874,Z2874⟩⟩,⟨⟨Z452,Z4566,Z452,Z452⟩,⟨Z1221,Z5212,Z1221,Z1221⟩,⟨Z2233,Z5768,Z2233,Z2233⟩,⟨(R u126 Z3203 126),Z7298,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4817 u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u126 Z1535 126),Z5336,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u109 Z2440 109),Z5864,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3473,Z7584,Z3473,Z3473⟩⟩,⟨⟨(R u1 Z823 1),Z4937,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,Z5491,Z1817,Z1817⟩,⟨(R Z2692 u36 36),Z6811,(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨Z3710,Z7829,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,Z7845,(R u1 Z5 1)⟩,⟨(R u82 Z891 82),Z4948,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R u100 Z1851 100),Z5497,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2741,Z6817,Z2741,Z2741⟩⟩,⟨⟨Z292,Z3878,Z292,Z292⟩,⟨Z1054,Z5067,Z1054,Z1054⟩,⟨(R u71 Z2016 71),(R (R Z5622 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2884,Z7008,Z2884,Z2884⟩⟩,⟨⟨Z472,Z4619,Z472,Z472⟩,⟨Z1231,Z5234,Z1231,Z1231⟩,⟨Z2243,Z5773,Z2243,Z2243⟩,⟨Z3211,(R Z7305 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z655,(R Z4824 u76 76),Z655,Z655⟩,⟨(R Z1547 u96 96),(R (R Z5343 u32 32) u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2456,Z5870,Z2456,Z2456⟩,⟨Z3505,Z7602,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z911 82),(R (R Z4981 u32 32) u96 96),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u109 Z1899 109),(R (R Z5519 u32 32) u96 96),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u62 Z2787 62),(R Z6876 u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4030 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1100,Z5108,Z1100,Z1100⟩,⟨(R u100 Z2067 100),(R (R Z5645 u32 32) u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2928,Z7078,Z2928,Z2928⟩⟩,⟨⟨Z515,(R Z4749 u76 76),Z515,Z515⟩,⟨Z1358,Z5265,Z1358,Z1358⟩,⟨(R u100 Z2279 100),Z5796,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3304 126),(R Z7390 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z700,(R Z4856 u76 76),Z700,Z700⟩,⟨(R Z1602 u96 96),Z5377,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2501,Z6457,Z2501,Z2501⟩,⟨Z3550,Z7656,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3806,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z950,Z5011,Z950,Z950⟩,⟨Z1937,Z5572,Z1937,Z1937⟩,⟨Z2826,(R Z6899 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z338 7),Z4302,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5150,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2154,Z5722,Z2154,Z2154⟩,⟨(R u123 (R u121 Z3046 121) 123),Z7193,(R u123 (R u121 Z3046 121) 123),(R u123 (R u121 Z3046 121) 123)⟩⟩,⟨⟨Z551,(R Z4774 u76 76),Z551,Z551⟩,⟨(R (R u28 Z1415 28) u32 32),Z5284,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u62 Z2365 62),Z5813,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3373,Z7435,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z733 71),(R Z4883 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1740 100),Z5430,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2613,Z6731,Z2613,Z2613⟩,⟨Z3611,(R Z7732 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3839,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u28 Z988 28),Z5043,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1976,(R (R Z5603 u32 32) u96 96),Z1976,Z1976⟩,⟨Z2857,Z6939,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4447 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,Z5184,Z1182,Z1182⟩,⟨Z2196,Z5747,Z2196,Z2196⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7262,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z620,(R Z4804 u76 76),Z620,Z620⟩,⟨(R (R Z1496 u89 89) u125 125),Z5311,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2418,Z5851,Z2418,Z2418⟩,⟨Z3443,(R Z7481 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z780,(R Z4903 u76 76),Z780,Z780⟩,⟨(R Z1787 u36 36),Z5462,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2670,Z6772,Z2670,Z2670⟩,⟨Z3674,Z7791,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3752,(R Z7851 u116 116),(R u1 Z13 1)⟩,⟨(R u82 Z897 82),Z4955,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u100 Z1859 100),Z5503,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2761,Z6834,Z2761,Z2761⟩⟩,⟨⟨(R Z296 u69 69),Z3882,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1064,(R (R Z5075 u32 32) u96 96),Z1064,Z1064⟩,⟨(R u71 Z2022 71),(R (R Z5633 u32 32) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2899 u64 64),(R Z7032 u116 116),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z484,Z4667,Z484,Z484⟩,⟨(R u57 Z1239 57),(R (R Z5240 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2249,Z5777,Z2249,Z2249⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7330 u116 116),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z675,(R (R (R Z4829 u32 32) u76 76) u96 96),Z675,Z675⟩,⟨Z1569,(R (R Z5348 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2472,Z6031,Z2472,Z2472⟩,⟨Z3521,Z7614,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨Z917,(R (R Z4986 u32 32) u96 96),Z917,Z917⟩,⟨(R u109 Z1905 109),Z5541,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2800 126),Z6885,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4094,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u82 Z1107 82),(R (R Z5118 u32 32) u96 96),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2071,(R (R Z5649 u32 32) u96 96),Z2071,Z2071⟩,⟨(R u57 Z2942 57),Z7109,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z531,(R (R (R Z4755 u32 32) u76 76) u96 96),Z531,Z531⟩,⟨(R u123 Z1387 123),Z5270,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨(R u109 Z2323 109),Z5800,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3326,Z7411,Z3326,Z3326⟩⟩,⟨⟨Z704,(R Z4862 u76 76),Z704,Z704⟩,⟨Z1659,Z5403,Z1659,Z1659⟩,⟨Z2505,(R Z6695 u116 116),Z2505,Z2505⟩,⟨Z3568,Z7669,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3822,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,Z5017,Z966,Z966⟩,⟨Z1949,Z5579,Z1949,Z1949⟩,⟨Z2838,Z6906,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4318 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),Z5155,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2161,Z5735,Z2161,Z2161⟩,⟨(R u123 (R u121 Z3056 121) 123),(R Z7200 u116 116),(R u123 (R u121 Z3056 121) 123),(R u123 (R u121 Z3056 121) 123)⟩⟩,⟨⟨Z555,(R Z4780 u76 76),Z555,Z555⟩,⟨Z1455,Z5296,Z1455,Z1455⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5839,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3385,Z7441,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R Z4888 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,(R (R Z5436 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2625,Z6737,Z2625,Z2625⟩,⟨Z3644,Z7778,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z999 82),Z5047,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u7 Z1986 7),(R (R Z5608 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2862,(R Z6969 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4457 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1204 u32 32),Z5192,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2210 u59 59),Z5751,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u62 Z3189 62),Z7267,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4809 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u62 Z1507 62),Z5321,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2426,Z5856,Z2426,Z2426⟩,⟨Z3452,(R Z7486 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4914,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1791,Z5467,Z1791,Z1791⟩,⟨Z2677,Z6786,Z2677,Z2677⟩,⟨Z3689,Z7795,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z903 82),(R (R Z4966 u32 32) u96 96),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5510 u32 32) u96 96),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R Z2771 u113 113) u125 125),Z6852,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z3886,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1073 u69 69),Z5092,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2044,(R (R Z5637 u32 32) u96 96),Z2044,Z2044⟩,⟨Z2912,(R Z7051 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4738 u32 32) u76 76) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1291 28),(R (R Z5244 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2258,Z5781,Z2258,Z2258⟩,⟨(R u123 Z3255 123),Z7366,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z680,(R (R (R Z4834 u32 32) u76 76) u96 96),Z680,Z680⟩,⟨Z1579,Z5363,Z1579,Z1579⟩,⟨(R Z2480 u64 64),Z6067,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3530,Z7624,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,(R (R Z4990 u32 32) u96 96),Z935,Z935⟩,⟨(R Z1920 u69 69),Z5547,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2809 126),Z6890,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4177,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u82 Z1114 82),(R (R Z5123 u32 32) u96 96),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u100 Z2075 100),Z5711,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z2946 57),Z7144,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4761 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1398 28),Z5274,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z5804,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨Z3337,Z7419,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z713 7),(R Z4866 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1677 1),Z5407,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2518 57),Z6716,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3585,Z7701,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z970,Z5025,Z970,Z970⟩,⟨Z1954,Z5583,Z1954,Z1954⟩,⟨Z2848,Z6912,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4370 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z5173,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2183 u105 105) u122 122),Z5739,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨(R u123 (R u121 Z3060 121) 123),Z7223,(R u123 (R u121 Z3060 121) 123),(R u123 (R u121 Z3060 121) 123)⟩⟩,⟨⟨Z559,(R Z4784 u76 76),Z559,Z559⟩,⟨Z1469,Z5301,Z1469,Z1469⟩,⟨(R u126 Z2388 126),Z5843,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,Z7454,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),(R Z4894 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1752 100),(R (R Z5440 u32 32) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2635 u59 59),Z6748,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3651,Z7782,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z247,Z3863,Z247,Z247⟩,⟨Z1023,Z5052,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R (R Z5613 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2868,Z6991,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z424 65),Z4525,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,Z5202,Z1212,Z1212⟩,⟨Z2222,Z5758,Z2222,Z2222⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7285 u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z637,(R (R (R Z4813 u32 32) u76 76) u96 96),Z637,Z637⟩,⟨(R u62 Z1519 62),(R (R Z5327 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u109 Z2430 109),Z5860,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3469,(R Z7576 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4931,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1796 100),Z5479,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2687 u36 36),Z6806,(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3696,Z7819,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z907 82),Z4975,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1893 u45 45),(R (R Z5515 u32 32) u96 96),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u62 Z2780 62),Z6858,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z3990 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1078,Z5098,Z1078,Z1078⟩,⟨(R u100 Z2057 100),(R (R Z5641 u32 32) u96 96),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2924,Z7064,Z2924,Z2924⟩⟩,⟨⟨(R Z492 u76 76),(R Z4745 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨Z2269,Z5785,Z2269,Z2269⟩,⟨(R u126 Z3292 126),Z7374,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z685,(R Z4849 u76 76),Z685,Z685⟩,⟨Z1594,Z5369,Z1594,Z1594⟩,⟨Z2490,Z6299,Z2490,Z2490⟩,⟨Z3545,Z7631,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z942,Z5007,Z942,Z942⟩,⟨Z1928,Z5557,Z1928,Z1928⟩,⟨(R u126 Z2816 126),Z6895,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,(R (R Z4262 u32 32) u96 96),Z334,Z334⟩,⟨(R u7 Z1135 7),Z5138,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z5715,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7173,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z545,(R Z4767 u76 76),Z545,Z545⟩,⟨(R u28 Z1408 28),Z5280,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2348,Z5809,Z2348,Z2348⟩,⟨Z3353,Z7427,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),(R Z4871 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1706 u105 105) u113 113),Z5414,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R Z2584 u18 18),Z6723,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3596,Z7714,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z162,Z3830,Z162,Z162⟩,⟨(R u28 Z978 28),Z5038,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1972,(R (R Z5598 u32 32) u96 96),Z1972,Z1972⟩,⟨Z2852,Z6925,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4441 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),Z5177,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2188 u122 122),Z5743,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3092 u59 59) u64 64),(R Z7246 u116 116),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨Z564,(R Z4793 u76 76),Z564,Z564⟩,⟨Z1476,Z5307,Z1476,Z1476⟩,⟨(R u126 Z2394 126),Z5847,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3427,(R Z7459 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z771,(R Z4898 u76 76),Z771,Z771⟩,⟨Z1756,Z5457,Z1756,Z1756⟩,⟨(R u123 Z2659 123),Z6761,(R u123 Z2659 123),(R u123 Z2659 123)⟩,⟨Z3666,Z7787,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z287,Z3874,Z287,Z287⟩,⟨Z1049,Z5056,Z1049,Z1049⟩,⟨(R u71 Z2007 71),(R (R Z5618 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2875,Z7004,Z2875,Z2875⟩⟩,⟨⟨Z453,Z4570,Z453,Z453⟩,⟨Z1224,Z5216,Z1224,Z1224⟩,⟨(R u123 Z2234 123),Z5769,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨(R u126 Z3207 126),Z7299,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z646 u69 69),(R Z4819 u76 76),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u126 Z1536 126),Z5337,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u109 Z2443 109),Z5866,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3498,(R Z7586 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4939 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1845 100),Z5492,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2719,Z6812,Z2719,Z2719⟩,⟨Z3712,(R Z7830 u116 116),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R Z7846 u116 116),(R u1 Z6 1)⟩,⟨(R u82 Z892 82),Z4949,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R u100 Z1853 100),Z5499,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2743,Z6820,Z2743,Z2743⟩⟩,⟨⟨Z293,Z3879,Z293,Z293⟩,⟨Z1058,Z5069,Z1058,Z1058⟩,⟨(R u71 Z2018 71),(R (R Z5623 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2885,Z7027,Z2885,Z2885⟩⟩,⟨⟨Z473,Z4650,Z473,Z473⟩,⟨(R Z1232 u96 96),(R (R Z5236 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2245,Z5774,Z2245,Z2245⟩,⟨Z3231,Z7323,Z3231,Z3231⟩⟩,⟨⟨Z657,(R Z4825 u76 76),Z657,Z657⟩,⟨Z1553,(R (R Z5345 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2459,Z5871,Z2459,Z2459⟩,⟨Z3506,(R Z7603 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z913 82),(R (R Z4982 u32 32) u96 96),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1900,(R (R Z5520 u32 32) u96 96),Z1900,Z1900⟩,⟨(R u62 Z2789 62),(R Z6879 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4058,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1101 u18 18),Z5114,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u100 Z2068 100),(R (R Z5646 u32 32) u96 96),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2929 u116 116),(R Z7080 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z517,(R Z4750 u76 76),Z517,Z517⟩,⟨Z1384,Z5266,Z1384,Z1384⟩,⟨(R u100 Z2282 100),Z5797,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R Z3315 u96 96),Z7392,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨Z701,(R Z4857 u76 76),Z701,Z701⟩,⟨(R Z1603 u96 96),Z5378,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2502,Z6529,Z2502,Z2502⟩,⟨Z3551,(R Z7658 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3808,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z952,Z5014,Z952,Z952⟩,⟨Z1942,Z5574,Z1942,Z1942⟩,⟨Z2827,Z6900,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z339 7),Z4306,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5152,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2157,Z5732,Z2157,Z2157⟩,⟨(R u123 (R u121 Z3047 121) 123),Z7195,(R u123 (R u121 Z3047 121) 123),(R u123 (R u121 Z3047 121) 123)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4775 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5292,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u62 Z2367 62),Z5814,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3375,Z7437,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z736 71),(R Z4884 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1741 100),(R (R Z5432 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2619,Z6732,Z2619,Z2619⟩,⟨Z3613,Z7771,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3840,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z989,Z5044,Z989,Z989⟩,⟨Z1977,(R (R Z5604 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2858,Z6942,Z2858,Z2858⟩⟩,⟨⟨Z386,(R (R Z4450 u32 32) u96 96),Z386,Z386⟩,⟨Z1189,Z5185,Z1189,Z1189⟩,⟨Z2198,Z5748,Z2198,Z2198⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7263 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4806 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1498 u89 89) u125 125),Z5312,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2420,Z5852,Z2420,Z2420⟩,⟨Z3445,Z7482,Z3445,Z3445⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4908 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1788 u36 36),Z5463,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2671,Z6780,Z2671,Z2671⟩,⟨Z3675,(R Z7792 u116 116),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,(R Z7852 u116 116),(R u1 Z14 1)⟩,⟨(R u82 Z899 82),Z4956,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u100 Z1862 100),Z5504,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2766 u113 113) u125 125),Z6835,(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩⟩,⟨⟨(R Z297 u69 69),Z3883,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1067,Z5088,Z1067,Z1067⟩,⟨(R u71 Z2023 71),(R (R Z5634 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2900 u64 64),Z7038,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z485,(R Z4733 u76 76),Z485,Z485⟩,⟨(R u57 Z1242 57),(R (R Z5241 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2252,Z5778,Z2252,Z2252⟩,⟨Z3246,(R Z7341 u116 116),Z3246,Z3246⟩⟩,⟨⟨Z677,(R (R (R Z4831 u32 32) u76 76) u96 96),Z677,Z677⟩,⟨(R Z1574 u32 32),(R (R Z5349 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2475 u64 64),Z6041,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3522,Z7615,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z921,(R (R Z4987 u32 32) u96 96),Z921,Z921⟩,⟨(R u109 Z1908 109),Z5542,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z2803 126),Z6886,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4126,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u82 Z1108 82),(R (R Z5120 u32 32) u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2072,(R (R Z5650 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u57 Z2943 57),(R Z7126 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z532,(R Z4757 u76 76),Z532,Z532⟩,⟨(R (R Z1388 u89 89) u92 92),Z5271,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u109 Z2330 109),Z5801,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3328,Z7412,Z3328,Z3328⟩⟩,⟨⟨Z705,(R Z4863 u76 76),Z705,Z705⟩,⟨(R u1 Z1663 1),Z5404,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2506,Z6713,Z2506,Z2506⟩,⟨Z3569,(R Z7671 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z967,Z5018,Z967,Z967⟩,⟨Z1950,Z5580,Z1950,Z1950⟩,⟨Z2839,Z6908,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4319 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z5156,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2162,Z5736,Z2162,Z2162⟩,⟨(R u123 (R u121 Z3057 121) 123),Z7201,(R u123 (R u121 Z3057 121) 123),(R u123 (R u121 Z3057 121) 123)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4781 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1458,Z5298,Z1458,Z1458⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5840,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3386,(R Z7442 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R Z4891 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1749 100),(R (R Z5437 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2629,Z6739,Z2629,Z2629⟩,⟨Z3645,Z7779,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1002,Z5049,Z1002,Z1002⟩,⟨(R u7 Z1987 7),(R (R Z5610 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,Z6973,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4458 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1205,(R (R Z5195 u32 32) u96 96),Z1205,Z1205⟩,⟨(R Z2212 u59 59),Z5752,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u62 Z3191 62),(R Z7276 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z631,(R Z4810 u76 76),Z631,Z631⟩,⟨(R u62 Z1509 62),Z5322,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2427 u45 45),Z5857,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3454,(R Z7488 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z806 u76 76),Z4919,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1792 100),Z5469,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2679,Z6789,Z2679,Z2679⟩,⟨Z3690,(R Z7796 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z904 82),Z4969,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z5511 u32 32) u96 96),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2772,(R Z6854 u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z306 7),(R Z3974 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1074 u69 69),Z5095,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2052 u36 36),(R (R Z5638 u32 32) u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2913,Z7055,Z2913,Z2913⟩⟩,⟨⟨(R Z489 u76 76),(R Z4741 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1313 u18 18),(R (R Z5245 u32 32) u96 96),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2261,Z5782,Z2261,Z2261⟩,⟨Z3257,Z7367,Z3257,Z3257⟩⟩,⟨⟨Z681,(R (R (R Z4835 u32 32) u76 76) u96 96),Z681,Z681⟩,⟨Z1590,Z5366,Z1590,Z1590⟩,⟨Z2485,Z6071,Z2485,Z2485⟩,⟨Z3531,Z7627,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,Z5002,Z938,Z938⟩,⟨Z1924,Z5548,Z1924,Z1924⟩,⟨(R u126 Z2812 126),Z6892,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4179,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1126,(R (R Z5124 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2076,Z5712,Z2076,Z2076⟩,⟨(R u57 Z2947 57),Z7158,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4764 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1402 28),Z5275,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5805,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3341,Z7420,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R Z4867 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z5408,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6718,Z2560,Z2560⟩,⟨Z3586,(R Z7703 u116 116),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),Z5026,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1961,Z5584,Z1961,Z1961⟩,⟨Z2849,(R Z6915 u116 116),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4426 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z5174,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2185 u105 105) u122 122),Z5740,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨(R u123 Z3069 123),Z7224,(R u123 Z3069 123),(R u123 Z3069 123)⟩⟩,⟨⟨(R u28 Z560 28),(R (R (R Z4786 u32 32) u76 76) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1470,Z5302,Z1470,Z1470⟩,⟨(R u126 Z2390 126),Z5844,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3422,Z7456,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),(R Z4895 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1753 100),(R (R Z5441 u32 32) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u123 Z2656 123),Z6749,(R u123 Z2656 123),(R u123 Z2656 123)⟩,⟨Z3661,Z7783,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z267,Z3866,Z267,Z267⟩,⟨Z1032,Z5053,Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R (R Z5614 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2872,Z7001,Z2872,Z2872⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4527,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1215,Z5204,Z1215,Z1215⟩,⟨Z2224,Z5759,Z2224,Z2224⟩,⟨(R u126 Z3201 126),(R Z7288 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4815 u76 76),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u62 Z1520 62),Z5330,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u109 Z2431 109),Z5861,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3471,Z7579,Z3471,Z3471⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4933,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1797 100),Z5488,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2690 u36 36),Z6807,(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3707,Z7824,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z908 82),Z4976,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1894,(R (R Z5516 u32 32) u96 96),Z1894,Z1894⟩,⟨(R u62 Z2781 62),Z6868,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z3998 u32 32) u76 76) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,Z5101,Z1079,Z1079⟩,⟨Z2058,(R (R Z5642 u32 32) u96 96),Z2058,Z2058⟩,⟨(R Z2925 u116 116),Z7069,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z500,(R Z4746 u76 76),Z500,Z500⟩,⟨(R u28 Z1346 28),Z5262,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2270 100),Z5786,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3293 126),Z7379,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z686,(R Z4852 u76 76),Z686,Z686⟩,⟨Z1595,Z5372,Z1595,Z1595⟩,⟨Z2493,Z6313,Z2493,Z2493⟩,⟨Z3546,(R Z7632 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,Z5008,Z943,Z943⟩,⟨Z1929,Z5566,Z1929,Z1929⟩,⟨(R u126 Z2818 126),Z6896,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4274,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5141,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2138,Z5716,Z2138,Z2138⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7179,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z547,(R Z4769 u76 76),Z547,Z547⟩,⟨(R u28 Z1409 28),Z5281,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2360 62),Z5810,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3355,Z7430,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),(R Z4873 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R (R Z5418 u32 32) u96 96),Z1712,Z1712⟩,⟨(R Z2585 u18 18),Z6725,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3606,Z7723,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3833,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u28 Z979 28),Z5039,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1973,(R (R Z5599 u32 32) u96 96),Z1973,Z1973⟩,⟨Z2853,Z6928,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4442 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),Z5178,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z5744,Z2189,Z2189⟩,⟨(R u123 Z3103 123),Z7258,(R u123 Z3103 123),(R u123 Z3103 123)⟩⟩,⟨⟨(R u28 Z565 28),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1481,Z5308,Z1481,Z1481⟩,⟨Z2401,Z5848,Z2401,Z2401⟩,⟨Z3428,Z7460,Z3428,Z3428⟩⟩,⟨⟨Z773,(R Z4899 u76 76),Z773,Z773⟩,⟨Z1763,Z5458,Z1763,Z1763⟩,⟨(R (R Z2662 u113 113) u116 116),(R Z6762 u116 116),(R (R Z2662 u113 113) u116 116),(R (R Z2662 u113 113) u116 116)⟩,⟨Z3670,Z7788,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z288,Z3875,Z288,Z288⟩,⟨Z1050,Z5058,Z1050,Z1050⟩,⟨(R u71 Z2010 71),(R (R Z5619 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2876,Z7005,Z2876,Z2876⟩⟩,⟨⟨Z456,Z4574,Z456,Z456⟩,⟨Z1227,Z5218,Z1227,Z1227⟩,⟨(R u123 Z2235 123),Z5770,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u126 Z3208 126),Z7300,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z652,(R Z4820 u76 76),Z652,Z652⟩,⟨(R u126 Z1544 126),Z5338,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2452,Z5867,Z2452,Z2452⟩,⟨Z3500,Z7597,Z3500,Z3500⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4941,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u100 Z1846 100),Z5494,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2729,Z6814,Z2729,Z2729⟩,⟨Z3713,Z7831,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R Z7849 u116 116),(R u1 Z7 1)⟩,⟨(R u82 Z894 82),Z4950,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R u100 Z1855 100),Z5500,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2744,(R Z6827 u116 116),Z2744,Z2744⟩⟩,⟨⟨(R Z294 u69 69),Z3880,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1060,Z5070,Z1060,Z1060⟩,⟨(R u71 Z2019 71),(R (R Z5624 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,(R Z7029 u116 116),Z2888,Z2888⟩⟩,⟨⟨Z476,Z4654,Z476,Z476⟩,⟨(R Z1233 u96 96),(R (R Z5237 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2246,Z5775,Z2246,Z2246⟩,⟨(R (R Z3232 u59 59) u64 64),Z7328,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z663,(R (R (R Z4827 u32 32) u76 76) u96 96),Z663,Z663⟩,⟨Z1566,(R (R Z5346 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2461,Z5872,Z2461,Z2461⟩,⟨Z3517,Z7604,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z914 82),(R (R Z4984 u32 32) u96 96),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u109 Z1902 109),Z5536,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u62 Z2790 62),(R Z6883 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4070 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1102 u18 18),(R (R Z5116 u32 32) u96 96),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u100 Z2069 100),(R (R Z5647 u32 32) u96 96),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z2930 u116 116),Z7096,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z518,(R Z4751 u76 76),Z518,Z518⟩,⟨(R u123 Z1385 123),Z5267,(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨(R u100 Z2285 100),Z5798,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3318,(R Z7393 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z702,(R Z4859 u76 76),Z702,Z702⟩,⟨(R Z1604 u96 96),Z5380,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2503,Z6597,Z2503,Z2503⟩,⟨Z3564,Z7659,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3809,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z961,Z5015,Z961,Z961⟩,⟨Z1945,Z5575,Z1945,Z1945⟩,⟨Z2830,Z6902,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z340 7),Z4310,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5153,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2159,Z5733,Z2159,Z2159⟩,⟨(R u123 (R u121 Z3048 121) 123),Z7198,(R u123 (R u121 Z3048 121) 123),(R u123 (R u121 Z3048 121) 123)⟩⟩,⟨⟨Z553,(R Z4777 u76 76),Z553,Z553⟩,⟨Z1447,Z5294,Z1447,Z1447⟩,⟨(R u62 Z2368 62),Z5815,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3382,Z7439,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),(R Z4886 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,(R (R Z5433 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2620,Z6733,Z2620,Z2620⟩,⟨Z3620,(R Z7774 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3854,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u28 Z990 28),Z5045,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1981 7),(R (R Z5606 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2859,Z6960,Z2859,Z2859⟩⟩,⟨⟨Z387,(R (R Z4451 u32 32) u96 96),Z387,Z387⟩,⟨Z1195,Z5189,Z1195,Z1195⟩,⟨Z2200,Z5749,Z2200,Z2200⟩,⟨(R u62 Z3181 62),Z7264,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4807 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5314 u32 32) u96 96),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2423 u45 45),Z5854,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3446,Z7483,Z3446,Z3446⟩⟩,⟨⟨Z788,Z4910,Z788,Z788⟩,⟨(R Z1789 u36 36),Z5464,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2673,Z6782,Z2673,Z2673⟩,⟨Z3677,Z7793,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z901 82),Z4959,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5506,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R (R Z2767 u113 113) u125 125),(R Z6837 u116 116),(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩⟩,⟨⟨(R Z298 u69 69),Z3884,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1070 u69 69),(R (R Z5089 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2024,(R (R Z5635 u32 32) u96 96),Z2024,Z2024⟩,⟨Z2907,Z7044,Z2907,Z2907⟩⟩,⟨⟨Z486,(R Z4734 u76 76),Z486,Z486⟩,⟨(R u57 Z1248 57),(R (R Z5242 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z5779,Z2254,Z2254⟩,⟨Z3247,Z7350,Z3247,Z3247⟩⟩,⟨⟨Z678,(R (R (R Z4832 u32 32) u76 76) u96 96),Z678,Z678⟩,⟨(R Z1576 u32 32),(R (R Z5350 u32 32) u96 96),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R Z2477 u64 64),Z6043,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3527,(R Z7616 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,(R (R Z4988 u32 32) u96 96),Z924,Z924⟩,⟨(R u109 Z1911 109),Z5544,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u126 Z2806 126),Z6888,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4130,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1110,(R (R Z5121 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u100 Z2073 100),(R (R Z5652 u32 32) u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2944 57),Z7141,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z535,(R Z4758 u76 76),Z535,Z535⟩,⟨(R u28 Z1396 28),Z5272,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u109 Z2336 109),Z5802,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3333,Z7414,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),(R Z4864 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5405,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6714,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z7682,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z968,Z5019,Z968,Z968⟩,⟨Z1951,Z5581,Z1951,Z1951⟩,⟨Z2842,Z6909,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),Z4350,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),Z5161,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2175,Z5737,Z2175,Z2175⟩,⟨(R u123 (R u121 Z3058 121) 123),Z7218,(R u123 (R u121 Z3058 121) 123),(R u123 (R u121 Z3058 121) 123)⟩⟩,⟨⟨Z557,(R Z4782 u76 76),Z557,Z557⟩,⟨Z1461,Z5299,Z1461,Z1461⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5841,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3388,Z7443,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R Z4892 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1750 100),(R (R Z5438 u32 32) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2632,Z6744,Z2632,Z2632⟩,⟨Z3647,(R Z7780 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z1008 82),Z5050,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u7 Z1990 7),(R (R Z5611 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2864,Z6983,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4462 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u32 32),Z5197,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2220,Z5754,Z2220,Z2220⟩,⟨(R u62 Z3192 62),Z7277,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4811 u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u62 Z1510 62),Z5323,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u109 Z2428 109),Z5858,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3456,Z7569,Z3456,Z3456⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z4924 u32 32) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1793 100),Z5470,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2681,Z6790,Z2681,Z2681⟩,⟨Z3691,(R Z7806 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z905 82),Z4972,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R Z5512 u32 32) u96 96),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u62 Z2774 62),Z6855,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3978 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1075 u69 69),Z5096,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z2053 u36 36),(R (R Z5639 u32 32) u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2914,Z7059,Z2914,Z2914⟩⟩,⟨⟨(R Z490 u76 76),(R Z4742 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u82 Z1331 82),(R (R Z5246 u32 32) u96 96),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R Z2264 u36 36),Z5783,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R Z3261 u125 125),(R Z7368 u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z683,(R (R (R Z4836 u32 32) u76 76) u96 96),Z683,Z683⟩,⟨Z1591,Z5367,Z1591,Z1591⟩,⟨Z2487,Z6173,Z2487,Z2487⟩,⟨Z3533,(R Z7628 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,Z5005,Z940,Z940⟩,⟨Z1925,Z5549,Z1925,Z1925⟩,⟨(R u126 Z2813 126),Z6893,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4202 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R (R Z5125 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2080,Z5713,Z2080,Z2080⟩,⟨(R (R u57 Z2948 57) u59 59),Z7163,(R (R u57 Z2948 57) u59 59),(R (R u57 Z2948 57) u59 59)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4765 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1403 28),Z5276,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z5806,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3351,(R Z7421 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R Z4869 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5412,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,Z6720,Z2581,Z2581⟩,⟨Z3589,Z7704,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z5036,Z976,Z976⟩,⟨Z1963,Z5585,Z1963,Z1963⟩,⟨Z2850,Z6919,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4430 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),Z5175,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2186 u105 105) u122 122),Z5741,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3071,(R Z7225 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u28 Z562 28),(R Z4789 u76 76),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1472,Z5305,Z1472,Z1472⟩,⟨(R u126 Z2391 126),Z5845,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3424,Z7457,Z3424,Z3424⟩⟩,⟨⟨Z754,(R Z4896 u76 76),Z754,Z754⟩,⟨(R u100 Z1754 100),(R (R Z5442 u32 32) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u123 Z2657 123),Z6755,(R u123 Z2657 123),(R u123 Z2657 123)⟩,⟨Z3663,(R Z7785 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z268,Z3868,Z268,Z268⟩,⟨Z1044,Z5054,Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R (R Z5615 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2873,Z7002,Z2873,Z2873⟩⟩,⟨⟨Z440,Z4562,Z440,Z440⟩,⟨Z1220,(R (R Z5209 u32 32) u96 96),Z1220,Z1220⟩,⟨(R u123 Z2232 123),Z5760,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u126 Z3202 126),Z7294,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4816 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u126 Z1533 126),Z5334,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u109 Z2439 109),Z5862,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3472,Z7583,Z3472,Z3472⟩⟩,⟨⟨Z811,Z4934,Z811,Z811⟩,⟨(R u100 Z1799 100),Z5490,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2691 u36 36),Z6809,(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3708,Z7827,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z909 82),Z4978,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1895 u45 45),(R (R Z5517 u32 32) u96 96),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u62 Z2783 62),Z6869,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z3999 u32 32) u76 76) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1084,(R (R Z5102 u32 32) u96 96),Z1084,Z1084⟩,⟨(R u100 Z2061 100),(R (R Z5643 u32 32) u96 96),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2926 u116 116),Z7073,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z503,(R Z4747 u76 76),Z503,Z503⟩,⟨(R u28 Z1347 28),Z5263,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2273 100),Z5787,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3301 126),Z7380,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z691,(R Z4853 u76 76),Z691,Z691⟩,⟨(R Z1600 u96 96),Z5375,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2498,Z6315,Z2498,Z2498⟩,⟨Z3547,(R Z7641 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3803,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z945,Z5009,Z945,Z945⟩,⟨Z1931,Z5569,Z1931,Z1931⟩,⟨Z2821,Z6897,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z336 7),Z4286,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5145,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2141,Z5720,Z2141,Z2141⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7189,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z548,(R (R (R Z4771 u32 32) u76 76) u96 96),Z548,Z548⟩,⟨(R u28 Z1410 28),Z5282,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2362 62),Z5811,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3357,Z7431,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),(R Z4874 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z5425,Z1729,Z1729⟩,⟨(R Z2586 u18 18),Z6726,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3609,(R Z7728 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3835,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z980,Z5040,Z980,Z980⟩,⟨Z1974,(R (R Z5601 u32 32) u96 96),Z1974,Z1974⟩,⟨Z2854,Z6933,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4445 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),Z5180,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2190,Z5745,Z2190,Z2190⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),Z7260,(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4802 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1487,Z5309,Z1487,Z1487⟩,⟨Z2407,Z5849,Z2407,Z2407⟩,⟨Z3430,Z7470,Z3430,Z3430⟩⟩,⟨⟨Z776,(R Z4901 u76 76),Z776,Z776⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨Z2667,Z6764,Z2667,Z2667⟩,⟨Z3671,(R Z7789 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z289,Z3876,Z289,Z289⟩,⟨Z1051,(R (R Z5060 u32 32) u96 96),Z1051,Z1051⟩,⟨(R u71 Z2012 71),(R (R Z5620 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2877,Z7006,Z2877,Z2877⟩⟩,⟨⟨Z459,Z4602,Z459,Z459⟩,⟨(R Z1229 u96 96),Z5221,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2237 u105 105),Z5771,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u126 Z3209 126),Z7303,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z653,(R Z4822 u76 76),Z653,Z653⟩,⟨(R u126 Z1545 126),(R (R Z5341 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2454,Z5868,Z2454,Z2454⟩,⟨Z3501,Z7598,Z3501,Z3501⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4942,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u100 Z1848 100),Z5495,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2735,Z6815,Z2735,Z2735⟩,⟨Z3715,Z7837,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39527 ok39527)
