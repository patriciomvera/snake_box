import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s25393 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987274916986924) (lf 90117) (lf 90117)) (node (lf 30239321546787) (lf 7084369473998944649260) (lf 30239321546787) (lf 30239321546787)) (node (lf 1777863) (lf 134699569807372) (lf 1777863) (lf 1777863)) (node (lf 130857723248810) (lf 828746997589819412) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 42333143965709) (lf 116555749425163) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719403) (lf 954862084565925940) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1103490771766001706) (lf 1712209) (lf 1712209)) (node (lf 2007277) (lf 6125012669280108625942) (lf 2007277) (lf 2007277))) (node (node (lf 46732801187861) (lf 6715425576528734748700) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 7896071256936496496698) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288983) (lf 6051225685288554807304) (lf 6510288983) (lf 6510288983)) (node (lf 3244331) (lf 828755793682972704) (lf 3244331) (lf 3244331))) (node (node (lf 1279039888305586188) (lf 1116987273641295912) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691405487) (lf 1026937271729553492) (lf 106115691405487) (lf 106115691405487)) (node (lf 1004422578034032798) (lf 855760899175251980) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3457381) (lf 7305739412282139934768) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204363) (lf 1035926879402246196) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 864785694911365164) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175202411205714526218) (lf 134703328296980) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503584176538181550126) (lf 122052099178516) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7527046286980775231620) (lf 117656200593419) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 1035926878798266420) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 1103503966845255736) (lf 14430150867) (lf 14430150867)) (node (lf 3162371) (lf 7969732112650693017622) (lf 3162371) (lf 3162371))) (node (node (lf 5972877333) (lf 8486322014807327686684) (lf 5972877333) (lf 5972877333)) (node (lf 9076626847213796245654) (lf 1035930176393625658) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454570708) (lf 6493992579054663139336) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3359031) (lf 999906875724562464) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 1116992771199516712) (lf 6375596055) (lf 6375596055)) (node (lf 12953567408) (lf 1035945569556414550) (lf 12953567408) (lf 12953567408)) (node (lf 6913040483) (lf 6051225687487578062860) (lf 6913040483) (lf 6913040483)) (node (lf 3408249) (lf 8781532985775163473976) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630683653) (lf 1008906381149601846) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702001000833034) (lf 1026915280557473836) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 112713566560397) (lf 134701314785312) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 936839987327189012) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 123154631475296) (lf 1695903) (lf 1695903)) (node (lf 97318457409680) (lf 8412580088802280210486) (lf 97318457409680) (lf 97318457409680)) (node (lf 9003002018649834406084) (lf 630578715964833800) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326221) (lf 7969849206241004863510) (lf 3326221) (lf 3326221))) (node (node (lf 5973155849) (lf 8486457122796149047324) (lf 5973155849) (lf 5973155849)) (node (lf 8120639529) (lf 1008911878103760960) (lf 8120639529) (lf 8120639529)) (node (lf 999920078253801626) (lf 7305703361494888349704) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260743) (lf 7305703376888051138596) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 1026937269984591912) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 1026943868799320160) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789605) (lf 909804095509102604) (lf 15369789605) (lf 15369789605)) (node (lf 963856091493089308) (lf 7969930293024530235454) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 1630343) (lf 105562176995392) (lf 1630343) (lf 1630343)) (node (lf 1351106279510409228) (lf 8486340042399976734772) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 1103492970386636836) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 1071957873766367252) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 136348502573176) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 963870384271835190) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 828737101985120264) (lf 135804250415255) (lf 135804250415255)) (node (lf 3440925) (lf 936833390257373210) (lf 3440925) (lf 3440925))) (node (node (lf 120409073901723) (lf 1008892086894460956) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 112158642667596) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 7969876220142187741192) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424597) (lf 7969930278730879074340) (lf 3424597) (lf 3424597))) (node (node (lf 88253503491431971867082756) (lf 125352782102568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 134699301371912) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 7969849200743446724620) (lf 16577781959) (lf 16577781959)) (lf 116557292929064)))) (node (node (node (node (lf 548875) (lf 837768496066019380) (lf 548875) (lf 548875)) (node (lf 56628540153895) (lf 8412535047308448284716) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027366537) (lf 1103483073171226636) (lf 14027366537) (lf 14027366537)) (node (lf 1941733) (lf 936833390257324052) (lf 1941733) (lf 1941733))) (node (node (lf 81000834017446539126980612) (lf 116556688949259) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 8486466143189543338036) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771728) (lf 1103483075587145776) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8523735103) (lf 792716001010778134) (lf 8523735103) (lf 8523735103))) (node (node (lf 5838921751) (lf 8043591149838238384156) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091751) (lf 864793390553235514) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901717) (lf 738665108095631368) (lf 8120901717) (lf 8120901717)) (node (lf 3440941) (lf 882806686598234144) (lf 3440941) (lf 3440941))) (node (node (lf 120956816408716) (lf 954862082686615592) (lf 120956816408716) (lf 120956816408716)) (node (lf 105015911309487) (lf 116556689178708) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338129) (lf 936825693675880460) (lf 6510338129) (lf 6510338129)) (node (lf 3408231) (lf 7969849220534656024624) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597587) (lf 98965107228724) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 8412670155297269645356) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698520779) (lf 134704670638100) (lf 14698520779) (lf 14698520779)) (node (lf 62129856716849) (lf 828752495148040212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 119854284357643) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 7527109351664846848054) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1103500668712976446) (lf 14698602707) (lf 14698602707)) (node (lf 3252619) (lf 7969741119849947774998) (lf 3252619) (lf 3252619))) (node (node (lf 3825393673) (lf 7896044218846057807900) (lf 3825393673) (lf 3825393673)) (node (lf 3825655861) (lf 1116994970625966138) (lf 3825655861) (lf 3825655861)) (node (lf 1558297154224275530) (lf 7969732104954111623176) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391803) (lf 1071975465952673824) (lf 3391803) (lf 3391803))) (node (node (lf 14966579355) (lf 1026926274868150312) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 1117010363788755030) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 7010456379322219577356) (lf 15369789603) (lf 15369789603)) (node (lf 3219847) (lf 8191246182614638837816) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 1116992772475125814) (lf 13221568645) (lf 13221568645)) (node (lf 11611234467) (lf 1116987273641852972) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 134703328296992) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 936842186350477332) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 1117018061242564708) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 8412634131997808754742) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854716100) (lf 6124949611188743929864) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3260687) (lf 7674755344256643710998) (lf 3260687) (lf 3260687))) (node (node (lf 32437539397651) (lf 8043744272225569259548) (lf 32437539397651) (lf 32437539397651)) (node (lf 136902151184565) (lf 1035933474928508992) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832853205) (lf 7010591485112017682440) (lf 14832853205) (lf 14832853205)) (node (lf 3195211) (lf 7231979450987862016036) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 1008923970718318632) (lf 15235063971) (lf 15235063971)) (node (lf 11953940561512599404548) (lf 123153758945376) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074083391570215076) (lf 7010501415318493364236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1008892087766876188) (lf 8191327254005001420868) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 9740061023700435124228) (lf 112157702848523) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 864790092018352180) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1103512761596231716) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 972881979022753812) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 810733698323644444) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 1008906379606097974) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976533143) (lf 972852292208459784) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195173) (lf 7453223280784909303834) (lf 3195173) (lf 3195173))) (node (node (lf 8043618172539944263818) (lf 1116978477548830748) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155389082) (lf 963886876006727764) (lf 104466155389082) (lf 104466155389082)) (node (lf 105785658228184424395685918) (lf 7969930263337716285448) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359063) (lf 7305703377987562766374) (lf 3359063) (lf 3359063))) (node (node (lf 125906229436579) (lf 8456634408) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736550504854511622) (lf 1103473177297993736) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076870067985174806694) (lf 82465519747092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 119856096297000)))) (node (node (node (node (lf 1106053) (lf 954862086377865268) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 7084387488397454164012) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1777873) (lf 1103512759985618956) (lf 1777873) (lf 1777873)) (node (lf 15906676909) (lf 96760244731924) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552868493) (lf 1008923970718318603) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 8412724202890844700724) (lf 7449468967) (lf 7449468967)) (node (lf 14027432081) (lf 1103492971191943216) (lf 14027432081) (lf 14027432081)) (node (lf 1040481) (lf 936831191234117654) (lf 1040481) (lf 1040481))) (node (node (lf 819742003734659206) (lf 9150395794262824747036) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669463) (lf 963872583295090746) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043093) (lf 855758700152094728) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244337) (lf 999900278654697504) (lf 3244337) (lf 3244337))) (node (node (lf 2214846491) (lf 98964502642728) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 8412724221582542372950) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025212113) (lf 6051207673089068548108) (lf 123710025212113) (lf 123710025212113)) (node (lf 3342703) (lf 7231979461982978293816) (lf 3342703) (lf 3342703)))) (node (node (node (lf 872488965) (lf 954863185621057590) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 8412679162496524402732) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388921925) (lf 1103472078725873686) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 936838887815544852) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 1026943867054456843) (lf 1695889) (lf 1695889)) (node (lf 62126769446953) (lf 8412553067204515938358) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698569875) (lf 1103512763743715396) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 7674638250666331865110) (lf 3178761) (lf 3178761))) (node (node (lf 3825475605) (lf 864776897878818844) (lf 3825475605) (lf 3825475605)) (node (lf 3825655849) (lf 954868681635692608) (lf 3825655849) (lf 3825655849)) (node (lf 122610379350219) (lf 7305658325498614562824) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277119) (lf 7305658340891777351716) (lf 3277119) (lf 3277119))) (node (node (lf 4362346525) (lf 105561572507688) (lf 4362346525) (lf 4362346525)) (node (lf 13624713411) (lf 1026940570264436826) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 7674539165976971395084) (lf 1859779) (lf 1859779)) (node (lf 85771235426332) (lf 7969930289725995352120) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 882795696314450053) (lf 981886979388424203) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12550758563) (lf 7527091336166825705524) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 134705073340448) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2040053) (lf 936845484885409812) (lf 2040053) (lf 2040053))) (node (node (lf 2214731785) (lf 126452293746699) (lf 2214731785) (lf 2214731785)) (node (lf 12550840499) (lf 918834387998048310) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 7969624018563054534664) (lf 48934106488855) (lf 48934106488855)) (node (lf 3408153) (lf 8781623039076013375510) (lf 3408153) (lf 3408153))) (node (node (lf 85232590831888008332066826) (lf 9150548916650155622428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136352328261812) (lf 1116998269160849472) (lf 136352328261812) (lf 136352328261812)) (node (lf 15101305037) (lf 7969822176946659196936) (lf 15101305037) (lf 15101305037)) (node (lf 3539277) (lf 7969849213937586257956) (lf 3539277) (lf 3539277))) (node (node (lf 12013887651) (lf 119854284357672) (lf 12013887651) (lf 12013887651)) (node (lf 14295867589) (lf 1117018059967430756) (lf 14295867589) (lf 14295867589)) (node (lf 13208400242012121219110) (lf 7969741114352389636108) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 1116978478823964700) (lf 8781650087062056714310) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 221195) (lf 963886874261880843) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 7896125296833490157620) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 1103490771497566246) (lf 16040730831) (lf 16040730831)) (node (lf 16577781975) (lf 999907975236206612) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 1008892084880736284) (lf 12013723795) (lf 12013723795)) (node (lf 134152768102578) (lf 1026920779055136822) (lf 134152768102578) (lf 134152768102578)) (node (lf 8191327264458147414166) (lf 6124994647185017716744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227943) (lf 8191210137324945391642) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 837764092583575592) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 8412724220483030745172) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195679) (lf 675616911396077580) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440987) (lf 7969849215037097885734) (lf 3440987) (lf 3440987))) (node (node (lf 125906229436549) (lf 7084360466799689891884) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430101703) (lf 1103486371437723656) (lf 14430101703) (lf 14430101703)) (node (lf 16644882660) (lf 828744798566531092) (lf 16644882660) (lf 16644882660)) (lf 126452897726504)))) (node (node (node (node (lf 1597573) (lf 981883680853491723) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 7896071249239915102252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972891882010476680) (lf 134701314785300) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 69826572574767) (lf 108856349032468) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6346382602072256233604) (lf 117656804786262) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 1026919678603984948) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1103489673193881656) (lf 5839167571) (lf 5839167571)) (node (lf 991297) (lf 6125057705276382412822) (lf 991297) (lf 991297))) (node (node (lf 7896026205551422750854) (lf 7822239228152575868956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322647) (lf 1008908579568877626) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272277) (lf 936823494652723208) (lf 15101272277) (lf 15101272277)) (node (lf 3424565) (lf 972881979022753824) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 1008906378532012072) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 8486529212276024311894) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095056) (lf 7231799293808627335180) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391859) (lf 7969849224932702535736) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 963870381587218443) (lf 1409392645) (lf 1409392645)) (node (lf 10920724719606218129416) (lf 963864886713696300) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1495239061920104460) (lf 1103490770423824406) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1666396739890462770) (lf 828753594659684372) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302663) (lf 1117015860944044043) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 7527136373262611120182) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531272257522516036) (lf 1103496271471706186) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326217) (lf 7674674279463350894614) (lf 3326217) (lf 3326217))) (node (node (lf 5973155861) (lf 7896161312436369653788) (lf 5973155861) (lf 5973155861)) (node (lf 66524279119913) (lf 981890279399964736) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245001371) (lf 6494019600652427411464) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227973) (lf 7969759141945038684196) (lf 3227973) (lf 3227973))) (node (node (lf 87046201075363972919820304) (lf 112157702848552) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161600707) (lf 1117012562812010586) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542244) (lf 828739301008474124) (lf 195719848542244) (lf 195719848542244)) (node (lf 819740903416971292) (lf 8781623057767711047736) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 581639) (lf 1116994971498381370) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 8412535051706494795828) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 1103483074781839396) (lf 5436465223) (lf 5436465223)) (node (lf 8523817079) (lf 891813885987192852) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 9060728944) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 954863185017077814) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 738665108095533064) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293467) (lf 828746997589868570) (lf 3293467) (lf 3293467))) (node (node (lf 120407194837147) (lf 8412724189696705167388) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629418) (lf 8486511192379956658252) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832738461) (lf 7305766411889671651336) (lf 14832738461) (lf 14832738461)) (node (lf 3293521) (lf 7674737337554715590692) (lf 3293521) (lf 3293521))) (node (node (lf 29140078370853) (lf 123152819290152) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369543813) (lf 126452293828710) (lf 15369543813) (lf 15369543813)) (node (lf 15504007335) (lf 7674638245168773726220) (lf 15504007335) (lf 15504007335)) (lf 100064618266664))) (node (node (node (lf 1269899) (lf 1008922874092453972) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 8043735278220454035508) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 1103503965637296166) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264353848) (lf 1071971067906097172) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 5704425491) (lf 85770363011100) (lf 5704425491) (lf 5704425491)) (node (lf 34638441930791) (lf 100064014762038) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 7674521149379438624776) (lf 1777753) (lf 1777753)) (node (lf 3408169) (lf 972867685371379744) (lf 3408169) (lf 3408169))) (node (node (lf 10477894764999764770828) (lf 1008900880973791272) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823216705591) (lf 1008922873220038740) (lf 69823216705591) (lf 69823216705591)) (node (lf 8265145767599913156766) (lf 747674506507747340) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3514795) (lf 7969930279830390702118) (lf 3514795) (lf 3514795))) (node (node (lf 1026919682161262724) (lf 810742498443296812) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630405) (lf 1103496267042521096) (lf 1630405) (lf 1630405)) (node (lf 16040878251) (lf 999881586956746772) (lf 16040878251) (lf 16040878251)) (lf 8456044555))))) (node (node (node (node (node (lf 286725) (lf 94566456066059) (lf 286725) (lf 286725)) (node (lf 56627600613411) (lf 7527091331768779194412) (lf 56627600613411) (lf 56627600613411)) (node (lf 14564253833) (lf 1103464381473275916) (lf 14564253833) (lf 14564253833)) (node (lf 130857723052202) (lf 855768595756695572) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 42334217805837) (lf 1117009263874179083) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 9150539922645040398388) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 1103492970789290026) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007261) (lf 6789095455934860443670) (lf 2007261) (lf 2007261))) (node (node (lf 1237015) (lf 7527082315773431414812) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 8265006138411358617658) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901719) (lf 6789095448238279049224) (lf 8120901719) (lf 8120901719)) (node (lf 3260715) (lf 828759092217905184) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230797) (lf 94566456066088) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405471) (lf 1035944470044786772) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 882782497342128140) (lf 1843297) (lf 1843297)) (node (lf 3506533) (lf 7969822198936891752496) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335435) (lf 1035926879670681652) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 9150503889449974857772) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500821782538) (lf 134703462531092) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040911055) (lf 747687700647411732) (lf 16040911055) (lf 16040911055))) (node (node (lf 647185) (lf 117657073336406) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1116991671688364084) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1103489673596534846) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 6494001593950499291158) (lf 3187075) (lf 3187075))) (node (node (lf 2214780937) (lf 819740901605031964) (lf 2214780937) (lf 2214780937)) (node (lf 9076653868811560468630) (lf 1035930177333149754) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 6789140484234552836104) (lf 1794139) (lf 1794139)) (node (lf 3408183) (lf 972886377069330464) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 100064014286888) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272048) (lf 1035945570495938646) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504023779) (lf 6125012663782550487052) (lf 15504023779) (lf 15504023779)) (node (lf 3449251) (lf 7453376419664914595896) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 1008906378532012043) (lf 4630814725) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 9150611975841031946284) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849485) (lf 134701985955872) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 972868784883023892) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 125353386180708) (lf 1695919) (lf 1695919)) (node (lf 105564995960976) (lf 8486367065097252634678) (lf 105564995960976) (lf 105564995960976)) (node (lf 1098999269854716114) (lf 5682227753418909384712) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3162383) (lf 7453367393773962166294) (lf 3162383) (lf 3162383))) (node (node (lf 10330573028833030750228) (lf 954848890426392604) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 106115288719541) (lf 8486529200181396406336) (lf 106115288719541) (lf 106115288719541)) (node (lf 990912328639266970) (lf 7969786148149640167432) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293511) (lf 7674638258362913259556) (lf 3293511) (lf 3293511))) (node (node (lf 11208532131) (lf 116555749425192) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1035951067114553440) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497681061) (lf 936825693675978764) (lf 130307497681061) (lf 130307497681061)) (node (lf 981870486713761803) (lf 8191291221909447508030) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1122313) (lf 105561572507659) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 837768494254080052) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1103496268921569316) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 882809985133166612) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456905) (lf 136347898544139) (lf 11879456905) (lf 11879456905)) (node (lf 1387139475112869924) (lf 981884782781349942) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122609976631495) (lf 855758700151996424) (lf 122609976631495) (lf 122609976631495)) (node (lf 3490077) (lf 972862187813208090) (lf 3490077) (lf 3490077))) (node (node (lf 120409073868947) (lf 8486529180390187106332) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 1117004866230616140) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 7969885227341442498568) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473749) (lf 8191291207615796346916) (lf 3473749) (lf 3473749))) (node (node (lf 88255274378863047984037892) (lf 126451354222632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664488512300269574) (lf 1103464381204840456) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 7674737324360576057356) (lf 16577781927) (lf 16577781927)) (lf 116557561364520)))) (node (node (node (node (lf 548883) (lf 864790093561856052) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 819749697698054188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1777861) (lf 1103486371706159116) (lf 1777861) (lf 1777861)) (node (lf 1941709) (lf 972862187813158932) (lf 1941709) (lf 1941709))) (node (node (lf 81000834017453136398098442) (lf 981902372551442443) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 963869283820683316) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 1103486374122078256) (lf 14027448525) (lf 14027448525)) (node (lf 69826438225983) (lf 828744798566613014) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546408279781031942) (lf 8412526031313100505116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 918836587021303866) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967257) (lf 747672307484590088) (lf 8120967257) (lf 8120967257)) (node (lf 3457325) (lf 891813885987192864) (lf 3457325) (lf 3457325))) (node (node (lf 120956816408716) (lf 1008905279020367912) (lf 120956816408716) (lf 120956816408716)) (node (lf 864796144299327662) (lf 1117009264277127252) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332689952801) (lf 972854491231715340) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260783) (lf 7305793455477668479024) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1597603) (lf 98964502642699) (lf 1597603) (lf 1597603)) (node (lf 31339370061861) (lf 954857686519414828) (lf 31339370061861) (lf 31339370061861)) (node (lf 14698537163) (lf 134705073340436) (lf 14698537163) (lf 14698537163)) (node (lf 1657386792661942320) (lf 855774093314916372) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1187975) (lf 1117012563684425818) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 7822257256844736544822) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134467) (lf 1103490773510832196) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 6494019608349008805910) (lf 3318163) (lf 3318163))) (node (node (lf 5972877321) (lf 837755300114546716) (lf 5972877321) (lf 5972877321)) (node (lf 66524279136309) (lf 8486421113790339317824) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224275482) (lf 8191093033839028895752) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440955) (lf 6494001601647080685604) (lf 3440955) (lf 3440955))) (node (node (lf 12819095703) (lf 1035933474257109032) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 8412724223781565628506) (lf 5033730115) (lf 5033730115)) (node (lf 1892579) (lf 7231817308207136849932) (lf 1892579) (lf 1892579)) (node (lf 3416479) (lf 8781541992974418231352) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 100064014286859) (lf 11074117765) (lf 11074117765)) (node (lf 12550774955) (lf 94566456623148) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 134703462531104) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 1071950177184858132) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 125352782102539) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 8486421108292781178934) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 6272523563778688778248) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 7969930271034297679894) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 8265105201110486532124) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565532897460) (lf 1035933475868033088) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832853197) (lf 7305739390291907379208) (lf 14832853197) (lf 14832853197)) (node (lf 3244363) (lf 7305766427282834440228) (lf 3244363) (lf 3244363))) (node (node (lf 11476983971) (lf 117655261069352) (lf 11476983971) (lf 11476983971)) (node (lf 14295802051) (lf 1117015861346893920) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 7305649320498383061004) (lf 1892455) (lf 1892455)) (node (lf 1026906486276390940) (lf 8191264204709729747014) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 9731907717) (lf 1117004865827602443) (lf 9731907717) (lf 9731907717)) (node (lf 130303739125925) (lf 9150449850652492824628) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448523) (lf 1103475378334548006) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 909834881834975252) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 819740897712603164) (lf 3422724115) (lf 3422724115)) (node (lf 1387139475112755220) (lf 1008906380545622070) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804653068439) (lf 999873890375335944) (lf 135804653068439) (lf 135804653068439)) (node (lf 3309861) (lf 7453250302382673575962) (lf 3309861) (lf 3309861))) (node (node (lf 8043618171440365453450) (lf 85770363600924) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816283967642) (lf 9150548947436481200212) (lf 102816283967642) (lf 102816283967642)) (node (lf 105785658223678075989245982) (lf 8191291192222633558024) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424599) (lf 7969786164642314584102) (lf 3424599) (lf 3424599))) (node (node (lf 99517413499013) (lf 136347898544168) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 1103475376321282056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 738672804676943892) (lf 1892581) (lf 1892581)) (lf 123154362794024)))) (node (node (node (node (lf 1138821) (lf 963869285364187188) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 8412553061706957799468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564335753) (lf 134700240912404) (lf 14564335753) (lf 14564335753)) (node (lf 15906480301) (lf 101158828113940) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293049477) (lf 1008923973604081750) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 1008905280094470196) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 1103496269726875696) (lf 123709085556881) (lf 123709085556881)) (node (lf 1040449) (lf 972859988789952534) (lf 1040449) (lf 1040449))) (node (node (lf 963857191810515078) (lf 810733703289798684) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015642841255) (lf 981886980865081402) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272279) (lf 882780298318970888) (lf 15101272279) (lf 15101272279)) (node (lf 3309873) (lf 1071957873766367264) (lf 3309873) (lf 3309873))) (node (node (lf 2214846487) (lf 837769590141796392) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 1008923971792142422) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025179345) (lf 6272568601973985820684) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457393) (lf 7305766438277950718008) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409359877) (lf 954863182198259723) (lf 1409359877) (lf 1409359877)) (node (lf 10920724719606218145828) (lf 8486466138791496826924) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535388921869) (lf 1103478675795738646) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 972867685371379732) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 1035951068658057312) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 8486340043499488362550) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8043744303020015894674) (lf 1103496271203270726) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211529) (lf 7969786155846221561878) (lf 3211529) (lf 3211529))) (node (node (lf 5972959253) (lf 864776898818342940) (lf 5972959253) (lf 5972959253)) (node (lf 8120639543) (lf 954868682575216704) (lf 8120639543) (lf 8120639543)) (node (lf 122610379350171) (lf 7674593206973476683784) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 7969741127546529169444) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 981896874993221672) (lf 6509830173) (lf 6509830173)) (node (lf 14161584323) (lf 1035947769519194202) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 7969687071156861091852) (lf 1859747) (lf 1859747)) (node (lf 810733698323546123) (lf 8191291218610912624696) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 73735) (lf 981886982677020730) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 7822239241346715402292) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 134706147213344) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007269) (lf 972874282441244692) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 136348502524016) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 8412670160794827784246) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 675614712372822024) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522841) (lf 738675003700281370) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957989897410068490) (lf 963856090620674076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 8412670172889455689804) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 8191183105831576469512) (lf 15101304989) (lf 15101304989)) (node (lf 3178833) (lf 7305793448880598712356) (lf 3178833) (lf 3178833))) (node (node (lf 15235113123) (lf 119855223881768) (lf 15235113123) (lf 15235113123)) (node (lf 15369609413) (lf 125352782200932) (lf 15369609413) (lf 15369609413)) (node (lf 13208400238163494748198) (lf 7453250294686092181516) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 85770362912779) (lf 8781623070961850581072) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 352267) (lf 963886877818667092) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 9150503893848021368884) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 1103492970520854566) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 936859778536783892) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 1026906483658653724) (lf 14161207443) (lf 14161207443)) (node (lf 134152566751396) (lf 1035927977370370102) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798002144061571222) (lf 6493929528659879837704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309863) (lf 747687700647411744) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 864785690750451752) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956091) (lf 8486511196778003169364) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025162959) (lf 693631310173995020) (lf 123710025162959) (lf 123710025162959)) (node (lf 3539291) (lf 7305793449980110340134) (lf 3539291) (lf 3539291))) (node (node (lf 810742502000967812) (lf 7822230229749414133804) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503909063) (lf 1103489669972656136) (lf 15503909063) (lf 15503909063)) (node (lf 16040960171) (lf 855766396733407252) (lf 16040960171) (lf 16040960171)) (lf 126453166161960)))) (node (node (node (node (lf 1204359) (lf 981883684142137396) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 8412580083304722071596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 134701985955860) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 111055640723476) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7526974222789667537028) (lf 117655261069323) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 9150611980239078457396) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1103490772705525816) (lf 6107603027) (lf 6107603027)) (node (lf 925793) (lf 6272631657866327261206) (lf 925793) (lf 925793))) (node (node (lf 2214780949) (lf 7896026204447548293148) (lf 2214780949) (lf 2214780949)) (node (lf 135801968320663) (lf 8486529196882861523002) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930389) (lf 972852292208558088) (lf 136904298930389) (lf 136904298930389)) (node (lf 3473717) (lf 999903577189629984) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 1026920777309929512) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 1026938370301657174) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958062288) (lf 7453160222693544607756) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506547) (lf 8191210153817619808312) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483134469) (lf 963870385144250422) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 8265123224305089069100) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 1103496267982045206) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023669) (lf 855775192826560532) (lf 2023669) (lf 2023669))) (node (node (lf 1433735) (lf 1117015862219309152) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 7822284278442500816950) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522515988) (lf 1103512764146368586) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178765) (lf 7969822184643240591382) (lf 3178765) (lf 3178765))) (node (node (lf 3825475593) (lf 8043735265026314502172) (lf 3825475593) (lf 3825475593)) (node (lf 8120639541) (lf 981890280339488832) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 7969759126551875895304) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162439) (lf 8191120070829955956772) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 112158642372648) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 8486529217773582450784) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 855760899175350284) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 837755301926486044) (lf 8781650079365475319864) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1122439) (lf 1035933476472012864) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 8486322028001467220020) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1103486373316771876) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 936849882931986452) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 8456634379) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 8265105215404137693238) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 747672307484491784) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326235) (lf 855768595756744730) (lf 3326235) (lf 3326235))) (node (node (lf 120407060603027) (lf 8486511165991677591580) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 1035940071998275660) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 7969849198544423469064) (lf 1826911) (lf 1826911)) (node (lf 3342673) (lf 7969885242734605287460) (lf 3342673) (lf 3342673))) (node (node (lf 55528357437477) (lf 123153758814248) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311429) (lf 1117019159881777254) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 7969786150348663422988) (lf 16577847527) (lf 16577847527)) (lf 102263909990440))) (node (node (node (lf 1400971) (lf 1026937272333533268) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 8265096207105371308084) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 1103512761730449446) (lf 16040714439) (lf 16040714439)) (node (lf 16712130745) (lf 999917870841004052) (lf 16712130745) (lf 16712130745))) (node (node (lf 3557007381) (lf 6641602571436743295004) (lf 3557007381) (lf 3557007381)) (node (lf 34638307581975) (lf 1116992771602710582) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 7969669054559328321544) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457321) (lf 792724797103849504) (lf 3457321) (lf 3457321))) (node (node (lf 1279039888305635348) (lf 1026915279751708712) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823216705567) (lf 8486529211176512684116) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708973726) (lf 765688905285664780) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3375461) (lf 8191327237512327004198) (lf 3375461) (lf 3375461))) (node (node (lf 8412526040113556504708) (lf 9150395803058917769260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564335815) (lf 1103500665089097736) (lf 14564335815) (lf 14564335815)) (node (lf 16040681643) (lf 84664543035412) (lf 16040681643) (lf 16040681643)) (lf 918828887084204043))))) (node (node (node (node (node (lf 548869) (lf 819754097288069172) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 7822239236948668891180) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630345) (lf 1103473177566429196) (lf 1630345) (lf 1630345)) (node (lf 129757540335786) (lf 882790193923571732) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 80999653353768227677749252) (lf 1117009265149542484) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 954862085505450036) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 1103503965905731626) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1941725) (lf 7010456384819777716246) (lf 1941725) (lf 1941725))) (node (node (lf 3691241495) (lf 7822230220953321111580) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957927) (lf 8412580091001303466042) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 7010456377123196321800) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309867) (lf 972874282441244704) (lf 3309867) (lf 3309867))) (node (node (lf 10537353356) (lf 819754091852234792) (lf 10537353356) (lf 10537353356)) (node (lf 106115691372719) (lf 1035944470984310868) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018385) (lf 891789696731086860) (lf 53332690018385) (lf 53332690018385)) (node (lf 3539301) (lf 8781478938181588418608) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597579) (lf 98965107114036) (lf 1597579) (lf 1597579)) (node (lf 31339370061863) (lf 918828890439909420) (lf 31339370061863) (lf 31339370061863)) (node (lf 12175256455500754599946) (lf 134703730999316) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 765702099425329172) (lf 16040911023) (lf 16040911023))) (node (node (lf 647215) (lf 1008926169741606923) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 98964503134260) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1103490773108179006) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 7305658333195195957270) (lf 3195139) (lf 3195139))) (node (node (lf 3825475607) (lf 819740902544556060) (lf 3825475607) (lf 3825475607)) (node (lf 1515577) (lf 1116994970223247418) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 7231862342004387381256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424567) (lf 972891874627551264) (lf 3424567) (lf 3424567))) (node (node (lf 10671579287) (lf 864793387331960872) (lf 10671579287) (lf 10671579287)) (node (lf 12953518256) (lf 1117010363386036310) (lf 12953518256) (lf 12953518256)) (node (lf 1876195) (lf 6272586616372495335436) (lf 1876195) (lf 1876195)) (node (lf 3539321) (lf 7674737348549831868472) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9463472261) (lf 1008906381418037302) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 1026915281496997932) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 134702522892320) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 999890383049900052) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581133446) (lf 125351842578443) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995944592) (lf 864791191529979958) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098997070630109380) (lf 630578716770140168) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211535) (lf 7674728322658879438870) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 9150539909450900865052) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 1026926275673751616) (lf 136901614297269) (lf 136901614297269)) (node (lf 999919527894007962) (lf 8191147077034557440008) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3342663) (lf 7969786163542802956324) (lf 3342663) (lf 3342663))) (node (node (lf 11476967587) (lf 1117009263874179112) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021381) (lf 1035951068054077536) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676901) (lf 972854491231813644) (lf 15906676901) (lf 15906676901)) (node (lf 981870490002604060) (lf 8191327250706466537534) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 2751537157) (lf 1026932874287022156) (lf 2751537157) (lf 2751537157)) (node (lf 97318390292621) (lf 8265006135112823734324) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1103500666968145956) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 891817184522125332) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940553) (lf 136348771008632) (lf 14026940553) (lf 14026940553)) (node (lf 1387139475112869908) (lf 8412724203990356328502) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122609976631447) (lf 882780298318872584) (lf 122609976631447) (lf 122609976631447)) (node (lf 3522845) (lf 6272631660065350516762) (lf 3522845) (lf 3522845))) (node (node (lf 6862900449933387776138) (lf 1026906485403975708) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155454634) (lf 8265105231896812109908) (lf 104466155454634) (lf 104466155454634)) (node (lf 105784551419033653416149022) (lf 8191246156226359771144) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490133) (lf 8191327236412815376420) (lf 3490133) (lf 3490133))) (node (node (lf 99517413499043) (lf 126452293746728) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736546106338197510) (lf 134699301470216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 8781559983183671934988) (lf 15503777959) (lf 15503777959)) (lf 117656804573224)))) (node (node (node (node (lf 548899) (lf 918833285130780683) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 9150404810258172526636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564237449) (lf 1103490769752735756) (lf 14564237449) (lf 14564237449)) (node (lf 1941677) (lf 90162369658900) (lf 1941677) (lf 1941677))) (node (node (lf 86321394720901) (lf 981902375839809622) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449468971) (lf 963869284760207412) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 1103489672657010736) (lf 15101206735) (lf 15101206735)) (node (lf 1040505) (lf 855766396733489174) (lf 1040505) (lf 1040505))) (node (node (lf 118209782145171) (lf 8486313007608072929308) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505339063) (lf 954865383100809274) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509781) (lf 792708304429383688) (lf 123709622509781) (lf 123709622509781)) (node (lf 3506477) (lf 936849882931986464) (lf 3506477) (lf 3506477))) (node (node (lf 14765236364) (lf 98963563118632) (lf 14765236364) (lf 14765236364)) (node (lf 864796144299327646) (lf 8412697199984778100822) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510288977) (lf 999876089398591500) (lf 6510288977) (lf 6510288977)) (node (lf 3285391) (lf 8781541988576371720240) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 837769595577647158) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 9150539918246993887276) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043708269824413548682) (lf 134706147213332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 882795691481792532) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 119856096591962) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 7896044233139708969014) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 1103496271069052996) (lf 14430134419) (lf 14430134419)) (node (lf 3350935) (lf 6789194535126662774806) (lf 3350935) (lf 3350935))) (node (node (lf 5973155863) (lf 837755301054070812) (lf 5973155863) (lf 5973155863)) (node (lf 35737953558569) (lf 918839884616663104) (lf 35737953558569) (lf 35737953558569)) (node (lf 1558297154224209946) (lf 6494001586253917896712) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506491) (lf 6789149506826970382372) (lf 3506491) (lf 3506491))) (node (node (lf 14966579351) (lf 105560632983592) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 1008926170815397978) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 7305604284502109274124) (lf 15504007363) (lf 15504007363)) (node (lf 3383707) (lf 8191264197013148352568) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 954865381221548043) (lf 13221601413) (lf 13221601413)) (node (lf 11745452195) (lf 1116987274044571692) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 134704133701664) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 828759092217905172) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 126452897808486) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 918834387058524214) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 6493884492663606050824) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 8191291199919214952470) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 8412679153700431380508) (lf 50031738740763) (lf 50031738740763)) (node (lf 136351858475188) (lf 1116998268758130752) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832853149) (lf 7453313342881852227592) (lf 14832853149) (lf 14832853149)) (node (lf 3342667) (lf 7453340379872779288612) (lf 3342667) (lf 3342667))) (node (node (lf 12013854883) (lf 117656200593448) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 1035953266137808996) (lf 15369543875) (lf 15369543875)) (node (lf 56631493189671) (lf 7969732107153134878732) (lf 56631493189671) (lf 56631493189671)) (node (lf 1035913685531148316) (lf 8781560015069509140550) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 79174032212100) (lf 1117004867103031372) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390243469) (lf 864790092957876276) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 1103478676869480486) (lf 14027448519) (lf 14027448519)) (node (lf 16712130775) (lf 936856480001851412) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812127763) (lf 954848888546983964) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 8486529194683838267446) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 675614713043927048) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162407) (lf 7010591495007622332442) (lf 3162407) (lf 3162407))) (node (node (lf 8043618172539877081226) (lf 1116978477951549468) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 963886876946251860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195735) (lf 8191327221019652587528) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490135) (lf 8191147093527231856678) (lf 3490135) (lf 3490135))) (node (node (lf 125906229502117) (lf 6715425585324827770924) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893165251) (lf 1103478674856214536) (lf 13893165251) (lf 13893165251)) (node (lf 2040039) (lf 747680004065902612) (lf 2040039) (lf 2040039)) (lf 123151745089547)))) (node (node (node (node (lf 1204357) (lf 963869282075574283) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 837764097147093036) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712265) (lf 16441933844) (lf 1712265) (lf 1712265)) (node (lf 1957999) (lf 104457765650452) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 1035945571099918422) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 9150593965840568942644) (lf 11879702699) (lf 11879702699)) (node (lf 15101206673) (lf 1103500667773452336) (lf 15101206673) (lf 15101206673)) (node (lf 991345) (lf 999881586956828694) (lf 991345) (lf 991345))) (node (node (lf 963870385950048390) (lf 6863008536317934354460) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100617327796375) (lf 981886981804605498) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930391) (lf 891787497707929608) (lf 136904298930391) (lf 136904298930391)) (node (lf 3375413) (lf 882809985133166624) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 864791188308672552) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 9150593984532266614870) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 6493929530858903093260) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3482023) (lf 7453340390867895566392) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 954863185889493046) (lf 2483101701) (lf 2483101701)) (node (lf 10920724715757726105608) (lf 963864885774172204) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 42336231399437) (lf 1103483073842315286) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 999889283538255892) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 123154362925152) (lf 1433739) (lf 1433739)) (node (lf 91882494649641645491191824) (lf 837769593765707830) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 46734814781461) (lf 1103500669249847366) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 7010591492808599076886) (lf 3227913) (lf 3227913))) (node (node (lf 3825377289) (lf 8412634117704157593628) (lf 3825377289) (lf 3825377289)) (node (lf 4362543157) (lf 963875880890449984) (lf 4362543157) (lf 4362543157)) (node (lf 122610245066955) (lf 7969741112153366380552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 8191102056431446442020) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777233) (lf 1026932871938015272) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235326147) (lf 1117012562409291866) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 738667307118886924) (lf 1876069) (lf 1876069)) (node (lf 810733704162213916) (lf 8781587028970692018232) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 188423) (lf 1008908580441292858) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 7896026217641687826484) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1103473179177041956) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 855785088431357972) (lf 2007253) (lf 2007253))) (node (node (lf 5435957257) (lf 136347495825419) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 8486457137089800208438) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 693629111150739464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195163) (lf 747682203089240090) (lf 3195163) (lf 3195163))) (node (node (lf 87421711769747) (lf 8265123215508996046876) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576115755) (lf 9150539935839179931724) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832804045) (lf 8781478916191355863048) (lf 14832804045) (lf 14832804045)) (node (lf 3211601) (lf 7969876235535350530084) (lf 3211601) (lf 3211601))) (node (node (lf 1351717) (lf 1026943867054456872) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 1117018060370149476) (lf 15369674949) (lf 15369674949)) (node (lf 16040911075) (lf 7969759128750899150860) (lf 16040911075) (lf 16040911075)) (lf 98965106622504))) (node (node (node (lf 614411) (lf 981901273039798283) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 918833288486420532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 1103496269055787046) (lf 14966972619) (lf 14966972619)) (node (lf 16577650871) (lf 972891874627551252) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 1035913683047612444) (lf 14161240211) (lf 14161240211)) (node (lf 134152768102564) (lf 1035927978309894198) (lf 134152768102564) (lf 134152768102564)) (node (lf 9076770979996205891734) (lf 6789077433839769534472) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326247) (lf 792723697592205344) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 954857684640038952) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956087) (lf 1008922872280514644) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025162911) (lf 76967961591820) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277151) (lf 7969885243834116915238) (lf 3277151) (lf 3277151))) (node (node (lf 1026919682631049378) (lf 7896017206044386557996) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486466157489704943750) (lf 1103490769484300296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906463915) (lf 936831191234035732) (lf 15906463915) (lf 15906463915)) (lf 9060614184)))) (node (node (node (node (lf 1335431) (lf 1008905281637974068) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 8486367059599694495788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 134702522892308) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503521126143398363182) (lf 114354578259988) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7527046280383705464964) (lf 1117010364661170262) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 1026919679543509044) (lf 11745452199) (lf 11745452199)) (node (lf 5704933443) (lf 1103496270263746616) (lf 5704933443) (lf 5704933443)) (node (lf 925761) (lf 6493992586751244533782) (lf 925761) (lf 925761))) (node (node (lf 1543675913) (lf 8264961085922410414108) (lf 1543675913) (lf 1543675913)) (node (lf 9076653869361651925158) (lf 9150611983537613340730) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 6125057697579801018376) (lf 16711885013) (lf 16711885013)) (node (lf 3506485) (lf 936856480001851424) (lf 3506485) (lf 3506485))) (node (node (lf 6375596059) (lf 1035927976698888232) (lf 6375596059) (lf 6375596059)) (node (lf 106115624272048) (lf 9150611998930776129622) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709823844560) (lf 7674521151578461880332) (lf 123709823844560) (lf 123709823844560)) (node (lf 3252619) (lf 8781505964177399201848) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 981884780365135883) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 981879284283686956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 1103500666028621846) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 882796790993436692) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 123154363039840) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 7896071254737473241142) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531270608053633044) (lf 1103512764549021776) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195149) (lf 8191183113528157863958) (lf 3195149) (lf 3195149))) (node (node (lf 5972959241) (lf 8265096193911231774748) (lf 5972959241) (lf 5972959241)) (node (lf 4362543145) (lf 1008911877164236864) (lf 4362543145) (lf 4362543145)) (node (lf 999920078253867210) (lf 6789194527430081380360) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211591) (lf 6789194542823244169252) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 963886874261880872) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1026943867859796064) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 882782497342226444) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 954848892238331932) (lf 7969876249829001691198) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1237127) (lf 105562176880704) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 819754095744565300) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1103489671851704356) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 972878680487821332) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 9329164400) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 8412679167994082541622) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 765686706262409224) (lf 122610110881943) (lf 122610110881943)) (node (lf 3375389) (lf 882790193923620890) (lf 3375389) (lf 3375389))) (node (node (lf 120409073885339) (lf 1008892085954936860) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414162721943142426) (lf 1035940072937799756) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 8191210127429340741640) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375445) (lf 8191246171619522560036) (lf 3375445) (lf 3375445))) (node (node (lf 55528894308389) (lf 125351842578472) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182341) (lf 136347898544240) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 8191183108030599725068) (lf 16040911047) (lf 16040911047)) (lf 105562176487464))) (node (node (node (lf 1663115) (lf 1035944471588290644) (lf 1663115) (lf 1663115)) (node (lf 1062946280693858444) (lf 8412670159695316156468) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 1103478677137915946) (lf 16040845519) (lf 16040845519)) (node (lf 16711884985) (lf 1071975465952673812) (lf 16711884985) (lf 16711884985))) (node (node (lf 5704491029) (lf 7822194192156302082076) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407855654) (lf 7527136375461634375738) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 8191029983444245594120) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522857) (lf 828753594659684384) (lf 3522857) (lf 3522857))) (node (node (lf 1279039888305635340) (lf 1035922479140667432) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96111964126363120197550110) (lf 1026937270790029396) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708908190) (lf 792710503452540940) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391845) (lf 7969786166841337839658) (lf 3391845) (lf 3391845))) (node (node (lf 1026919682631049348) (lf 810742499382820908) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1712327) (lf 1103503963624030216) (lf 1712327) (lf 1712327)) (node (lf 15235375275) (lf 738675003700232212) (lf 15235375275) (lf 15235375275)) (lf 1008900880973791243))))) (node (node (node (node (node (lf 286731) (lf 819754097556504628) (lf 286731) (lf 286731)) (node (lf 56628003282983) (lf 7896026213243641315372) (lf 56628003282983) (lf 56628003282983)) (node (lf 1712325) (lf 1103478675124649996) (lf 1712325) (lf 1712325)) (node (lf 130857051963562) (lf 891797393312530452) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 81000833945388945089052676) (lf 116557293273172) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 8412679166894570913844) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540220432) (lf 1103512761998884906) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16376496348) (lf 738672804677025814) (lf 16376496348) (lf 16376496348))) (node (node (lf 5838725143) (lf 7896017197248293535772) (lf 5838725143) (lf 5838725143)) (node (lf 101717107957911) (lf 8486367067296275890234) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 7969687068957837836296) (lf 6510288981) (lf 6510288981)) (node (lf 3375405) (lf 855785088431357984) (lf 3375405) (lf 3375405))) (node (node (lf 14765236378) (lf 864790088797028392) (lf 14765236378) (lf 14765236378)) (node (lf 106115691372703) (lf 1117009263874408532) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018337) (lf 909804095509004300) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359079) (lf 7305766433879904206896) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335443) (lf 98963563118603) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 8265096202707324796972) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980291) (lf 134704133701652) (lf 13758980291) (lf 13758980291)) (node (lf 131407076245678) (lf 792723697592205332) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81605370723245044590002182) (lf 1008926172627337306) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 1116991672091082804) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1103496270666399806) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 7674593214670058078230) (lf 3227907) (lf 3227907))) (node (node (lf 5972959255) (lf 7084387479601361141788) (lf 5972959255) (lf 5972959255)) (node (lf 31339772813353) (lf 102263038017594) (lf 31339772813353) (lf 31339772813353)) (node (lf 50033349713947) (lf 7305649318299359805448) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359035) (lf 999917870841004064) (lf 3359035) (lf 3359035))) (node (node (lf 12819095707) (lf 102262098051112) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 117656200806486) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 6789095450437302304780) (lf 15369789635) (lf 15369789635)) (node (lf 3187075) (lf 7969885253729721565240) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 1026920779659116598) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 1035922479812231212) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 134702925594656) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 828755793682972692) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 1117018059967332363) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 864791192469504054) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 6051162634893771505672) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3244303) (lf 7969885235038023893014) (lf 3244303) (lf 3244303))) (node (node (lf 32437673631771) (lf 954848891365916700) (lf 32437673631771) (lf 32437673631771)) (node (lf 136902151184567) (lf 1026926276613275712) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 8781442887394336833544) (lf 15101305051) (lf 15101305051)) (node (lf 3162443) (lf 8191183121224739258404) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 116556688949288) (lf 12013838499) (lf 12013838499)) (node (lf 11953868503918561476612) (lf 1117015860944175200) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15369543845) (lf 6493992581253686394892) (lf 15369543845) (lf 15369543845)) (node (lf 1008892084880637963) (lf 8191291225207982391364) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 2751602697) (lf 1026932871938015243) (lf 2751602697) (lf 2751602697)) (node (lf 130304007577771) (lf 8412580087702768582708) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 1103503965503078436) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 936853181466918932) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 774704900767809564) (lf 14027202705) (lf 14027202705)) (node (lf 11363446580124630417428) (lf 8486511180285328752694) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804653068487) (lf 936823494652624904) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277089) (lf 7010501423015074758682) (lf 3277089) (lf 3277089))) (node (node (lf 8043492070650799079562) (lf 1035913684658733084) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454618) (lf 8412679184486756958292) (lf 104466155454618) (lf 104466155454618)) (node (lf 105785658228184424664121374) (lf 7969903241739952013320) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3539285) (lf 6789194543922755797030) (lf 3539285) (lf 3539285))) (node (node (lf 125905692565667) (lf 136347495825448) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504384708614) (lf 1103472077786349576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941351) (lf 693636807732150292) (lf 135805726941351) (lf 135805726941351)) (lf 117657073008680)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954862086109429812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 819749698637578284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613961) (lf 1103496267310956556) (lf 1613961) (lf 1613961)) (node (lf 15906676941) (lf 91262015504404) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293082253) (lf 1008923973335646294) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 981883683269722164) (lf 4228243495) (lf 4228243495)) (node (lf 15101206733) (lf 1103490772168654896) (lf 15101206733) (lf 15101206733)) (node (lf 1040497) (lf 891795194289324054) (lf 1040497) (lf 1040497))) (node (node (lf 118209782210711) (lf 810733702350274588) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 954865384040333370) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 828737101985218568) (lf 14564384981) (lf 14564384981)) (node (lf 3522861) (lf 972878680487821344) (lf 3522861) (lf 3522861))) (node (node (lf 1302559) (lf 1116991671687872552) (lf 1302559) (lf 1302559)) (node (lf 864796144299262110) (lf 981902374967394390) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332287299617) (lf 1071933684510261260) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309935) (lf 7969930285327948841008) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1089541) (lf 864791193073483830) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 954857687458938924) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 134700240994326) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 891802890870751252) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 1026943869403299936) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 8264979114614571089974) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 1103500669115629636) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 7010555464011580047382) (lf 3482023) (lf 3482023))) (node (node (lf 2214764553) (lf 8486367050803601473564) (lf 2214764553) (lf 2214764553)) (node (lf 4362543159) (lf 918839885556187200) (lf 4362543159) (lf 4362543159)) (node (lf 1558295504352788506) (lf 6789149491433807593480) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522875) (lf 7010510435711887654948) (lf 3522875) (lf 3522875))) (node (node (lf 14966841503) (lf 1116998268757737512) (lf 14966841503) (lf 14966841503)) (node (lf 6644359235) (lf 1026940569324912730) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 7453178237092054122508) (lf 15504007331) (lf 15504007331)) (node (lf 9060024331) (lf 8781560007372927746104) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 13221798021) (lf 963872584167505978) (lf 13221798021) (lf 13221798021)) (node (lf 12550791339) (lf 6863008549512073887796) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 134704670638112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1108019663920054450) (lf 855780690384781332) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957261) (lf 126451354222603) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 9150503894947532996662) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 7674476113383164837896) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277079) (lf 8191327228716233981974) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 8486466129995403804700) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136352328261814) (lf 105561572900928) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 7674674271766769500168) (lf 15101305045) (lf 15101305045)) (node (lf 3490125) (lf 7674701308757696561188) (lf 3490125) (lf 3490125))) (node (node (lf 15235080355) (lf 1008926169741606952) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 1035953267077333092) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 8191093036038052151308) (lf 61029808136231) (lf 61029808136231)) (node (lf 85769423388683) (lf 7969930297422576746566) (lf 85769423388683) (lf 85769423388683)))) (node (node (node (lf 106507) (lf 963886877550231636) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 7822338320538517733428) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 1103489671985922086) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 936857579513495572) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 981870486713860124) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319140) (lf 1026920778115612726) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061571270) (lf 6051207670890045292552) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211559) (lf 8191183115727181119514) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 819749693805658152) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 981901275455766612) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 8781623031379431981064) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359067) (lf 7969822193439333613606) (lf 3359067) (lf 3359067))) (node (node (lf 125905692565637) (lf 6862999537914772619308) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430036163) (lf 1103483072902791176) (lf 14430036163) (lf 14430036163)) (node (lf 2040037) (lf 765694402843820052) (lf 2040037) (lf 2040037)) (lf 125353386082344)))) (node (node (node (node (lf 1335429) (lf 963869285632622644) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 7822284272944942678060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1777801) (lf 134701180551188) (lf 1777801) (lf 1777801)) (node (lf 69826572574823) (lf 107756703186964) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112711552966797) (lf 117655261069319) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 1008905281033994292) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1103512762401538096) (lf 1728595) (lf 1728595)) (node (lf 991329) (lf 1071939182068498454) (lf 991329) (lf 991329))) (node (node (lf 963870386419851398) (lf 7084369465202851627036) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015642742935) (lf 1008908578629353530) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 909801896485847048) (lf 16711885015) (lf 16711885015)) (node (lf 3391797) (lf 936853181466918944) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 954863182198259752) (lf 6375612447) (lf 6375612447)) (node (lf 35738356228145) (lf 1008923972731666518) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709958095064) (lf 6789077436038792790028) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359091) (lf 7674701319752812838968) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 963870384875814966) (lf 4630585349) (lf 4630585349)) (node (lf 10920724719606218145800) (lf 9150548925446248644652) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535388872717) (lf 1103489670912180246) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 792724797103849492) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 123152819290123) (lf 1695883) (lf 1695883)) (node (lf 91882494649641645491159056) (lf 837769594705231926) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48933972254741) (lf 1103512763877933126) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 7305739397988488773654) (lf 3293449) (lf 3293449))) (node (node (lf 5972860937) (lf 8486421093999130017820) (lf 5972860937) (lf 5972860937)) (node (lf 3825639465) (lf 963875881829974080) (lf 3825639465) (lf 3825639465)) (node (lf 122610245066907) (lf 8191102041038283653128) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195205) (lf 7453250307880231714852) (lf 3195205) (lf 3195205))) (node (node (lf 6510092321) (lf 1035940071326973992) (lf 6510092321) (lf 6510092321)) (node (lf 13624729795) (lf 119855224062042) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542276) (lf 747674506507845644) (lf 195719848542276) (lf 195719848542276)) (node (lf 819740897712504843) (lf 8191327247407931654200) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 319495) (lf 102262098051083) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 8264961099116549947444) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1103478676735262756) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 882806686598234132) (lf 2007221) (lf 2007221))) (node (node (lf 3288604689) (lf 136348770959472) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 954863184077553718) (lf 12550856883) (lf 12550856883)) (node (lf 103367511405016791359471638) (lf 74768938336264) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277083) (lf 792718200034033690) (lf 3277083) (lf 3277083))) (node (node (lf 102815008792731) (lf 981870489130188828) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 9150548943038434689100) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 7231979435594699227144) (lf 14832803997) (lf 14832803997)) (node (lf 3244369) (lf 8191237164420267802660) (lf 3244369) (lf 3244369))) (node (node (lf 55528088969251) (lf 1035951066443415592) (lf 55528088969251) (lf 55528088969251)) (node (lf 14295801989) (lf 1117019159479058534) (lf 14295801989) (lf 14295801989)) (node (lf 15504007367) (lf 8191120057635816423436) (lf 15504007367) (lf 15504007367)) (lf 98965375057960))) (node (node (node (lf 1155211) (lf 1008922871206674443) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907620) (lf 7896161325630509187124) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 1103500667102363686) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 999913472794427412) (lf 2039929) (lf 2039929))) (node (node (lf 945853788618670227) (lf 85769423487004) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1499191) (lf 1116992771199991862) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 7305586267904576503816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3375401) (lf 828752495148040224) (lf 3375401) (lf 3375401))) (node (node (lf 18143888187405) (lf 981879282806915112) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148527) (lf 9150593983432754987092) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708973774) (lf 738667307118788620) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3318163) (lf 7969903258232626429990) (lf 3318163) (lf 3318163))) (node (node (lf 1026915284114751620) (lf 8264952087519248678956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564253893) (lf 1103492968507588616) (lf 14564253893) (lf 14564253893)) (node (lf 16040878283) (lf 972859988789870612) (lf 16040878283) (lf 16040878283)) (lf 136348770959400)))) (node (node (node (node (lf 1597575) (lf 1026919677798285323) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 864785693971841068) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 134702925594644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332299202606) (lf 118753161642004) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7527046286980976582794) (lf 117656804900950) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 1035926877858742324) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1103500668310323256) (lf 6107619411) (lf 6107619411)) (node (lf 794689) (lf 6789140491931134230550) (lf 794689) (lf 794689))) (node (node (lf 3825393685) (lf 8412535038512355262492) (lf 3825393685) (lf 3825393685)) (node (lf 9076653869361651925142) (lf 1026922978078392378) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950553) (lf 6272631650169745866760) (lf 16711950553) (lf 16711950553)) (node (lf 3522869) (lf 972885277557686304) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 100063074762792) (lf 4228112407) (lf 4228112407)) (node (lf 12953567416) (lf 1026938371241181270) (lf 12953567416) (lf 12953567416)) (node (lf 1859683) (lf 7969669056758351577100) (lf 1859683) (lf 1859683)) (node (lf 3375481) (lf 7305793459875714990136) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483200005) (lf 981884783653765174) (lf 2483200005) (lf 2483200005)) (node (lf 10994466657705893576714) (lf 8412724198492798189612) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849541) (lf 134701180551200) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007251) (lf 891803990382395412) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 123153758814219) (lf 1433759) (lf 1433759)) (node (lf 105564995961004) (lf 8265006136212335362102) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531272257522401300) (lf 1103512765085892696) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244301) (lf 8781478923887937257494) (lf 3244301) (lf 3244301))) (node (node (lf 5973155873) (lf 8412670146501176623132) (lf 5973155873) (lf 5973155873)) (node (lf 8120705081) (lf 9150593972437638709312) (lf 8120705081) (lf 8120705081)) (node (lf 999920078253867162) (lf 7010555456314998652936) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227975) (lf 7231916400593078714404) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 1008922871206674472) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 9150612004428334268512) (lf 1613893) (lf 1613893)) (node (lf 195719848296484) (lf 891789696731185164) (lf 195719848296484) (lf 195719848296484)) (node (lf 963856087935844363) (lf 7969885257028256448574) (lf 963856087935844363) (lf 963856087935844363)))) (node (node (node (lf 1368199) (lf 105560632983563) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 819754096684089396) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1103490771363348516) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 999900278654697492) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 136347898544135) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 963870383332311094) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 792708304429285384) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391773) (lf 891797393312579610) (lf 3391773) (lf 3391773))) (node (node (lf 102815008776339) (lf 9150593952646429409308) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 1117004865827897420) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 8781505937789120135176) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391829) (lf 8781559996377811468324) (lf 3391829) (lf 3391829))) (node (node (lf 55528894341157) (lf 1117018059967332392) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 1103458883646619656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 7453340366678639755276) (lf 16040911015) (lf 16040911015)) (lf 112159246352424))) (node (node (node (lf 1155085) (lf 116557293158484) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8486457135990288580660) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 1103489672254357546) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1121531563521802424) (lf 6051225692985136201750) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5704687637) (lf 8412490002516081475612) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730989123407855638) (lf 7822284280641524072506) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 693629111553441800) (lf 5973401685) (lf 5973401685)) (node (lf 3195179) (lf 972868784883023904) (lf 3195179) (lf 3195179))) (node (node (lf 1279038238836817932) (lf 94565516541992) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405495) (lf 9150611997831264501844) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926440472734) (lf 828739301008375820) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424613) (lf 7010591507102250238000) (lf 3424613) (lf 3424613))) (node (node (lf 1368103) (lf 6863008545114027376684) (lf 1368103) (lf 1368103)) (node (lf 14027382921) (lf 1103512759717183496) (lf 14027382921) (lf 14027382921)) (node (lf 130857723248842) (lf 747682203089190932) (lf 130857723248842) (lf 130857723248842)) (lf 94565516541963))))))
set_option maxRecDepth 524288 in
private def p25393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfa602c83e8841f015c107421380ae084a106c0570419084602b821082170154085441f80ea107a211c0750845021e0378086811701bc045424380e6090a212c0750849090603982408ed71e8c3b547258f461c923bcc7a30efd1b7e3d586de801f1e7400747478f4e423a350c7a70d411cd63d387468e5f1cd4397471f8e6a1c7a387c7350e1d1bf639a86fc8dcb1cd437246d38e6a1b4a3b6c7790ed91d963bc87648e9f1de43a746e38ef21b8a3c0c7950f011a9e3d686a68f0f1eb43c347338e661e423adc7330eb51dde3bb878e8dd71ddc37547758f1a1dd2373c78d0dcd1a963d486a48e6f1ea439b46e98f521ba231cc79b0c711a9e3cb8638801f1a9c00746a58d4a003a350c6a1001d40ae02b902aa0db017c8364ff780f63fda216c07d0859028603b80a0813b01dc04e42f38cae0bca10ac05f0429086602f8218842f017c10b421b80be086a129c07b04a5130e32a84c282230174088411780ba045a08cc05d0231026e03b809a813301dc04c409f80ee027a08ac05d0229044e02e81128b93194c2e444c98caa1322262c6550989130632a84c0898f195426342f18cae0bc217ac65705e90bbe32b82ee8cff194433f4fd980f23f620b3c07902cd059603c816482d701e40b54fed8cae3fb210ec05f043943062d8802c9c37182c3434dc18e361c2e3ca870a8daf1b5c0b981711b0d1b5e6e081751c35053e039819b06ae1b5c0a743f580c20fd236bc6d704851c0e25485428daf1c0c36b474d8e661d3285fc06f019a097401d8084a17b00a41ef50af80be42ba85dc1c303ed42e61f984f48dff1bfc12150b7956a0dcc57c46c988f217a2053c6c9014d01b6022805b00d93fc60238ff0a16b1a545db492781ce11bc06246ad8d5a022248ac91506ea249a859c29b058542c63148486a15f177c10b50ad8e761ac2855c05300ea1aac84c50a9875a1092379c6f3014d40ae144902aa14f039c85247498f521d22852c07b052a0312361c053014e1b0c3d386b100d2000c0fe456b8d1615aa851c05f052e0312850c0b1213f030c160509d8062022284dc0b10585426622b8053075a0f9284bc05307c91b1e36380a6a12b1d4c2435031a062029a363c6c70d6a01a2366c6cd014d424e12a82c0a12302b405f82c08d53014c354508f8d86029a0fec1fd04191e663d587990c71264e1b98992856f0e6415b508d8b161222379c6f304211cc63c68730a11702b405f82c2a113095415e5039801e029c81c86a48e0b1ddc382508780ba06b426e81128e731e7439c5085838a09e23a2c7330e89420e1cd82c28d5b1ab405341f3809609a40e281f28d8b1b1405350818386410a83fc68d17a541f635a86be847b0d5c11e507b893e157429550798aba2f02813c05f204d41de14c838e8e531eac39447038f1a1c0a83ac30f073d41ce3ad87330d8141c614b82c2a09701dc06f826d209541be7f883a0a0db0a5c10a506b8e361bee3ca86faa04f0a5c81350698a2a0d32365c6cb014d1d7e3d5875ea0cf0b2c172506585960b8a831c1a707254186166837906b5417e23880c4a05b01740d5902ca0bb08fc37fc0a720721bfa82dc1c10b9e084a378c79d0de11ad63ce86b48e4f1eb4393505981820e4a35ec7a90d79415e2dc90338c7240cc3bd504b80960262824c6ef208b1ea437f46f3a0921bc2376c05720951ab636187a70d751aae3a280a70d5a1b32351c6ed0de61a8c35586b10e86411239fc6c7014d1aa605386c30d8e1a8c35486b10e7e41168228068a0ab0ea4829c0a707ca1b1c828c79d0e7d413e37987770e85413623a8580a09707041065047a08e029a824c79d0d8d411e36582b50e271aac3895045800a0f92821c2a300be0c2410a50418f1a1b5a81fc1dd172140d681a86eca07b1e9c37646d58f521b5239dc7a70e7540ee05386d520731ea43625031a0621b2a0b4c07902d140de1c98299074901b606e806ca06b1e9c35850338f5a1e5a818c20b205f1aac379502d861604420fec6f3014e1aac36541f583ea005c0fe416d80f205b2815c1c1041505b6077816ca05302b40578392a04f070c10a479380be0a8c0e182168d5f1abc3c95025871a29343478a48a04701e40b6438d8d1a1a54525438b871a02fc1c550218caa0f442aa84c0a01f403c393501f839a073c327501d829605ea38bc7ab0e2d406e32b82cf05e140663378651068e19fa80bcfe9005940561588a40a027012c0fb50118ca2128428884c28e431eb4390500f8f5a1c52806c49b0975402e08482fe8ec31e8c3b04e9782663a5a804c75d0edf1eb43b750078aa60622802c75d0ed31eb43b4500381f60b92800c2e51fff1b8438cc7a30e313ff63478a449ff719a42808ff9821213527fbc29f04a53fd624c84b8838f071c0e2836a9fe713a427180f69fe3016c071806c89ef0edc27b46cf8f1a1b3a7f7c5d70bc2193a7f6c2d105dd3fae05b80bd00593fa60e381c90c9d39c623e80c49bf339ec6fc84d11ce13f9e02d806c88a715442294fe58c261a1a7f1c4850e761e9c3a94fe18536189a27bc07d08e610b2278c4f70c8a13c22bdc5910d0d10f603e83b1087915de2bd80c10aed10f621e846b08593f7e2ac86868efb1eac3be4fdd8aa21a1a7edc48d092a03127ecc0f502cd3f5e25284a7005908760e5829d04393f562ae849f0a510cb6104832d0465) (q (ReplayFast.packedGroup 6 0x4c1a480a91fce0c94877835b10120b24172871d0eca1c0c03e807700f221b4084884f2212214c24d88858976049c0958cd68e07215428381b322c2387c28b884e86b7004c1a480b5004608540548fe7064a43bc03b80790e060d6c424886d0a2e22140a588a70a0e22360d98e1e910b01e466a812b232521b66f38d7102e637a2424d0ef064a0d2405a8023042a0d6c05480131fce145487780b5016601ec03c8393109221646f9484980f2212417d886d11592126671812b1cd10d6e166807b00f22124172871506b6216408482fb111a21b60a58dfe90b337bc1ab8de6909301e440d8817029604246f3435b859a1c84393835b029622343e8c66920151c0e0098349016a02a47f3832521de02cc03e80790fa21c0c2a085430ab6125c1c982cd11ae205c45182e506f21c746f98ce30eca04ac25d47d18a8e1b5c3e847f7893213fc25d47d1816a02cc1c988c106f236ea36bc507036619f470f418ba1de01f403b88590fee062c3e8814b115621242a385490a9622ec442886d01fa141c0d986d71c3e35d421984111c39212642c90ef0fee062c3e8814b1156212403e80790e0615042a1889d0ab6125c251888511af19a408484ff01fa135480284ba8317062c2a988d69daf126c28380ff1d0b12ec73fc2e51a031c7c3b348c98946150a0c5c07700f2062a400c07700f206123fbc07d002601ec011880104aa1fdc86581f68fef3a1440087f7015201dc009807b00f23f9c4648da11dce39fc7728d0104b20e6c0918ed6919301f403d81db21962322742cedb1091200642488011d0a3b6e1bc88e49d0b02a403b801300f601e4226839b1d0a3f9c76d81231a0943be05990eea33717543275199a22e09ea46bc8d71175465e0ed9162915b22b41bc883ea32302d405482c09b7701dc03c8da99b52464470a81751b7536a66d48edaa32701dc03c91931c15465632b8686a3273b8c0bb8db28e0701f403c87029c0719b433f4db182ee05c46d84da99c0605dc6d4519182e205cc6c0518f82ea37128c6c29d0396085a0e9c297231507460e881d30c9d462e0e18216a313173c1f45187851e068c39f41e1844606f40f04fc98b0a15a2790cfc90b0a163c7904fc99f92162c78f5185852a0b028c1c29504c607141294b4da302460c34786931699460e5ee869d16a1460634a868d0d322d3a8bbc05d22ed45fe286913ca2fb10cc2188d82a2f7362c0958d70a2f3181c305842ca2ef01842784d5f88b2357c1f45175a0fa02128b9c07b053e03128b8c04f005916b62d6916f8ce6193a048c2bb0c26024413c516d834a03bc08c516b8cde0d1433f42c584e2037c04e42bf858a02bc15f516986fe0b5c1b251678ab2025c0c6516585320e4a86cc3a521b216728b1c5a10b71458624c84fb0975457e2e8915d8f0e1dea82bc5a120ad456e2a78686a2b3153c2605157894640828aac29f0721454e25184c0a2a314448a5514f8a36452a8a6c0e10139234638f82e2919f234434788cea297152425184c2a2930b441b551478ebe1df42db86330971451625184c6a2870b4417951418942131289fc3d5099144f625084c2a277092c1b551398b4a17fa89bc54b085214f289ac55f0a5944ce03880752246126c3b88761097544c614f838ea25f1cdc3aa45a78b52169c016512d820205fa895c24b0c0144a61258364a24f0b2c1ae512580ea01bc2418438a247126c2975121853e0d84831511f80ae1d0c828902f0e7e001c106511d8a96150a88dc6bd0e79376606a80c901a6376288cc3e51abf42b40344d479abe34fc1498d4686fb0a141cc837ca22f195c32981f8a22b16ac2ff5113819a10d401e80889abf0a1c1428d5ea223154c0c6510f834a03bc0b2510d8a6e3f62885c1a50221442625485470ada14f2883c0cf007a10dc04450cb8c12432a882c16502d203d429e503180e2015c147819b2061440e05682c0a20300d403450c18b66430287fc5230b0143f62aa86550d0d43ee2ab8686a1f31d141f146ff80e60a2c1ab86fe889309c422450f7a06a082a827d04f041d43d616782eea1e711e41fa50f185320b02877c0210221235e34d88d6a1db01740d580c4a1d7037c16150e9835a0442873c60b0c09439681690e3802a3f9a870c29b0581437e1378686a1070a6484150dd8706031286dc2f103f1436614c81af124d39c60d78e70a1af189c86ac5ab0c09434e28784a1204143462c78484a19f0ea41f150cd88fa425a738c2a71ce1432e2d28604a09f413c1f450c98b82193a863c2cb06b1431621b8086a18703947f350ab85da07e2854c7470d9a1ac43a28069000a0f8a84ec6510d0d042e269810aa12b1d1c84a5097854e189a847c6a70e2942361d483e48893112404e505b854e0e423d6c76d0c711eae0708445013911363068278876b1a7415943b3876a0ecc3274273809609cc226809c8f531c8438a47a784e61a1a3d1c0471fcd1e7682783e48d5b01bc35641fd80ae07f2379c0570de51e6e22f90aa8d470164351414f8516053a11ec07304791e5e06a84848f2b116c84642b7850a0ada3c8c075215115ae234856a8f1f016482d478d88b2425a3bfc06f213901a602980688417015c105408980de022211fc073047d0546038815082a701c40a943e780b20f9a1f2c05907c902160378084884301d421043e380b20f8a1f5c05907d5) (ReplayFast.packedGroup 6 0xb0c744480ba2a2202c2c6888f00ba016c4328345103a33b42c785ed1081219602d90ef1aa5207602d8121024e335a407c05f00ba04ac8bb480b817602ac02f805b064a43bc4058d3704620b0c7b6480b817602ac02d8229044a0b0c6a2458d8b1a203c405458d8b1a203e80c9151116617b488491a3106d16364478011003a1634337880f10ca17bc0fc900b2325203e40e85010a0e204c6b2880e90cb1204030805b083217bc45788c3090621941e8850710f5402e0ee80ab01760b0c02e805b201634840958e9ca017017402d822719de3da60938d088b1b3da42f6888f0b1a21027b4c5ef015602ec1618011003a07e47b44e9989a23a627b4c34b20153cc6798822d1ed1468e3368d64919b07748cf485b919a0ac442d51a1843e088c6a1519f9076458a8cec05d00b63a8469481231df1227e3f5889f0a0235943f25193a2a245fe02f805d00b634d475481231dfd454602f805d00b645446789177826e37b28a8c05f00b604ac0908cda9d2b0b240ee85a122c6199c8194d6580c2017425084f4916717b444f88410a0e21f643e82091061210642082091165227e3f585070fc102f605e80b90cda15fa447c88f113e02f405c857f00ba02f405c80610cda13d467ec4a90af9223e44f8d6500ba3b3c4478cfd02463c9a6b2c89f111e359467e805d027a3a52884c501108222cc10487ea9acb227c447812b19fb018402e805b1ada33f42688d64911f017444f806109e2223a44ac66f0cfd20de44a883704121f92877c0bd017243ba096c0bd01720174096910922a204ac8778ebca2a3442405e80b921de3eda884c12d017a02e402e812902823b3c877ce030afd04b605e80b900ba016c701857f1ada354c0968cfc9f6733b40968d0e9c2735ac7098fb321af33840928cd29f67017402d81311d9b046c67a4e1380ba35ac02d8ced19ae047c6874d6b9ad604ec091812f1be135ae6b58e13025237a26b5c11d026a3a2a44fc0bd0172145c2bf889e905f20bc10487dd8fd606dc3ee489f80ba016c33e84111f663b340948d6a911f227c348888e905f21040db882e857b098c15e50d58a9a1a1a85ec0ff20ce1c743b287f6a1731f9408487d8a017017c02d8d2f1ece08b47965007844e088c79e500580be017416783209017202c3ee83350fa9202e19e83371015400e1138f809dcf126477390051ff53b9e07f91609db73f9c00b821486fb06541be4ec58d460832742c1bd1d030a441064e1187ca02941064e01853a099c1604def8882379e1d8842c9b7714dc8114d9da03e08526ccc52502a5341e02a81a10d9529f6255893f877a193a468c2890425232619e8335131d2306289859522ee3f6a249c4930b3122ee38f87a50cf122b645680fb01fe24fa456c90b01fa29f2455ce2f1c6613446f548a780ba044c01080c49147017c10b80230189227625088938cea193a442c51d204121e631786311d0921ce2a9859890db0774173871b0e3a1e043b285b90c6612ea42cc5a5048e180242ac2d505e5214e309809704f1213e1e683d90059212600a90bc908b0134050483f80fa01ec86a483b91a21e1241ac07700f618440f6827a905b03f43fb482383b616fa40dc07d00f6180c05b80b500fa01ec86b4817831602d405980a907260b041ce48118a2e380a404c8091b3a10c46cc4809886610d4762480785820e923f4c5151c051f9e247859c8fc7189c303435b9c2638040b98d7e83170d6c0c587db8d2a1a3446e47d78a3213023e6c5b90f971e0438d47c98592400a3e2c2c905c91f0603b8079200d1ef633890b88f77153c8bf47b98c3e1ddc36547b59c1a05cc6bb47b18a1219e2381c2c107410d6e400835a8daf141c806435b816a008c10a834921de0d6c36b87b10e0603ec403470380260d240548fe70e0601e407d88090fae206c0a587b50212048408e88170a22341a3dac0791d0208242f688228f631c0c00980b5004608543dc87b50f6214743ed87c102121eec2a7913f0bda1f2c0fc87cd03ba082474c47bb8f821f1405b80b30f9215e4280855d1d9d1b5e1ad8349064a43bc03d80790dae1ee43dd87b5059a0b9438a87210a3a1ef43e087db894219b48a083f909e91ef616688528e0701f403c854911911b5e36b835b002602d4011821501523f9c877807700f21ef43ed87030a36153c89e884f021221b2381c85503661c0a3dec6d706b6004c05a8023042a02a47f390ef00ee01e443681090f7a1f8c6fd870302961f9c8a887e88fc706cc09381231126144467447bd8dae0d6c8a788488daf0d6c009834901523f9c19290ef00ee01e4416880710da0b2c172871d0dc61b5c3de81b30246211428d8ce88f7b05ec0a5883f0a3a452a36bc4f9024e452c0bd814b107d0d6e009834901523f9c19290ef00ee01e43de835b105a1ee4403883505960b9438e876510da22143fb883b00fa126c41f91090dae21123dec7bd01fa03ec40847bd8f6a03fc3de435b86b602d4011821521de1f8c3de48538cd2042442c82fe8fc71f8c05480131fce01dc03c886d0e0604240938123036621cc674851510f10d6e0098349016a008c10a80a91fce0c9487780b300f601e41ad87bb0f6a1ec416682e50e2a1c7439087650e06214c66d8cd305f60e4c6714853859a048c09e885905fe18bc25d47039c1e335c6f482fb044e38541cd8e1086b7))) (q (ReplayFast.packedGroup 6 0x1a4c59e4da587fa36662f485f09abf2a943468aa29a8b07140fc48d78d1a2a5a465ce1f1cea162c73d48c989f223242c2858f1e4212dc71048c991923f1c2c38f1c919312dc73b85871c391bfe0cd86fe8d57119435548c58d024662454c057230d227e22d8fc8913b03546af479b81aa1e6a441c60d1b592206114900690f7015c43d486b852e3b6a433c19d1b310cfe19f88c890cb195444e41e1806a078242cc4672311215e06790c4904f126446b423d851608f23cac0d90f290ade06b82b68fff117c3c8456b834615aa3c7c28d0f1d1f5e2a787d68ff7153444147cf839a442220fc457083d1dfe0d4889e807300e4432474f8c1a2162387c0ef2215112607084488e13038c872470781921dfa344c2d106c917ce30491388b1306a46dd452d8bb2351221dc511234510e60d4910c82fb209c038807500de01cc387860d0c121ffc46281df04be1c1c393880310ae10e40be8dd31b5e17cc1b08de50b12377a0bec4390e1e182446288270e1201bc03a80730c1a1ffc0ef825f0e1a1d3c21d83c311021c1c393880310ae1dbc21780710d123bac79b817d0096156c050852d02ba22a2344c4390e1e1824462882700de01d4039860d0ffe077c12f87070e4e200c42b80710be609443e78f5f1dd20d847a685898d12236a21cc70f0c122314413870900de01d4039860d0ffe077c12f870d0e9e10ec1e1888108721c1c3b780710bea21ac6d285890ab614e429688a88b13120403780730ff6375c2c4886690d717d43878609118a209c384806f00ea01cc30687ff03be097c386874f08760f0c44087070e4e200c42b876f00e205f42ad852d115214e477281c70f9f012c0fd417d80ea01bc38480730ffe097c386874f0872120438387271006215c371876f085e01c43fd886702fa21ac45485890a5905f6038806f00e61f3c050817d0096162c79d48c78b9e3b12458c8b70d22236a441c15d0a8121ae342815d0a7e19341b5480380e201cc89347fb8d0a1fea3a8c36107411c3e304860d104e21ac3a8870f0d1e200a435c685104e1c24304806f00ea10ec892886708721204458859d10d6147c34a8882916301d403787090872120489288670d0a21de28c859c90c71a3c34e886290d70f0c435480380de01cc40188cb03be097a435c51f0d2a231a433c7090d0a01d403780730c1a18243fe88b103be097c383870d0ede1d3c21d83bf078621dc263807100ea125c251852f11491fee28c85948ef3070c10a47098c121c2430588668e131c2430588688e131fec38485a1119e1a542f6886a8e1301cc03781df04be1de4384486b8c1621aa8c9c0ff0fed463e0ee85b88ff7183430587fa9057191433f48279056209a3bcc7790b7145fe34d88268983143c260482b8d1e20aa8bcc297043545de0ed915f846a458c897c77d0df14466013801503f144261828218a1df070c10c50b98e8e00241f1505b8c6e12e2805d1790c0140160698ec49edb0b441b343e787520f9a7b4c0e1013d3b162c68ec49e6311f4771c1af0af923460e088d0911f223c8c78ee29dbf153c2614eb381c60b0a6ddc0f51b753a260e281f69d03128c29f441f875610c420f4e1386d60e4a43ecf31044e21f2485c0ef2059239e473890b11f6077447f490b83b2076c48548e791ce23cc0ef88e8877b01f402e831b062a407c32783bd005936fe0d583909b5b092c13b4d658b42458c30b915e9a8b190c31e8649203e0a5c10b4737809a02620ccc437007a033c22c83a90332433c39e90510e6e1d5c1e385070909066621b803d019e13fc28083c7225e1212076c07101da066481c4cff89fe14042818b768d5701c402c84cd033a1aac86746ad8752116421b803d220e1ab435f810720a20f8a662c5cf1d01330e0978e92918704cc67648b38ab20632457c49b0971227e29c8166911f05dc0b88db290fb088c7a0486582ee219243dc07303821a92432c0cb010d216e2ab913c9083048c6ba482f837a082a40ec1c103f91fd60ef82eb0fe31f2c2df46ed85121bb23f7ccef1ed234a23f5c71b0df608d23f2c71705d51f863f08edf02ea36fa3f0c17702e236b2225c44b0d0d1f7e21485fe8fbb1f7466b8cc102e633523eec7dd198a05d467f47dd82ee05c4661458d801a000c88c44838b4216da096c54b2329004600880bd8cfa02ee02e805b1c2502e634d88d8815721f43f0401da236021a008c5ef017202ac05e858d00220074096834903f245fc111919c817302ac2c6888f0902018402d87eb025a10642f785ed06920efc3fa87ef0fe21f5424185a10fbe16dc1e887830fc21d9407f84be8157163444780bb017202ac02e87e5103a1f648bf87dd1d260b0c3fa82fb1e0a18a478c905b1e51207605e858d017602ac02e82c322fe089c75981231e091f9605e858d10821f94008801d22fe088c8ce85ef03f11f9602e87dd1d26047470f40bd8b1a02ec055805f00b6004400e8d6d1a6a43bc05e87e51a3617bc2f682c31a8620741a281f91a52087c3ee481d905e216c3ee47e580ba016c67d901906921f9485c87d51aca1f84405c0ff19d11f961a4901900be016c69a805d19f6004400e85ef03f234a410f8d430736356c17d880503ba211a2c6c58d0fd6140444f866d0fc916362c6880b069204b2405d1511016089c09e812b1039210633783452009207605580bb00ba) (q (ReplayFast.packedGroup 6 0x22d434788bca46f44ac12591b0a257183489545958aa216526b2c6611ac947862a891e087b7184c1ed51538a92454a356c0550d5948d616e8364a02f011c80b523385760ae406252318a32165a917c10120cd48b616a82f0a45745a41bf826307413c769098f1ca3830c3432751a981ba02727bec2db204526be33a91a8867f26bc19f91c08b5b0b3c2d64ecd9ad6343c7668ce09e7301e403d836a9bb706bc1b34dd59baa3df46ed825b1e89375679c825704ba375279ccdcd04b23ce24ffc37506e627fa449c4a9112548a614a829b0c01094e14a8252a44f06940894857807a215a911c68d2445489616882f0a4470cec1a089909987330c70f8ce9024637da661d221198633ea910c11b023a346a90fc3bb085948466a88f83044e3dba8efc0ad23bd470619d8341130d3cb68e0854282ab05540c34a6b9f323edc3458fb882b3056429f49958ce6484c3274993a422264c4ca488194d6348c4408f2ca43b0764119521b86424866079864e9e3b19d478e4a3b915e28ea90bc2d305aa00b2909c2d924251eae02687aaa42b0c1c327520b89b2193a535d20b14d5484e16d802ca4230dd41bc89a4897318bc25c520f9f2e163c78342f585ea0bcc167834ea41b215417982d30059482e116821f1a5d3d9e33a84ad05b6193a556c37306ea2ab219ac33513212bfe6a48e55025e3c1a535cf67110234f24d7ca6b067e0cdc4d74abb95fe0de455d52098aa64272903c60d0d0d481657c8371164d293e1048a4e803f214c00f8dac90a7194c901401f8c1a060c00f824b0b4a1834302860108ee214c2f58fe08307194c86a401f8496169430686050c0211dc03e8653085a007c125860d23fe43741b48157018a0ae413c81830d0d43761c090dca4071834900c5530d0d47fe04782bb04f147f65c384ff174947ee8fd86930d1e287a8fdca4b0d3a28823f8c7f105c5197634a8af889df13d487484ee8cb3196432e8ba6a3f3196432f8af8a3ef123c8f351f5815e02b41c851f383be07744c051f18aa6165a511ca2303be29ca7fcc5631ff147be0848ebaa3db0a641c851eb8f4219e27fcc49f1ff11f9e28987e6a3d303fc43c4bb5976a2ee28f3c5530b392ed63478bb4a3cb1d243aa51e38aa6061a248c563093e12428f0c51f0fcd477e058858096732ce48eec69323b71a745db4b3996761a3c59c51d98aae130a195c32b06662962809c1c5202520ee41d85b894d70cfc535513d8a1e44f2255c4ab0b5912463348490a3af3b5c5d74dbb9b764756348869b17a5474e5758b978d1e2ba25c9cb93172d1246084849097271a3c5c951a783be469a8e8cb6f239f0b241948e7e89231244295432d8f0a1bf419651cd814e1dd42b251c785920ca48e351b383ba46ca8e5c2c901fe141c43651a7a34e27f26e0cdc105d546e610491768da31c5c368507b84121742248d1b909a9122e2458490896700ac2594ed785920ca476b476b893e15743b5907aa3933d7c2df4bad8d1e2eb28e3c0ff05c947160798114a38746e47ea51a98956193a8b7c2c903b246a27fdc49f0aba3fea8aac36b22aa0d9a73fc0ff1cfd1b5e3b8876101fe1b5a2d1c6530b4645ba8e0c4750afd46fe8dd83649dcf158477351bd86ce0da403d91ba9f8701e403d83689e3746f47e1858f1e3546f62c385851e2d3f1678c8fc10b163f128ddc2dd05be00b2294c49f0a511dae3b8876b1ff53f262508fc8a3731dac3b8483b8c6220ea8dbc1b302f546d62ae8ae0a01f157c807497983be25e27e4c5111f910ce606f809886570cac19c899aa367077c4bb4b918ac62e428d8c64b06c9400616480fb065240040bf51af8f9a0baa1c4c2d707120d928d6d12f046527060ef81d9138125ce0ef81dd12e53bae1e18eeaa3571a5c5e051a9864e0b8a8a3c3c3228d28e65078109147121ae071886aa21344243c151a783ba260a18ec66f068e0c728d2c3c30b6d468e38d878122c5467616486670d4d466616482e2a3131f2c1754e7f9cfe464a8c3c1090ece1b4c0a151398ce20fcc27751258096028249fc3bb127d25e60ee897891af1a5c46b4bbf97aa1a445df510d85ae0dfc1b3510b8096026a884c765097d43960ee91629feb0f0c7fa4095812a09e2862c6710bd114a62b18528a12b03041c8500f8ac22e3244cc8d9116a158444c4bcb96f21a3c3468b8696f32e2434a8b8a967f2cfc5a8c68f0d222dd259fcb890d362de254bca97167e1a3c3468bc6967f2a5c5e4869517952a5e348869b0d2e2f72549cb3f15261a3c54b4b3f8d221a6c5524a95952a1a6634b86990d1a2d0254aca950d261a7c5e54a9596a21a4459f4a65952a1a5c34c8a64952b2a5434f8a6aa01300640fc449189220312803c67109dd3f2633684ee9f8f12f47afc7650f053d360d280ef02cd3cee3d087170ebe0b9479bc63709753c8601682df1e3b12b43274eeb8936448c80484b89dd3036c84a48c99192232a772d127201e4192730ce6116661a3c5984e618d261a745c44dad9cc21a7434f8dac9cc33984348868f167939865a7869b16811656247851f0b290f6e1ed8e2183de17226f2ce551cc21a2c72f4c2b92d204045c348e19856307c3458c2c91a7234c347869511c1234e46c868d11a5377e6ef868f0d3a29b26efcaa50d2629a26ebc68d0d2a2a926e9cd5f0d1e1a545534dbb97821a3c5de4dad9792) (ReplayFast.packedGroup 6 0x1c3c6b94709881e360c20284151b0a378c2e783a90f3a103c6c180730522015c2e7878f08ce0ea46ba83311afe1c246c0841507ca34e46c445db8bb6466a047c08f03190d6e52c835a95672b0c591837115e928565788b4706e22c7a500ca0115820de45824a0186ea0dcc55849ff95860dd41b98ab289cf139c5008a1106f22882273c9ff141e0dc450a44e389c6139c80f4b039606346c78781291d252c0e7d9812b02823a2a55fcabf06f22c0a4f9c12b026e04f46f4425b815a3f9a12cc25904b6095c6ca42599b22096474e48fd89da193a47dc9f311fa03fc47d49f381f603f44f941598a9a056295ed17d1cd910d695e8e73086a362295ec4370862361a5fbcbf307622fda95dc6530cae070c0fc52b988b2163c24452b7809e0f7a1d8c04d0ca619541d852b58eaa1d2421052a185ee1e3a1d8c3b1254148c6328865706a20cfc60e5073a0e6121a89fd18d03a609ea86bc6510cae0d4419f8bee8017002c1f1503986d6069c1b24ed3928203fc4864533835214cc0b44d6b81fe03f44894aaf86e60dd45574b0f95b22c3c1b88b3296232c445708371166d261e4c38973135114c66b58ecd21ae335c08f8cec887f10fc29892309c0f126c07e84ba9bff223c70344c187aa13026dbc54f0a3244fa6dac013004607e241fc60d107d33363098fde9997127c8ce414980ee01ec0a482788f6b1ed46fe4cc79b6a3b4c0ba8e0c829301dc009807b004618440fc8274828f051c0a490388fc705d46db47e18fc237fa2a1cccb0a86331c12b8ccc8a87096412d8d20816f15fc2a38542816b02dc05a807d00f61f8a8a4d05107c934e63a28dbc9a3f01ec03c91489997332c68f825d1a711fae3f582e6a56701ec03e90ca9c4318441ee8e20a563037c04d52afa31a14b430049c18ca6195c4e052ad9fe20e9281fc477212d2a963468aa49523013c0fc4a3f8c82008c03d801300ee3ce4462881693ef03540698c92841f06f4111820e9317262c54881db13ed25e64bc8a3f03b2275253dd03f1391270613681f492eb18d417149119382194c32a891112e927063298655138124460ee8a28827313e434186510cae04e40908133026e2444284850b188a30bc5f28351069a0c2c1d08ff1187e29ec5b8c4150b3929ee32986550cae2dc44df81dd14f54a760ae910c922304dc09989110d064ab40c6491192224a72956c06d17c94aae91983a0a553092c8b45033a06616da460c68311820312488c6510cae142407f80fd12214a9e1488283192d4a960de92a385060832950c44107bd4a7e2d0919c803b033c924843300392dde4af810116ed23062b988c0a53b194432a8657150603ec4a2529b928a03fc48852998ce60c8a87dc24b04a207da83dc66720f53676835921c8bd3195487d43138bd23674189864e9b3b0a8c6ce529785a60bba78ecf1d00591fee21487faa52b11f423a91149bb706a46ed529384120b3417e42f585ea0d427c6c45908ba3e32948c671235313646ce4ef18caa15243434ed98a8e154c0b34e198d0a09e2509c045235127be50989ef03ba25c21acc379059a0d6252cce1914b205d476c44c18942130276ec191032e06547784e1982ee29626d1c17702e2368a583c0d70d552b0e5a58b0706f22b0a463c467118d385e06480689b7b065406c86cc8aab15542644dab9b5605d40b88dbc9b5736ac0bb8edc9bff37fc6c24da79b4e35e2703cd8b1c1605cc70f4e059c0a05cc70b4dff9c3205cc7034da79bfe05cc7074a599b7205c46d3498193be263c0ef8980941307640ed8a9a93db27b452c81d9141127b60ee81db13d94a3e1bc8da89aa34a3c9488127024a3542948d28f19ea04fc67d5243a52204f492152919a52049c677528f827a04ec0918ebaa51b1a3434a896aa4eb101c2ce424d8c4a09343004593a4ea153c2c981330a3216749478596a517069c1b091048b27153c2c98876a46311d46f34593a4ea4a342a792310246164c945813d1bed4a36946854f24614a362c9928b25194a3e9458cc2a51b33a4669c12719a54a2e3dd854f0b2606b426184a702254a260e590aea50f148c0b341d183a23fda942c5d90c9d38067008686a5070a3c3a35281875a117c1f2527f8a323b7a93ec54f10ed49ee852868922d20d3293cc1ad022d435e0988d6b21ad378e22e84671bc549de08d81251afd49d62a79274881310242ce5275881210342ce4fc58c1a482278dcf1b1f89247648e88f10412256a939c1cb053a0852938c779008e49be0578fe6a4db493c10d80f3017e0442935c66b0cda49a610d80bf022d489e0779226a4cf11cc1db83f4a23f49440fa4009a23e0f94004800d03f949969328b41036624ca932c1b703622582931c29b21363f82922c609248949862348620a23b10a488e525f854a086a92ec1ab022d496e86e8689214a0e7292cc1010f8920ee316883a897f03f425f525788ea10b22d6c6570b594956305909ca4a712b427a52518686406a87ac34321e940161419004a163036c85846c780a61b1a927d01f0431493623290cea497116426890cea493117c1d683e2a48f03bc3bf410b8342042a922c5a50c013a062a48e80a487048c7504d01a0ce34048b0524181a601a291fc5ab225502e645a80b90d2222d291eceb509a63e4a91dcf9d0b9e3e4a6a5cd2f0b9e352a91cd15d0ba522f61258688916b)))) (q (q (ReplayFast.packedGroup 6 0x360c6c283a908b2016403e83fb034a11d41458d8f1aea0dec02d80e32586428c85282991af235ec6c085cf032a452495c437b80fa11d41458d8f1aea36146c18481034a3004660841906f6172c2e78d7903a60a5c851852d00a246348bc8217004e00ac96b900b077a35c21bdc3a908b201641f2813b02461d146bf8d7109ba14dc93c92271af20c2c6b982911b0201c46de428b88ea36146c18481034a0a6c96184191aea069423a829b25863304600828b024635c402e84dd210e49e400a802901e617544ca428b806e0ea422c805907f617ec8668d7b1b0201cc0ca828b0d8e1b140918d7125ba421c6bc80e910f50a361fd84811b0e10d422b848482170a6c82f400ba59e0fec2338059051a01cc05387470d9a1b3c358874506f61aa42e78d7903a645e46bb82f7006a01a496e8d7109a6002c08546a980e60a34233837b00b20fec365902f0d9a1d140d286a925d60fa46b884cb25ba35e4950811686f701641fd86cb205e1b343a281a50b961aa43c692eb07d200346b884cb0226045c16d80f305ee45c42d182131aee44646bc830f20350c4e1fd8059081e35d46c1819720a9099e1cd8d75027635fa120c2970582095430a852d08b20f8460084750dfe361c84c873d0e8641143a48777248e178c1338d7b051a1ffc3cd862104820d4c1bd814d1b0235cc2c4831284cf0a5c12a84751b0e426439e9045248e099c94a5247a31a085c6bd81bb227f0a3411f46ff87f606942e5924719821bfc6bc829703a646348bc88a3042e0b0c1608d771af611f40dd8255006a363c89f828d0c2208fc2f88701068e1ad46bf822f00d11bfe9238cc10b9611641fd8059034a173c6c7847d053643346c09289214a03146bd807903821bfc6b9528980ba3b6a923c1a51aea4b247988d8708ea428c9618d790536173c6c743fb81b235d20d2c1a51b0a0fec2028cc087f70fec9774de387f2360a1fdd2ed034b46a46c483fb1af2015c0c780c1017e11644208d71035606940d68d811ae636346ba828f00e2036439f9051248e13346c592891b1e4b146f15289a5124be296fc0371b05491e1fd8d79108235c40d58d81051e063c0d28d7300e246a46c48d7501b2015c22c873f20a2030405f9246a51346a46c48459108235c40d28d7300e2063c1fd8d7900ae35d406c81ab1b020a3c39f9051035a363406080bf082e362c266924787d221642e59246a35346a420a8cc0a35310449774edba5ee35d22f3c0d71ae90fee9788d7507f6330476d830f1afe04fc94443fba5e235d405f8c0107f64bbc09d8d8f1afe0c3c10d92df0bce46a2978d2f125ea35c2978d2f11b1e4be61fd8cc0a5e34bc405680171fce35d466092f7824635c24b8cd7b1aee35f413a825712e13b6e05680bf1db5210642092f59aea4bce0939288a5e302fc8574569899a49342b487750e810fee1fd92ef9b164a4609e8d7487f735d405f8c01024604ec6b88d7f07f635e4187821b25224b7a1fdc3fb024635c4068818f00a606ac6c08293034a35cc03886cb0eee06b46c6868b25de49826f1c40b1bc60f92977c5cf25db10046c243fb88d20fec6c681ad22f50fee233845d1b0a0fec6c452eb89a60fa2974c2630581402e29a900aa5cf3f9c66052e588f60fd2971c1ab02314b8623a8d8c8a6f14b422c829701aa14dc970802f006a00dc6bb8d830386409c2e3830f246b406c0fc453780b2300435886b50e760f942e5918d042e086c6bd8027039a0c5c18d864f1b024ae40c781a3033636346b98537246a408a970c0d508b2016414b8d95244e35cc03892dd0b96177c1f28d8f20a24b7c18b8d810526066c39f52df842a009c08a52dd852e074c10d91711aed108622b83ab08414b6e09f8d7ea497010c1d480d908b201643ab875b20a2492c86783e51ae2132c26685cb1b1a46340d68d7b00e606fc146800f0d9a03a496d81189dd318a477452db832606546b883171b0148660789218a5b306fc1448223041940d681a8068a5af038c420c84119814b5609192d3822235c2968c4cb09a63c3a967c1971ae94b362748d8ca59706bc2fd80b7816e1602964c07d1b0e10546c492c7880a3cc46c252c58b96189a961c05b01c6031295fc309062e49de93b8d7082cb35cc1a98164a57301cc145873e842340d410850a785060a246be90a71af545c611782231afe0c3c6bc50d1876645c280fc141257d3cc606c83ad00b2115c03a90d11afa466c80f874b0eae1cfc0ca8197032606446c08d8d1ae235cc0778f3125724afe8438d8a9e63115c3148d8f084a148c7a691111e61434695f8d8d081e45f46c180e301b2115c20b8fe71b160054868875720a2492492584cb1ae24b060d68112a57f103c8be80d908ae162c242875720a249242669289882e362a923c6271b1d407e82892490996407c0c981911ae2489c6b9501fa336016403a845701b21d1c3a9841701b2115c6c5901f21a1466e13f828105060a1c6bd8d792512363a80fc40f22f93ece0e581c30c1a09ea787c1191ae137a61a983929bc70ea46c14d9581aa01a240ec073103934e61138cc11a371d6458fc4151b111d6614885cf08ce036c3148ac31982105c6c58d7525721d6430ec7770c392c162e7846720a21bc41f2800d19892b0e06d8291044e231a459c193032235c46b988b3248d2b066b98a59832235d23cecd750322) (q (ReplayFast.packedGroup 6 0x1c4c817801b1b02066c6608d75056e18a48618d888337054402b80ef1ae601c4052873f0012030c014819b160a36120cdc4e907ea172c361401b81860a7c6bd81c1198a006c6c2415181de2b0200dcc0109d23fbc1fa40099aea00246c281b51b1e006c22e80b787fa362200dc0ef1ae6064405b81b51b1e008400d81a50336031406382151af2015c03880a50d961ddc0a88620816f00246c280b71b0e03bc6b9807101e202942e5926709be3fcc1fc83fd080a362c6c68d831b120a34660415181de35cc0c88071014a008400d81a50336031406382151af2015c366875b0012361405b8d87036a363c07881510b96185c9338ff307fa36343ca8d8882a308546bc80a50042006c0d2819b018a031c0048d85016e361c21180f301e200a4600881d1af617f432784ed0bc20fd2004c1b51b1e108c010801b034a066c06280c7042a35e40778d73014a173c2338008816f06d46c784630042006c0d2819b018a031c0a88d81042a35e402b80ef1ae601c407880a501d212b46c280b7021a3fcc1c98d8d06a6067481d8866816f12b46c281b51b1e118c20d84230042006c0d2819b018a031c0a88d81042a35e40778d7301e60294074802907ea172c24580b71b1912b60da8d8f042a35e42e784230042006c0d2819b018a031c10a8d7901de35cc052845f00132964004448b80ae01c40ce86f3014e0bdc82087fe8847108c236cd85080a10049778cc08847008400d81a5033603140a88d81042a35e40da8d8f1a7235f49618cc1045235fc185839b23e906d607880f3033630042ed86268337066c0da8cc1071f03446ba41b587f62c7a0cdc0ef1ae6296422a80b102a2360410a8d7900ae03bc6b98071014a1b2c39f86cd205e41443a6819b1b1e06d42398d850b9e0e3c00683a9198a360c69c8d7d081e0b0c1338cc0871f11541f241b581de35cc03880a508aa08546bc80570d9a1d340cd8d871b1e115403880a500ae1b343a6873f20a206d42928d8d08f236142e783ad07c906d622a8425075a0eac6f18d848337115423d847d08ee36146c684231b0d054610a8d7900ae03bc6b98071014a066c0a881b5071e115423d847d08ee1b346c28d8d1b0e1d34211c5250f210e3e0a880f301e230042ed862702a10be697285f711f9084e27492e4836b006c01081a5018e0fec06284711b1105460778d73033608546bc80a501d2006c01081a51b1e084c06383fb018a3624236846f1b0a36342e7868b02a21e2c930415187f636242378d8d08d6361c29280a320821dd40a88567036a35d2109cd8f01de35cc0cd82151af2015c03880a504fe0c6c053873f0eea414410984cb05f221646c242f9899603bc6b9819b003600840d284e909be36346c5868b0ad6227c29185251b12361c24584f6842703bc6b98071014a066c10a8d7900ae0c6c366874d0d961ddc1098d8d05f2173c6c2926707fa361c1fc8d890a4a107c6c142f98d1602949304213842a35e402b80ef1ae601c4052819b06361cfc82886cb205e00a48798d850b9e0e3c6bf82f9042600341f2438fa4f208546bc85cf00ae03bc6b98071014a066c365902f01e603c400a8c0105ee0c4446882130de6193c6bd81bd1a7235dc6be85a521f6460a18dc0f101de11a423384631b1a36146c38ff324cd09fe0d2827f0ce219cc08b427f81e603c460085ab0c9d085607980f11802085418d864f0b5609fa18ccc01034a045c338928484ff009c10b4215804e0852052c0a504fe009c10a80a50632363c1498d81257e35d218cc0a504fe009c85740a59af20a246bd828f1b020e3c1b080290042006c00a91bb06320a446c78027034a30042fc80a51b1a108c2568f2109d603da211d2cb09621602052cd79051235ec1488d8f0bf6361c1478d81071e0d846b98353050635f40d2802104fe0c649618cc1003635d436a8d89014a03a429288670db61d342128423075a45f46c283f710f704f46c5438f9af20a0c6be81a5004209fc18c828f1b02006c06282891af6009c7fb82bb22610c666bc82891af60a0c6be828f1b020a446c7827f034a300443d8393071e0b6c6ba839b0bf2486c18c927690f70a446c784771b0e11ec6c283ad08fa36341448d7b051e360405280e906a60d846b9852510ce1b6c3a684248dab0a446c781a508e2429a367c27f034a242c185902d1ae6045c07484cb09be36143678d8724921cf436a87ff9bd2219a367c30b04fe1b3c6be839b1b7d1b3e14382811b1e17ec6bd46ab83461e741858d808d5306840ce81a31ae235cc6c08141121635fa1dbc1a502250a3602980610b0a13e422d83fb034a30043a387530f2e0a348bd842f00fa0edc23984f70a46473426583f50d52045c2eb801509622652354c0530b0a0fec0d291cd099e17560898d708ad311742408d87086a0a341d592b48acb00ac1fa926708aa11e46c38d8d080210141fc8d8b1982360c8be858507564ad43cb453788ba0a4c39f43bd9b0206546ba437b80ae070403983fb04520be4818902b1ae61bc445492b91b1a067c6b880ef203d0c4e113924082db162c0cb8d8508b205b42e585cf1af2105c0e98d8b1aee15a492586170f2905b62c581970ab636141d4845907f612040d283e50e8241443ba87570f2a105c6c5859b099a15a42b286190d16148c18986ab1b0201cc4488d731af613c41b0816c8517) (ReplayFast.packedGroup 6 0x42cc6c783bd227e0a64844416d9b0a362422c816519820fec005802500a600240d2807d214635e40b6823d1af60b0c85982991b1e36041de92b920a21bc41f4878f09960a3617b82fb1e1d05b600581a500fa428c6bc8d8502ca33040b68d8f05364a24062424188b2059466083fb00a60a2476282291afe0e6c6c083bd05f64ae437888d082db11640b28cc107f6014c00481a505220a3411182291aee35fc1cd8d751b0206540a88d7b25721bc43c782f725a9054614a92e881db0a5415e400b9b0a030c07682c3213e11540128165198209046bc8d7501a246a46c4800b1b1e11f423b81511b1a361c8288075115204ec6c0839b1afd002e0b28cc105220a3411182291aee35fc131839b1af60ef4005879b02d90a360b28cc107f6231a0a8c165198246a423b81511b11090684f8685051a09046ba428da4e6409c13d424182ca0be466040ed818603b41608165198209041378d77044635e46ba82f91f6641b2120cc010d0d03b60128d8502ca330460091a91b1203b487084771b0e42643a286b91b2a00d486f8d7681db11546c28165198200948d48d8907f61a8c2c68c011b1e33146bc80ed1b0e11d46c6800b1c0235ea076c4551b0a00940b28cc1235236241fd858d0d46363c6628d790836090423f402586a635e401290b31b1e173c0768d84847b0a5416140ed86a635e401290b31b1e0a440d2806107fa10041fc8d891b0603b4852823d1af63634039828c847b05946608d8b0b9608f414f9266847b36242b4858f1ae903b623c84731b1a361c03a828c804b0d4c6bc802521c2363c2e7846c804b0d4c6bc85cb02ca330402981a5057246a46c483fb047a361403083f91b0600dc1af8d7b00e60a240e0828d1b1a11e40628079004a01f46b983f51b0e13a422b83ab01da35c2146c3f91b0610046c5816519821aa4146435f87f201840b28009034a098c852805107da0fc42b28fea847b0d4c6bc91a91b120fec12a8165198200240d285cf08b21bfc6c78d8d06be35ec2fd82631b0e35dc111803500d21ac439d823d24910d7e6c683fb02ca33040298073051207041338d81034641720f1c223037a00d46ca81e30dd61ada1a9c16506323302107c20f051700d481a4215a59a35c20b6d2e11b0d05966ba816525e635c20b2cb1f037235d400481a5180205940cb8195032236346c08d7309d213ac6c28f311b0e11d44598539085a408c1af8a7c82cb06e40b28d7d081e08540b68d8d09d20a2a10acd75258e361a0b6c1651afa35d496481a5042a363c20281651afa103c6c1816d1ae9085623b829b258506e600483b682cb08540b2840f1b05059620b83a91aea11648cd83fb1b16163c96d80591aea00240d28113022240b426582f71b020f8c1cc874120a21b9c398873f03720df4038816f02c90c6e22c908c814b36146bc828300b20fec22a8009034a1d646c7847708fa361c6c68075075a4b3c36587470e7e40bc358905107c64b4426682f71b16029420b8cc0863300240d28d7525aa0be609d8d7f061e4bda0a0c4f9001245ec0a0902d1afd029e1418009034a1ad437880a722f60ade17b8110853f13a48bd429d8b4a172213fc113022213642709214847b132c26985d484274a4466041b5854a177c451410b81ce042a05bc1931ae900260048d71016e4bd46604153a19a36320a8d0991b0d02de0048eda814b029403440a7844e0c4c052c0030415006e26d917a801302940748029180203bc07880f31ae601c400481510036363c14d82a705420a946be8d811af635e42f3835700ae09fc0538d850426363417c8d8710ce118481d40a78012006c6c782a51af202dc1508d7b002a02bc14d8d7d036a40ac17b81a5022e002400d8d8f054a35e41508d7b0382029400a80af053635f40da805701de35cc1538d8106ae179c078836d02a201c407980e9004e30044b8829d02a61b648208705014e08f423282551b1a07dc27590c8853b005400480af0036363c1528d79053635f40528fe71982015c2f3815101de35cc0388523053a1acc362845f08b2361c6c48313087a4b7a14ec0090036363c15380ef054235cc6c08d7b06ae0a9414e41b5844e4b9a05bc0090036363c1528d7901de35cc1538d81054235ec1ab81c1014a06d4377401b82a200240778d7300e203cc07880a51802006c6be8295052e35ec6bc829f0dde02dc2e586ed0e12330415b8fef1b090ade6bc805708ce0e3c36240b7853e1bbc004801b1afa0a5c6bc805701de35cc14a8d7b0382054403880a506361b1405b8d85198a1c240338cc0816f002400d8d7d052e35e402b815101de35cc03880a5053e0c6c36283fb016d0a7e0778d730012006c6be82991b020a546bd8357052e0a766bc81c1014a06d68228242803703bc6b98009003635e41518d81053a35ec1ab81b51982009c07880f3053e0db415482b71afe0e5c1d189a4856f03c40798027061e0c6410c429f980208c46bf830f0432178c94241b5801202bc871401b8036089c69c82151981006e2f3801b1b1a11a40da8cc11a3608562028d84836b054402b80ef1ae601c4052873f20a21b2c81781a5036a36142e78cc50de6003417b83eb0996045a0dac15101de35cc03880a50d8e00dc6f1401b803611742338d8903370ff46c2401b80ae179c0a8800901de35cc03880f301e2029401480150d96))) (q (q (ReplayFast.packedGroup 6 0x3a6c12e8eaa85f300c401d803d1a490b1e76980fd01f629fa161c46b08590af6306909c856f169c0f680a6853f0b5408a428d81f60ca40a186d10f8909fe163863884cf07748d742638cae485c3274243955a2af2120c60504f611dc6f741598ae2056211ec60b0fbd085631d8fe48427084c10a8d0d04463bea10ac22d043e342a109cef51a12089c779420b86c216220fec027002a07da077d10d22d20dfc077918d064507ae0f580fd01fe243a0f5c94301f62a020dcc1b9127603ec53c41b981fa03fc484419d99fe0674284850b16c906964b480fb1545067667f819d172906862478452833b33fc2838b6a83370b5c7be418b9ada35bc3458d5a82cb19443379019063a0c7c1ce852d2416489a0a6c4db08f202920a0cd51160502de1e88554814f18442e440a5835e15fa012c60d0496181200dc42921cd00360f582f28017037c025809d1fbe412a004ce8302e6365a002c62708ee1812001c0df04ca4612000c0a50006031c0b28cc100a600240d281b9099635d4000873b000a4b5409d813d05f235fc6c58d790616137c6c08d85032a0a3c85c4005800600140738d890372116422d92cd1b09001e13182be8003059466080250d6235d40b28cc10002088c1148d771afe21ec00481a5180219f413f85c10b5617c2000c003000a35d40738d890372132c0b28cc1027a362c26f84dd1b0a363422c8197000204ec1478d7f0d9e3602002c1b9000a361426f8d8b02ca084a002d1a90372132c00386b10e7635f40028d79050605946608227207a00240d28d8908b20f8c00682b70415001e0b28cc11afa00146bc81b90996001c6c684dd25dd001e14181651982089c23292cf0003000c06381651982014c8d480011b1100160b28cc1001206940c58110800342a40008d948007001400180b71ae1000e0dc8005000636140b28cc1000e35c40d0801b1b19001e0038d81000636140b28cc109be05046c54007800a000c6c2819f03460852002c14d1b1200140018d8500c2002c1a98d790506059466082270bce00240d280a71af6066c6c1803702a61b1c3588075000e40f46c3820b08e60bdc8b9829e8337000c1fc8d84814f001400583531af20a0c0b28cc10bce014c039873f02ca330400583531af2089c0a68d890d6a054c6c180031b0a0fdc0534153806e36520a6c0030335001600280a5908235c2002c0031b0a00240d2811309d2363422d80048007000c002d1a91b11000e1f0800b06a635e414181651982089c2f381a51586029422c8d8f1d8a172c0028d7b00f60a84062805d1ae205343d780530e7e1b1c85486f100060424105414d833e054c6c0400586a635e40b28cc10016089c14184590bce3b142e58ac31b1e0f840528009038200146c082a703fa054c6b890ed00f201f46b98d87033a0eb46c69087014e1c043a58243029a10920a9c1a102a507f61a98d79038201cc22c81651982002c14182270bce014c00481a50e7e42a437884cb041604242ea400586a635e40e0807308b20594660800b0506089c2f3805300120694002873f21521bc4265828d0415001622c81651982002c1a98d790506089c00481a5033e35c40fe820b0dea40f43588313000a044c26590f883fb067c15e41b5859e0d14178418b85f235d20b6c04f0b8e42ac868400b82ca33040058025863235e2005c16d1b1235f40058061034a0904012845d08ae363c6c3829b00fa0312012c267048207f46bd828900e6059466081b5045235fc0b68d8907f635f40058061004a014c0d2873f0de2234417b823d1b1e0a6c85980c503160e6c7e1429f9b020bec969423d9afa00940fe8d7b051205b46c483fb02ca3304029826700e61cfc37888d10d961c143668733038208f414c862104860de46c0426782ca33040da82291afe35f484183bc848307f46bd81c10512059466081b5045235fc0b68d8907f635f400580530186115423c847b1b1a363c11e86ab034235c211ec0730d961c14849913e83fb059466081b5044608f46bb41b582da36241fd8d7d0016018401281a5036a35fc12090a5047a115423c847308f635dc6c68d871b1e06f403a8e85052240bc14f81fc848306d46bf816d1b120fec6be800b00c200940b28cc100a606946bd807305121bb4378902f0482099c062845508f21b2c6c6829f8d56341c6b8426780fa099a120cd7b00e60fec0b28cc100a60a6c14c8d8f1b020ef429b41b582da36246be800b00c200940b28cc1034a06d46bb823d1af61bb4377904504820a7c6c3807d018a0a6c14c8d8f1b0211741bd429f836a35dc11e8d7b1afa009437686ef208a09040b68d89001601840b28cc1034a106c22b837b1b020a6406282678fe6175c2ee8606848307040b68d891afa002c0b28cc10186115423d837b1b1e360489f8267211108f60a88d7c836b05b46c48d7d001601840128165198206940da86b1207a4b647428d7b1b1e11ec85241b582ca330401a8d9482db35f41fe800ba352002c6c28025034a36240b68d87036a35ec03d90a5214635e411e805d1ae2059466080b70f360a3c6c0839b017506d66c2802502ca33046c4816d1b0e42643a1902f053e06d46bc828911a209043cd82bd85ee1e746b841b5847605b400581a50a5a06d4303429f82da361c6c28d89053e41c46bc429f804a059466090990e7a41140e082890f36) (ReplayFast.packedGroup 6 0x4292409c0111ce1203e0088926818b0044062480980223f6a016c011005920160088fd68fff051429547fb8c2646523f9c30b24b9150688285408fe3451c8f547e78c2642723efc7cb232d1f6607f91888ab3156492a44b3804e12ca3eac14b010605fa3dcc24b23620092301c0a1108a012c14e401b80360d8488e401b8c1610a400d86030b5643323dad1370ff619242a5842900364a2c2a047af8c9e1ea600890c08f3b0c24939416986c205a23cac4d30d451e4690c8112878f0ea41e3478b8c1615448ca47479f4e3dbc2e78fb88de70b2417345e18c9a178221dc2f30c9a130a1bbcf651ada088c7bd40bd845e08a479a40bb843e2fa205cc60d0c0102ae166820506ee0bf2030c78b05e5017e71b8cdf0446389a02ec51f2031004600883250175016e04182608023234c05d806100221bcc1a48347017a17b402e805b102620843ea880504121e4202ec0ab10de1e44418405b8de60d1c03085ed017a017402d80ff00be20dc27f8cc280bf017c8a88e4280c3004405c86f306920d1c030805d0a2a19b427a84970bde1d1c3ce8795087603fc3ec88470c6a099a3cec8250d1e20a23cac2c908751d1e43f868f110d10ee02e805b01fe0b9438e8765097627cc6698746802310ec3ca88b500221a6c44c47958a9e147493a84ae8f23017c02e81091d52017c02e805b0212203c678478f8412383a3c5c64d1dbd1dd62a491448a87088c75142598a86375409582588eb3148c216474b8c2217a23a3c05d00b627cc676812119ad1d063be871712ea463a39bc64d05e11bce37986930de61a7446c4731844a3482384c66b0cfd1bce37988608e0b08b469a46f38d1e2172345c6950d2e276230fc0c30725178e16682cb14ad17662ab84c88b5b1ea418045358d1a46aa0bac979131505ce29a87b482e305c40ba81731c3905c600081711b8515e64aa894b0ac6258229accc702ee05c46d044f78d7a441a263c06f00ea36ba258c53508ea487a0cdc19b06ca408a22eca4b05562d3a10bc45d050e18a430f40558386011c02a8216895f1464229c54f09910c567eb84c681eb0de458440c79f1213447c3408b87520c5202ac4532102172c045840f008e4aec0e1805b082a101420b85e30bda17ac2ec85df217607e412a82ed24e23fc47f3806d015202b405880c701ea193c7eb84850b0201542cd819d1cea12ae08d8f24890b26bc78e40558b02166c0ce848500aa3ca408d8e7c80ab015422e8629050e12ac08d8f231e3e1ab46e244ab8b3639a473d88cb116e13da242cf050236394a229c1c3008e17ac0fc8709059e49c21ddcbd50d1e2f421d3cfbd1f7e37843518fc0862b01642339052860b1a34131c69516c103d632784b1095e00b2045c04724e23f9c057918b01161c1418a87368117011c7f380af231617b49388731060a42040238fe7015e462c33980e5018e02c405680a900da103c95d81c300b6105c20285eb0bb2177c85d81f904aa0d0c045864f1fae098c342859d01ea33f427840f5830a15fc07a42638ce6193c7eb8185222a0eec01686f31ece487c229857901eb06747498ed11d9e3b043459264811719cc045802901ea098a045c5cb005a0e9c25585ad095e12941dd816702de444418e819d0116367a18ec809063a12146cd4731a4e2011c7f380af2316070c2f59234890b10dc764408b8116067476587310d7e1b04828875b07ca1214763858f1d1d1cde2f587088e673e042688eac8e63116422e84571f991c260e190da891311743148488842f49bc10b4705861e49c2380c02508ee44aa11fc1c1051208fa37fc60d0b660924300458d80d2163401980008de712c407b46a38b5e446c88345f98d4617e449645bb8b4207742dd46eb97222f02373c5671322076c0ee89fc8db71a3c49146d992da1a3c4b446d588ba3ba2368d21323811b3e03982810e7d1b2e0ef919e8d8f41ac11c46c3878644248d2444f88a21cdc22746b5926203ec53446ab88ee10b2354cd6b128e03ec54246a3922a17e62fc893306f2245a338c4a122b118e68ee8b3a8c4321e433c45fda53603f407d8a828bf30dcc1b889248bef2c34495810114c5179e72a8f0702363ad22f0c64709e9176e5008a1481df0b6c07745d78cde49aa2eac45d216110862188420895b153c25642158aa208522d7c459219d09a61349012849b16bc126458d8062385a2b8c4cd2499124e2a884928ad7016c80b45698cc63fe22b3c2e1234d159609092208aab15443f3453783ea07e40e28e18801709b400544fb80aa067c36544f783461a2c3dc44ed8546086a1ccc5a107323d7c8d243638cce4a4a04ac61306c602548dd44eb887213d2270c54b0af9136e20b853089b30b343e844ad8a36130a245c55321b20e7a23fc5a120f511e628191ee88e719548ad446d976e052c4b5446b8ce213d222dc1d903b62a6221ec50916d9109630285ff05430a84313431980e6417212cc31904b2364a211d20f1f310a36084828c87f7086c151836487ef07741f8d1a305d50bbe17786470cfd0fb62d091a487d7182c7ef43d18952493a14ec60905390ef638f82e6876f0f8427a43ab88b2121a1d1c1df0efa1c5c4ba85b8873313ec7fa439789ba489a1c7c68d13d10df634a837b8d1e27aa1b6c677152d0d7e2c0815d07250d4e16587f0863f177c92f431d90123b0a18cc07f04b2)) (q (ReplayFast.packedGroup 6 0xd0419d4855869a0e922a0c7c505ca3cdc56b423d885208f42a58025084a11f40608540906f10a411e8425155a11c422748359bde21546f78835106d39ae2848e009c6f21741d04e19a3e210444394def9bde0a724aac0bf12a9381628991e69bdf38146f7883787b20f3441b4e058cee43d45a64e018d2a2e226f7c793230137a63468bcb0a12378a6f3ce3b19c6088c7154de38d2a2e243f8830486670d0419989a29bab1a545934d91810636426e2c503174d370e12482409b7301b47f882789b5f40ac11fd049047d35067b4859c9a6321f4698821f1a8125560568702865b0b441b5903906591eb633487ac81f31a544aa400f81f2003a6d5c6090be1368e6d1847e9b4f199c1049239232d368e8ae9196927b4adc179450b8a1624f26d0c35d2246252611d841b219524ee4a48939093e24ea6cdc22505da1c126cbc21921de4a5a4a4c49b093225225abc75d0e420c023d6c7ad1ff528de51b808316ad36561e9829c9b2745e410d82a30741284615882ad14212e1e07e8b108587123c1614b558d3a2f4a516cb8716bd25165168b55010625126c7cdab1c0a00026c4c19d1b11363624d8b109b1716845884d898a42330a6c3c47d08492afe32f87f0955f182c87e437186e22abc55f4d8586e60dd455a4b1187863f1c8d24b0f8e1e45540d5836682b305640624a018c8e0fcc5004afd86ca40e41c84a7f94fe47f255cc12f1cd104d609a8ce30276385209ac135026234422f3c1371a91047e2f3811f026204946f9411f9c2a047c7464aa995520de41ba8afc95532aa41b98ab89603030c84a437196322d041b88aea955b02bc058862684872c441218379155a2c024c5c68f13152aee5878aab95760dcc1ba8aaa96e72dcc5c24d83958e1a3c5624b5b8b7e458c1e18b5a8a0b2e242828bc89b0341e45d840b5816a1212213c42721cd35fe796853e975f2df48068bae970f0f0c5c34b738d222dca6bdc1571af535f63488ae89af70e0c7b64d798c1a09f26bbc427219535d62ce859b0aea3b626b6cd6d0fb935ce6f38424886b10d495e8e6a9ae3336410f8cda9adb05cc11187e294731a3451c4817a4e60c7c92247939a3e205a0e9c79303a60e7255ec695157935ae3478b689aa31e2c54b4d39871e0dee1bd89e69a6f088469b4005800a180246cc7f311b1346e1a483a49a1b08243f147058e0a468469482271e891c167b587051e6508a64eb869113c908969088d0d044a08a46a14d0d9a6a08c47b545818a8e160223cc6950d1a2be423c8ba69a0f08c411782291e5500c60198031000133fe237859699fb1a3c5b148078186201a676c4d31f55201e0588806937b1a6c5754997932e04244de49618d1e2bc24aec95d0d1e2582663c0c320b1187e0d7861f0149331633f864705e133061d2839f22ca0a648814c0181fa1b0e2d086c28b4f169c41888648b6f1df43af85b7177f18cc25e4bab80f601dc13d4b958c22060a5c8c539035241325bac4af158207940304b6b9042029a5b2c1dd23312c7e0d88930946b0aac51a4a19855a2862585c2271e0527c61138f7e92e725cc4c381db13e12c163238a0082ab04540aa8116926324c40db895c90ab215415b80a70c9600320afc02102bd122606d84888a6b14d45df47c986521f220b4c1a702d1131e03884c6828f01c40a3485d90822172120c2410c0105961a381648dab0a1c36a48479a3e211a356c0cf0d59083e111820e856f20d415b48599f862162581d22d022910f6346843c958713e42ce819c89b30de426c4ac187ae2a06402927e84e71464139443b8a262a02139c34d0915023e28c8557087612bc88887ab232a023c1394abd86660d044cf4479866611e2559c115094e3b7a54cd25d073d2a0e2848ad6950312a42b6913894ff140c2848b6894fb42b49404a7985922ad2531c50f22811e567888f0d1b723c2478587951d1529661eb84c8802300b41e580108dd7403c375415f8052005442c8825048a057c06249ff93fe2aca3f1cda71b461f8c76a4a578a122e0219dc33b0666261250acb2f06e22c2a500c64d05aa13ba49ec50912790b4e16982f2935f0f0c5974917922e09da236c46d164d2696070910a825b183c09647aba3ce1eac888499581060404000498b8d262d124bac04b031925c633b8bca92ab14242858b74871f1a541c7494781860fd24a1c677067d249e9138dfe922f442c13c49158aba2f12487c5470d0d242e015801903ed1bae3758baa9213447c87a48fd8caa128c32748d9a44e3db2469c277114609e2463c6850b3910f6281843c918320242ce48b78d1e2f3a45ac69520fd10ae2b7842b0a7922ce1c380c48ce31434338417b8b2605ea454c5510ff5122e3e0848b23e1188e31186250189228e02581f8913f0b248cf428d836614041464899893e4a7a162c68504f901362ab84c9031a013416247efa4861fbc77c812b1d0d221e1d290f1073d21fe13b90eb04f50cb60b381fd22850c560ed919705560cb2008c0110629121600884848da30044368448b8022122a04ac01101290ade00882b682db00440b6410b8022042a43dc011118121be00892aa90cf00444ca45a78022169a430c0111e412176008927a90b300448df484f802248ca423c01124b5210600890dc906f004490648318022484a414c0112375209600891bc90430044427481d8022) (ReplayFast.packedGroup 6 0x1a3c4f0444fa3be113a337ccfd16bd08862d28004817b088405e8d36846325943378a9c845708ac118466f82022e021bdc66f06f622ee9288b4c8b6b16d42f848af9ffe060232fc10113890dee3378dd3066e19bc32f837a913f0cdc551487793d21a4c4d6485390ee270a337c853064a19bc28f867e90ef1a3c4e34853864a406c4294335866a0cdc19e8a6c866b0cd44d8485390a619c6422867090df0ac415589f888f321bc23c897e90df076c0ef898c82533d7c8c94125824a34240948e8690cf23dc398c68f11f108c6713823119b108be2af89cc845708ac1178cde844302f4695413b84421cc2092c125027633ba398cd070e623472110c22b044208bc6964853866e2a4a422c69b0d1e276a41dcb290d1e2c92418c68f1709208e54980ff167d059616b837f02ca4432410c69111e11ed628d901881f3489c07c87b4900f0b5c89447f196c60f0c5c547b58a92128c6bf444fa09a113a3cfc5b512e51a2e354868f03d519c619689e88cbf488c192901a89e709348c044b9824630d2161cd870bfd093655e8061012e09341b6808f0971093604b878b06d9025e6f78096839340dc1cf41598e1e13ca04bc677152e01840ac81c9012e44420e4c15900c2072427c91f68393375c0e487a107460e320e4c68d0cf2197c3388a0e82b319dc54b879f09f216d4008868b00c2154c4ba81f9038a07248f891e708de18340ac86ff0c0a40fc7f083a082b318343d8855323ce480c4ba863f03f2071412691ff0c0a0564161479f8cee1e7c54b47b1805640223cfc5b50d161a3434a91f904c6378a3afc7a703191a2e0fa801080c31a34199806106d90cee247855110ed018619d878b00c10cee34586771796142419d468b955e0182338c1df1075189628487b0803710a401287b90c92006a048c24b22521c04048884080c316d40304503849648fc3128afc865b1a444ec416b8dc605fa030c36d060a1a34199806108e612e42a7851914b205ac0f287db150105ae25c854f00c211cc28c8a590d1a1a5489281fd1d1225ac1c6808322960cb4236816b1b66140c3dd8ba680c30c146f7868d0cee375c54b847300c2098c0fa4631859629e2030c47303aa19dc03045b1827232a22b3c3c3097914d62d58866894f185c23f44738cee2d3423990f524460042239cabd002110f634686951b8910ae2d08da6884f0c9c5b242cf859e2c120dcc22703710f662d8842686a702a4437401b80361ed20dcc459200902560b781b880f301e404a400b9382002a030cbcb05c20f0c2df87850e3e1e7a008c36d07b21a34030801104c610ac6ea8305071e19dc0ee835307862f2a215c69500224aa413183d90cee129a1ecc0b50cee14d434680b500221834030847307b105663e0855308560562030c36d1bae01846eb843d21ea12e633b8695094f47e46f442638caa18348ad40118cee2a5c13190f5087a1a3425c854f0d16159c1c683a30f421a5433887850e3e419417186310cf213e426484c3094e0f5c46e8b27002209448b446718b7e16e41df862d0ce2371433c468b84c643d46eb44b9860a1a2c2b3867709721d7c3c2871f05c618c46f444b9945e0f0c25c85be8ebf16fc3af83c3138d1e7e35482ea8ebf208c1e189708d17264454289fd14ea0f0c41184b98f061d9428483c309721fc21eccb8114ae0f6221ec0b51169027e4228f69013e1dd421e426384c60db223cc1dd13f1098e1c7826300c2098c33b834d0a321eec23c4263816a1a34345879f0ebe1e843be88231c020f0c131475f9cd61d7a3cfca0f144a28bc2848abe8ebf19e434a91f880c31464030474b87e6144c2354729878616fa368c7c911ce4662345c69517a519760ee889e8b4f1a540f54541908238da286ccff0b3913061b98b20896712c42ff40b5816a46021eec5191181029e20580a6879f0f741e785a6887b153c2cc859d0a1a477a1ecc0ff0a810d661bf83a081f306b474040b586da36dc1ac86090ca6169414e92b301f202d44878dc30ca620847b3843c816b02d430486530d0d02d630485a5016a0a742f58547100e35ca05ac0f906b2182432985a5053a4acc2f583d9079a20c448784b31b8602d421e44b38c1217ac07c83590b4a0a74329890f1ae6030c00290a107b24acc1e6840709f20e842cd837f0da23fdc2b984b286b336dc1ac883524450d663048653240220d419dc6770d2a374c5e581eb0a810bfe205927484831a3c4c840f9906a37bc32e824101f21a2a120c60909820cea07cc36d0676460407c8e710592197c41a8677069a0e7c245836f09f2143433c88bb0e961e7c3908a3905fd060e5418a9681f3060c19d885301f2289c19d81830c22169414e8241003e1a5432f86790f421d7c394823b077e28ec1ac8bb7115e2e2251dcb13115e2c32513c183172a0cea282c6950a09060e19d8a83053a0efc738818301f2289a0c1c6090305289e32f867911761e843af8a270d3628ac4578a3c944f28ec5134a838c12130632992008677130441a833b0682130243cc20917091ec6080854190f23cec33c44c1898220d434a87b115ae2974491810123f22a0c33c87a10e2e1d7c2a047b1898225c441a8695154a1a54741865f24b21c7c3d287b09d071a344b54e71906a375a32ec68d0cb922ee32f88bb22dd13061b688350a9e14642608677069a11e655984789bdf))))) (q (q (q (ReplayFast.packedGroup 6 0xef2188cd7b092a150216bcbd70d1e2f6a0dbc3491021066e1bd89910652268a0bacfbb19da3afa0b3cf9b1f2613347cc416385a229620b0cf791f1e089c6b4413f8a861c1207bc6490c9603da073c5230aed02460738165012203be32985f0804b00944c0409181221a1c07381651b55039e1bf910d2552255409f80e70b5619cc16b80ef1e9a3f64191864f0d02177c88a40ef86fe45a407783a10006444209fd169049e4aa41bf813f0e0500960128a0923e627ea09fd1690bea039c04880b1015a45a4886837f02ca1a1c31f81611e9a04fc8ef874b0af905861d08003031904fe05880ad02ce00a42168493152d039e2d5867322d20b5c954910d06fe059494e88fd02c6039c21485fb0efe14ec2d1864f24a207d423985fd182e2384373802481cf443409f9169253a10e4048824f25520dfc0b283a10582039c2cc8a96827f44340b0867305ae16ac47e929d012245a41278f3925520dfc0b2853d0b46193c484868103ea0e84001880f08a211cc2fe8c17184a309c00080250866288a048c0910a8e03ba048c0910d0a1a0c90080ef82ca2a5a048c37f221a4aa44aa86830d0a45a412782d71e7205947a681671fb20054014853501de190c33a8359058242840718425085a2abc2a88d88804b277c5048a42803716941ed86530036092c89580251aee2164414903f2276024481c85031fb214d2089c54f202103ce16482090b5a45ba072c1ed106902a615682091b3a45ba035c37906c501764b98b4513520ab450d40419ac6133c67b40399eea133c752400f80da01ac0728039001e105c0204049886e04c2020c2f711020f1c187805d0506087c41786ef0de21af438881b71bc204cc000400f882a103c072806b009201b40238055082e3f9c2028881027e05d402e80a9015a0c1c1888057022618fc32480f30f22224c8a084e5090a3c6c2cd81bb038a066c0c28da912be142c7348041001d044e0368415008e3f9c072806b082e22041888307015205d4207813f080a044c265810d068a193c2b585c1121609542d4813313e637821a2c5b1183d044e20b80471fce0394035888106220c1c0568113004e445c32785ab00d6011c7f380ad082e220408980e506220c1c01391170c9e170402485f0836f035c12e90bf03620aca098c6bf0e7241441d4831b0792172c2da4039881e105c09880e31fe23f9c01c841502eb3f040998e66807304fc03580e511020c3c02e83c7037a015c017806d080a003c0008e65033239a2007c1331bc201bc21b800f0d7e00e209fcfbd0266398a098c4171f1204cc72740e580d601241a783a100d601241a6806d01c63fc44358fe705e6005420b8881074e0174387825b21d236a41678a0107fe166c78d891c80d703941bd813f026239a4201840d082601b408f8e630002399c732870f04b636a42658857223616ba024c04900d6039672a8133082e3e62035c37b009201ac49e811e80d704fc0988e6880bb3dc40998e3a809319f402e806d12ba0d1480c806b1fce00540248047110206142f79227082a10146ba8a2502ea09ec0c6406b80ba257403680e5080a038c207806b0bde063480c834500da1e5c13d8553130d05d651381b702e9289e0fa879f1449261e5128175036e1e7e3cf898714ce076450d4a259e9e3d2c6e48f4903323d424aec05d00da0e9e440870f03090176036895d00ba3fc40238fe70a3e478405480af015a039446083dd0b360e843cb834b05da220493c8111099619b42f784e9076607f412a85a902660e9a4f9c6a31f7d1e5e8b585ef0a6d017633e895d110217bc20a859d0a8e166c0368f4d1b5227cc8b5805d0f2e09ee342827b04fa0a5475949f380da43a400a80f11fce0bcc0718d7913e52576036887d068e289433e88810e1e43a46d484151e362572512c01520dd27ce03688810e1e36a42f7879791ce0f1e3cb8f50801f1ce47de8fbf078e0ea4007493d8a2e096a43eca2510f924c6099813d19c52206440811b024e39a2440cdf302663b0243ec93103662c7c59e413b8276220241bcd4d0dd7354c2928d028a9721f43758b9e847b152c305823d106d230e3298a3488af115c8f2841e8f4f10dc7f1831a83ef012c3d381f68f2f04cc715445788ae10c43cb487d8dd6360212dc115022e005412d43b38cae0ecc49e45438a8621f4461821f1a62134467848c39a4e1344677487d90fa08b41138e988acb330c4f98a270aca230a513c9f319a6335a50bca2705620ab450b4a2794560aac59849bf89fe14044df4543944e134474e854319e5031e0638eae95731a3c4e64a258d1e499250cca2514322cd24c9c993154b26c434e89e8954749e42cb4a79a4e62bf4151868894eb030c84d4a6d9e322ae46ad4a5995fa0a6434445818b3616042ce4a57a4e645e413a4a3d927e10b251dc9990212272251cc805098928d63078fdc945f01b40c64a279a623d02512c2b11469283e10481091bd927f60978f1088e311c431346c988fa1b2236cd28d0db127e60f586a90c2e0b1a144c057051125ce4b982ab202925ce4bd82af13b90d061a0838e83cf079c4b987d692ff18443298fdc913f227c4f3428983820a2418c49758a3a40620b8c1711dc205c46d88e088b53399c73180010d4639922d3c5a70bf9079e30885a903ce17224b9c6491c4220124b2c54b0fcd0f762a783dc91bb) (q (ReplayFast.packedGroup 6 0x268c8c787830eca26f48ac919315b116be2fa83f0873327344dd8399138d085625681010cfe1c2470190190bde0ca42eb86710c8a4564164868f139a271c4f084990b422c4436589bb042a260a256c4ad0e1216bc3ef40bd817a0cac7a382231aa5203e19386f2895b19fc32284ad0e1220845c18821101e1c2470190191742473c5794821901e1c2470190190d1e2e8c57a91cf1709203e662880e80b70ab402d480f8e12203a3e6cba30d1e2e823dac3c32392159a080c1010cfe191c17887090f9a0b1c410867f0c8e0bc43da48218f9a040433f864705e21c24163848b01fe2dca407caa10d1e2a7a3e6c67f0c8a040438484ad0f9a1f7e5e2869b17b11f3633f864502021c2425685af8d1e1a445e143db9ad62db2080c5af0cfe191c17887cd02de1f7c08083da8fbf203c080c7df06620402407c67f0c8a12b433847df820219fc322870920321f7c256839d0656082433845d78412175a3efc7cd02de16bc080867f0c8e0bc43849019073a0cac10483da8f9b1c2480c839d0f9a1f7c2d781010cfe19143849019101e0cac10488ed095a1a4448e480f8b5e040433f864705e2191440784ad104210cc080480f920a0c9c47647df8b5e19fc322848b23b22cfa3e6c5af020219fc32382f10c8a1f7c8ec89c70f9a2a123efc1010cfe191c17887092032244c36d88f88f9b1c2480c86db84120c9c2ebc39d065516be080867f0b5e1b6c07f87cd09fe042421983310bae3aea3e6c48b0cfe191c17880fd11d11b6e07f85af091619fc32382f11c0603f448345af8cfe191c17880ff152513964e58e95173504063e69019101e13942d781010db516be3ef87cd203216ba407c7df0f9a122c5a880ff09c91f7e33f8645203212b43e68691172d139680c867f0c8e0bc427287cd8cfe191c178901914be191457c87cd124a040456c84ad13791f3633f864705e2406452f864523b203fc56c47b589162a4a3d6c37315691e9e0ec8a308ed715744ab45278ed61afc29387ac8f2f0c0c1a6405f80be35c411682271c450cf6198833d15891e46577919715e51dfe03685648ee33be468481371c191db655a8b211a1a24aa305cbbb12b2343457243c985ce18dc58842218b4a02e41108aad079117366ec80db019a333a2dac271110d16562a78ac10991109e2d0842703ba1f322a1c3db01fa03fc47444d793761356347817a865b03ec475417b93d205ec19643d59e7216d2054c32701510d4e8778a5683cf0f540f3404181e2010204bc097128509ce0478272865f02b41a940cf807a033a0bdc87713d205ec34689e682f705ec28f848b20320cbc1a484d5133d0cbe0bd91f123ce406493c877082f705ec1e3427f81f646da0bdc17b133e0dec3da834702ca49444e187e9134e263485e89ca82f723dc197817b131a09fc1a48543138505ee4e5832905921f2407d87150e3a1c8437187650fa220b41b789c30a3612b48a784530c9a27440bd814502960d9c4d3432f8f760cbc0db89c303d626343e2871b0f0217b42f791e113c627741f689b889ab0bdc2a99111030e01b4387853120d2159213fc2f7036e0d242f689cb1606278c6cb849909fe042433489e909aa182c4e885690eda1e4413f82f089ab12643b1875d0f021da426a84d70ab615844ec851f0b2a3aa42f789b90b9a46944ee460b836e272c27f8651105a23dc86a877f1fea182c4dc4791878e17b44f185a10eff17bc4ee432f865e0ca44d681b713191dc620a8564878f0e3c4f3436386620d8a03cc079078d0e768bc84ed07391d2e34d870288bb11744f44749855a0abc4d846c78d8e41923a0c1dd0b7e1f2c1734433841210ca39cce5b0cfa39d239bc67d1a791c360ee82b104721d0437c470396321a3c58b46ef8fbe109a2c6ca3712a1032606491750b191b9e2fe806111591afe8e18ffa88d315447f2446388fe45742414461a4ba0e82183c30708c211a47e643079f96118c7e84041860e045201cc039044601021ecc14b07b119ce1c183a08c4727c46a445fb8096450a2fac9ed130a25bc0ef899a8b7b1b9c4f08a4503b22a722dac84106c916c65f0813917f51086041805b02fe1b8c386433388420ccc19889ea88430dec21045af8d1e2b5a2d6c623247d0cce1bd833315f516a61bd8a5f066e066a2d1c5fd000115f628c8b748ad72acc6cf45438e6e49fa29ecaf30d1e2bd229dc0fd01f6294a1afc1af06bd108634784208a6b2974104898c87031dc43958da0816b365405a4245848a0e041b4450b9c6a39141118cea83f7008c03d801300fa07ec30686048a071a7457c40ed81da058a272c68f14b9124e6aa82271f0912166a58d5488a3365c195443386620caa216c4590f4d109674f8d2302463bda115c22b1c5239341168ce088432bdc19889e68827271c43c8ad8819f116421b80ce86570cac77e40cf819e41cc043432b865634bc71c8133082e3dba206d07d220d100e3a48420865704bc71c409786f6025c19543ff855a076c1988209235a465a1edc8ed01f6262200dc01f00350f6691787150ede1c9c8918949224d0f26914891680f344a412592370f720f641b484771fc201e21e3c60d049648dc3dc8477155a3f8448b43bd8c22092c11043a781f61f240d988ae86ff052c8304359869a31621a7c5bd0eca2efa188c5131c0a47c4245846f06210d163c282c9064e) (ReplayFast.packedGroup 6 0xc9466c823922320aa433940658e1e019466d87dd12c6082448f40658e1e1c743b2871b0d5e000403780670ba6088c113806509020ff420381470412247c57787e10b9e18aa0a3c70f12c62f3457687e102e6363c31582052232022c0c7811080cb174c033806500a608ac20c83bf040e258c5bd8aed097e1f840b884bd040a08040a3420780ce019402982070412080c48f8ad3097e1f840b884bd028f04f422c849d028e37ea115c3f909d2166c30588cb119204f45bd878f15a505b60b68564838f33741118e2482db03e41a480a9003a17bc3368325203201b42078415080a000414a814901e707d407981c68293000412a835305fa08ac135820912020fdc48f4079804e446410c805e80a302a400e8051029210142f78079203203e401f8349073614d402f4149a03203e42f7866d0692194414a824500f20e6c1c1814902da220a135c0631282258c490890d03ba1f9416486f905ce08e449b82a90c26149c3f3422b8fc2363c351817080a3406407c803f069217bc33681f500a20e6c02f806d081e1054202800104560a54079422b83ea071e47383ee81e71f846ff8d8f033205c2028d0191f8601441b383650e1e255407983a080a33f0c07c85ef069207d480c803f0cda194432682df00a213bc1b48405045505b688c902d09de13c432684a90872071c709816d03f209ac023841908de15ec77142958e1e0a521f7ce331c620b7671681991c5d0a5627584f081e7428414a92c30ac90146326864b05be0b74277840507f20fbc02f88610006014201fc21d0f9e0fea00ec0a9003a450436580f8803b17bc05480f9069240641df801d058e14ec45689f908c5007607c90190cda0fe4203840f069202a42f784ad0ca21284869901107ae3f2427784f5087e03a4387924f0db61bbc09b801d256203ca00ec03f1ada131c379870900b249241d6801d0e7a1bf469947098266345200ec05924920eb400e873d19921bf60de86a48de704cc68b46ef807e1c14958888f0dde088c6688d631ace00746b446ef9ef23dd47bb801d1ba11b6e36d8d29025e3be236dc1330ee112b60ea91190db6128425691408db70b1c29d81eb115a08246b286a88a7714ec48c80ff12011b2e1a4868a8ce740b41d046379c1a38cc0938dea8beb336c2e9c6cb1c850fc608a8564879334d40998d0a869f295407d891a85cf07741e182e70e361c743c0834e815317b4054434583ba36ea11ad0910ce502a605482350ab20fc480c85ef10b60d141e488b68ba31a6c1a243c9a03203e442d832503ba0f2456a8acb01fe0f0c1e8c7b50c6e1d021e4c85b106203e419280ff05921d041e1868f16b90d165798bcd1706077407f834516b50ede07c8349152508d605485ed0f99084e0ee87a6820b1c1402f80f38266084a054c3f101f20d241929019020a19ec2f781f50b76216c05480f3141628ac520820901fe168423c86f3046a1c52079c3f10bde03e4082834903ea406419285bb10b602a432880f31ff908d616486670e421e1c8ce83010ba6125c08183b681e716840ee918f0cba1e14502871f01fe0f241f58a02815303e433d8325203219440ec80f301520bac07f8399167d02a638d8781232e02a44b040f383b2172c0798ad70fb21e42079c1d90b96199c104916f01e61c6c38e87810df61d948cb921d046a0aa4031811d02561c141e88bae8b7713942dd8adf0dde2e6a2ddc0a90d1e2b82272ca070cba28c217ece41000238fc3518e3c820b0fc407c8325203219441ca85ef09ca216c2e885f5199a0414119c1dd15ae199c16482090b7504160ee85a1020a2b3407f91630f960f22082c25504120b2433381dd0b4203fc3f286f30fd61be439187890e36014c033823306020bf423f85d30f020a140828467234a21a482345f5a0322df42fa8aee8d9704f470745f5857a3f142a691d71779174607c84e510b617bc1f883250ba2197432885f50a9a481a2fac68f17622e047e28ed7178117467e290190c8913961ca901901f20c941f882550bde17d4347866115be226c44b8b9b09ca0b2410485a103ba125c36587e50fd61be4391878900ce08cc17e83010ba20a140cf861b208d1b2e07f91d916d116ee2dd91628beb40642fa8ae08c8b1a6c8e945f587e203e4192865d173d16ee3bd87850e421bf438f8301046a04744074535a23240b42b2452784fa011c29b44ad87f213ba1f8c0f906922a4c1ccd0190aa6479c0c3841504571c3c2b241018a6a08241cc40f9998a08ac07c901902020e663478a5e820312b407c870920320404194c4d5132108ae66280f9095a1c2480c8a5d02f604061ce843281f303e4080817b04560cdc72e422b81f205ec19484ad020219fc32287091c0640641cc915904560c9c56f84ff15ad08ae10c90ef043645e400b80af1fce08aa1ccc17b0db62b7c2808ae8864f0824193832a86530ca407c9019073217bc577439981f212b438490190db605ea194c0f9077e12b4080817b0b7608560ee87850e3e0cdc17540f98d1e12b42f790190e1204041f886db13c2168470189cd059208541df865109060ca408487f50916260c4ed8ccd0a02149c1cc8ebb01f2274a241c8f913c21f243e584828baf3f3c7e985cf1ef10fc62f7901915e212b480c82e10202268c0ee85a907e10856256867f0c8a380c80c82150d1e2b842f78af10b42))) (q (q (ReplayFast.packedGroup 6 0xfc04d411391ce27b41468978812b38cc7a288fb055a07aa042c613057a0254065801d099603e480c86510cf602142e08565238a01043274085812a184c15e80cb003a132c07c8349010903ce084853a819703e41a4806d1fe217bc293409592ca156405b8079003a132c07c8349203203cc12d85ef080a17b406588ad0a76025474a82c681970074265857700f2032c6fc81dd0a9503ce4b28559016e0074265901901e6041693c856481e717bc0794101a4e645e413b40f380f2007426580f90692406407980cb03ba152c285831f0bda1bfc10c40f3915a14ec04a8e950bda0b1a04ac4cb093e025449d40cb803a38cc054c4ff167d026e0ec81dd12f227bc6808a2880f3007407c8349064a406403c809b019614042f785ed015203cc8ab833b152604144cc40f381f20d24194901901f2007404d80cb0bda02a41a485ef0a0201e4265832501e604040828ab30a9e098c0fa86d11a821c5408988f311ea226447741138e2a042407d8001028e020c4db81131369051e4bd897d0227168466591b312ee36444d94105859223c44e789d713aa03ec3e2849f0b42423a080c0f3013601e48a983bf0bda17bc080817a81e7026c07c801d019617b42f7850100f20d24192901913322674196899b04c616ba065c0cb013601e400e84cb203203cc8e29021022503ce04d80cb01f200742658349203203cc065809b01f2007426583492032261407d8df71c3e06cc51d859308a503ce0848df701f63a4c2b2817700da15ac54940cb80f2219a04dc07901f200741a490190136032c47588e911e223b477388f88197026c00e80f9137e0d2403c854320322a4c065888d1331032e8e78b3e813703e41a480790a860074265901901960414079898511d204244138df70ab6045404d811681e7007480c80f90692132c03c80cb020a464c3b3871f0a860c943e280f302f5044e00e84cb2032008449341058a8623b44cb8df7022a045c93c809b924e165c00a80ad0aa2026a065c01d09fe214a054c6650cd2267200ec01d02f6007455c803b803a00ec05480cb02f6478442241018d1e120c4f240cb819619c408988528197135c2f780f9203205ec07f80cb01e71a3c4d140cb8e620c9492c871b0e3a1e043b288dd234a18cc2b340a9803a01e61cc86708077007407c817b0692090200ec5ed203203e41a4801d0bde01e401d805103ea011c7f885370579021680c805080f3406407c83490152007401d85ef010a01e44a78a89173203ec0ee863680f3406407c8325069202a400e803b00f217bc042856500c6040452a890714e22a1c065820906a6041453b80fd180203cc707410581f20d2400e80a90202241c01d901914aa082419285ef010a159403180cb06a61f8c5458a872296041411b82a904ea05a41d0410581f20d2480c8a550dee1e1c2538a8c8203406407c8325069202a400e803b0bde0214080834f01f619744a641018c6e084c0ee835315ba08247078e4301e7049c6f6408586921fcc8b6811504b6009c00a8029043220946b68929120e246c4a7894d12a608240ee83791e5d01e62f7801d01f20d2480c807903ea446430981150aca011c6a28db880f30074042901901f20c941a4807900c6032c109825b015202dc2dd82c70c6d032e52a8a8913ea46e45434085a032007407c807904b60c941a480a912ca478405b8085152603ec31b81dd14f62b745b38ed717190216483894b123624e48e5894c80f3406407c83250692007401d8079015202144b28565238a45b44428d6d120e246c4a7894d12763a52042d019003a02142b29091022d021680c80f9064a0d2400e803b020a01e610e821921de086c8bc8353002e009c05781151fce096451984e513e9014688c83f0807701b400e80a90076159403690190ca2045408b8015005202b4060809907ea184c3f3844b088e106201dc01d015240643bf8021822a118400a92b0803b02a400e805121a612842f7866d01f20d2480c8651202245041fc840f07ae493c14a84f51f9213bc0d6843f0042446403c839b256235b46f38001098e017c01d88e704aa213c22a8067032a0192033ce0f0446335a032c0cb010a17d435d80572505017e0c78cd880a300742f780a901f20d2480c816d0e1e0144036840f082a101402f8051080a105407c840f00da40640b6870f069202a400e85ef064a052202fc0f30001014607c901902da1c3c0288349015200742f7866d0ca249b403281f500be0e6c8488de70222009c00a80e904a617d40e381c100ce053c19c8d6c80cf33541118dfc80cb194407c90190cda05b400e8349015249b438780510bde0c940a382a907360194001904b00fe379c2fa810100ce071c1ab8e0b19aa04f46fd41018202419c165871d0dc605cc29e8379170a259c5e7886d0302077409e86c682e7419c38e86e3059608240b988cd12c105ce56b8aef124644b40ee83571c4904060808b230d1e2c82032d01901f20d242f786510cda49b4387832500ca1db42fa806702021a3c591410184120fdc5584067949e2982032c0f920320d242f7814707361944336926d0e1e01942fa8101121a2a849478a5a80cb03e41a490190bde051c328866d24da0c94833871b0df601940ee8067031e446408880c11fc205ca0c7ce33027a38320b9c2bb02a2099c2cf80b8828f0e8403c902c80cf) (ReplayFast.packedGroup 6 0x19120b4c69d0d1e2b1a02dc1d900b505562af856315b5053e28d801c80f301e400e4147a16a2ee40a3801d0c71051e0a38a8f029e2b8c85a8bb90a2e14748e88b8e829f051c54790b517720dec8ed8b3b003a05944ba8517162a2dbc85e8b8e828f42d45dc81b513a62b8c19881470c710036006880482931cdc6a1414793a60bdc85a8bb90bda04fc1048bb2827f0d242f68450825304e460e4113a12e0a9c1de8cc6821b197c4c741058f8235ec24a848d0a82211a07ccc2917c204ac60940f382423a5a050c34d064d01d62fd80a080df01bc346869511b5006e125801b044101c60ec817a80df01c4037886311b501c6349806f10be218c037c06f00e201ce28f801c80e3238c34788d480df01bc039810500e20d242f681b51b2e233c348810c80e303cc07c917f00ea01c40898fd5226a228400e85111111044e3b9872f1006007403a851d0a2e213443881650d7e20ca07cc01d09f244cc07c80fd0f66044c2ac880c8227007427c807500e23bac2f7881e81f301d403886d7224503ce00e80f30a2e222a079c085103201c4079887502262144401872d0dc609fc07c411390320214079887502ca20f414680f98f8605f42f440f3a32642f43b388510e3e05948e3883c80e701bc45c88a501e6224424f807100ea03e42978a930ee61cbc40180730e0503e61a485ed036a365c3f688cf0866210a079c01d09f206dc28880f9152501ce45f801d09f205940798843152601cc448851101f32cfc07f913280e7007427c8071092101be07c807301e6059400e8651022605f486a81290a2e01bc3e987b30f7e3b9c3db406f80e201bc0d980fd02f21b843b09161102a0e9c41c412980e201bc549884320021f1a089c07301e62cfc0be8ef081e705941a485ed1b2e03ca086c84b08661fe2039c073069217b40da839d01e7233c0798433021903ce4258691108501ce458874b11621944039817d21aa2a4c038806f10061cb4371912d0d1e1f4a039c01d00e6044c54988bf167e210c2f188030a220de439588910e4a02143e8407386f601c4039811315262cfc772854901e60af43fe41138d3622c2086c7f90d221fb2082c69111c503e64718691117103ce0ec87ec819706440cb8eee816f1a3c5a440a985a229e204dcc27183618a46164095870a22ca042c08509aa066a042c331066e0dec52e868f0b5101e628f8a9280cf1eec54b4065a10a09f202fc02b0c1a16cc124804d8c021aac302402d805a0f5c531402d809a0b6416d860d00be2eac03c802c80bf0134325805f00ce019203cc3cb14c5019e95981fa80cb013416c87bb00ca28e42888a9680cb013416c82db00be0f3c0fc404d90ca16942d9805f0a1e4504548850f2282128430686750caa2eac02683d70f5d017e3dd81b524a22a52028c479148101362058675021a0fe492940498e2e010617188d6807f307434340398092441a00ec5ed003900860e188a2803b17bc07c8349003a0084549401d803a01e4028805f008203e41a4801d004200e480c832500f200fc026805100be1a6c119405fa03203e41928349003a01e401f8021007247540264051a03203e41928349003a01e401f802100721744026ca93167e12640268bbb16b2077407f87b4809b19940208ae523260b24084820916ad010609490e4807300e42ec9019008217b46c94041881e010401c9019003a132c2ab8155007e01e41fc813f009a17a2020c041007217142f4404181f20d240fa80390aae19443af403981f20d2401c804100da011c7f885ef0a6e103c2644041807203e41a4801d0996406402085c700a1010600e84cb203213148e285648073010401c914b003a132c80c84c9098a1a1432491c50b92159402f802100f20074265806d082a101403281dd0a9637e407d809b0a022562032c8ab01f6019c7b18f5d1eca373c0cc8f5680bf00841db4041804200fc07c83490072452c03c801d2032103c020805f0bda17bc1eb92b100ca1fbc1a28a9280cb132c8b68d6d00ca019e26585790ac21daa032c3770a16140409b891d0791017e2f691788083103c2b2801d0996406423040398042007426580390a9215da01cc01d0996008426184a30aed008604280390bde406400e84cb01f2008412d806d00c60d242a785530a8e17b401f8079064a01042ad859123be103c7f3801921e6495c054805f03ba019421a80f3063901964818a6f104e294202fc8ad086a2b2449a882716a5010601084150b3500e601080f90692021434280cb0129008600e84cb2032041405b80850a8e153c2a985ed00f2007426580f92032166c246802107361fcc27683fd027d00861fe83a11fc2406407c9179069219ec203868b074200fc03c801d099603e480c86511bce142c0d1803922da010408b80211ada28f4848800100be131c12a82f900ce01942328306807322ac01c84d3099a37da05bc0f90692007480c84cb0bde0142042cb71203200742658084815322ac29d82c7115a08248af403fa3c200fa04dce7b1d9e046c793403f81f20d2454991e1007d02165518564807f03e41a48085007e02562f781f4807f17b40428559016e17bc01f901901f245e41cd8349003a01e408984cb2122045c0548e331ea23ccc75082fb0a7500fe2f680850ab202dc00e80a900f2007407c8349064a406404a81d911f6394c10f8e430bde)) (q (ReplayFast.packedGroup 6 0x28c09486b10e7640f40ce800b00fa323c6368c8d0752088c021407d845a4a940958c6f07524a041f3857107ca31cc2658c7908ce01f406c8c7a8147019408785b102ee0ff4203802301d2072c821813d01463112074c0e90d6204a6094810b033708b492040e98546101c39d819d01d231fc64083e70ae20ea494084cb190a0f9464181af08ce01f4404819b190d067662f8c5d07524a041f3857107ca31842658c6708ce01f406c8c6881d31cec029800b037e06746478c8d07520f9c0fd84cb09a203a4619831725c50676328822d01a60a0412b80690d6e1c4c1598395169905de2e580ee8257002c64792a518e104a60058c5701a6194432b8069062605a462a812b18b20d341878c30821f002c32883a11699042e005813d1885022e2e5800b17f6325465a8407006a08b40698caf00d20ea4358873b207a0f942338cbf0bbe31dc021c1bd1c21008e0118bf300862f9a032c0650115036634182a7035e23040cd408b8116036207cc00b0ca61a0432b81c3061e49cc46981f4811710440458103023a03e2045c6510ca6022c2f885cb0cae042c6108c13006e0d340058c1b05ee0c3c03b8c1882171944329808b0cae4464208800b06a219cc09b8c3c81b310442d84065809e002c32986550d02195c0fa87b1222e0f7c22280648117028c5f78411052901de113828304220c4a011c037006a3172009c08b0049002e005801300f6008c03b88c52321002e341810b145e042c094800b01b22f9a005c10b021e05dc32b865100160d441a6819d1ba619440ee8d38833b028c32986510caa195c5ce8b7f153642f40488b1c82ef04a43288657021e0d4405186530022459c045410f8146043a094c68313820632085c10b0caa195c32885a700161a0c328865517c2105c20a8ac31851042e085865701461a0c32886810252305401f8123069a0c3c60941298146194c32886550cae1b9c08e812f04a63112085c0630caa002c3288129021614840ce8c4f025e30a2094c63b0c82194432b853104b20d42085c6830caa195c085859d0802166417f80a30016194c3288681035a4b040878027002a445c17a8129053611f4453884f01be068400885fd04b904a6329863d0c7619446cc410b8d06194c31e863b0ca210442cb8565035a042c6d2410f988a1a0c3408bef025e00fa06ccc3f025e305a005c00b0147195c042400b81de172c265817705ee03641358129051a028c26f84dd0816104408780d10016083c15e410f80a631046258c4718a23134624828f0346119406a83e70e8a07aa005c0a30ca609fc0bb80d9025203bc13584df0822102c26e828d00a6043c2e584cb0d061a0432b8205001607d491582b9031a095422a910f1dba0adc13382bd825e306215bcca7194632943518c0a84cf0344029828f038241441f4812f1845081662a8c6718be316c62e8c6308ca0a3c10283e681470a3413f817701b218ec094826b021e0bdc07785cb099618f431f82b7200e1b2415c8267014604f461f40a3814604f462040a3837a088c10780a301a2413c6254267989e31dc6548c6501a20a3c13342b98ca6195c6da884f03e90ade1f980ee851b03bc1f9828d02ee036431d826b021e03bc31e863f218a401c14d86c90b62038c7f3801325850a3606c812904d603bc2e584cb09be137420b8bfd17d22f945fa8bf108ca015c147841107d22fe4102c745040904a613f839b051a04a45f7428d84fe0e6c1468295988a04f464f428d84fe0e6c13584dd1942137c64d8c4501a20364195817705ee03bc2e58681081610441078c99193a31642c5800b085a3022135c0d902ee09fc077863b0c820c841cd929881b309fc07785cb0c7e177c2f2828d08d6105c135839b01b20a546258c53185e311c149819f081610446248c4d01aa01ba06cc0ef0c7e11ac20b85cb17c62f945ff8bf517e2064c149840b08222fcc5fc80d900dd0a560978123182509ae1358c34851b05dc18b907504fd05de0bb86510cae0a341a68129882e04a2146c27f05760ae451f8651051a030443d8a96851b09fc15d82b9147e194432b834d17de0e7c62290ed097105de13f86530ca2195c0fa8177004a0d620bbc65302ed09fe3288b4c81df1944077426b97de048c6224267837a088c87b910084cb194432b8d5f03ba05ea12ec025182d09661cd83230699094e1878c2e848f091c914844c803f0f3415b401b9036007c00d42499036006a122c0cd04ba0aca120c2bf1e7908fe4f581db17a908de5858d0e846708fc468422b8b9e3ea2045c68d0b7900b68c08677152e1a541bd82330d1a1a54115837b0d1a1a5401686790cb62f6411b8dd723d2022a11bc5eb121100b6016839f070e0e143ed8809005a0e7c3ed83a50576025434a837b046615cc289859a805b1a541bd86770686375c119802d179603fc28486208467196421e867884571424045c7bb171101be037808a843b01bc27d420780de1b52102c06f1b79080603786a483f701bc35041eb80de1b320e3c06f0d890706037873e825304a464f419b88fa02920c8c45d0e9228841588982831f09941d24181878607740b483d0820343bc0804169866205a207ac0f5169d05f65a389af166505e658080a482ef093445a416982d205ce1a0833282d30dec0b48af9067a007428f8d7c82db1a4c57c416986f605a41bd801d0a3e) (ReplayFast.packedGroup 6 0x843418a2e804701b4010c0210086002c07785cb004600bc01a8bed18fa31b44fb86ed207a1ac400580690066306a01ac02f004603bc2e580210086002c32986810cae00fc0fa825511a606ec01a89f7009e31d414192a30de240f438886b105660e5401c404f801627dc32b86810ca607d446981bb04aa19441e385cb009e0e5402980690066306404d81b90bba308a029c6b10d6e40f438992a305660a04635404f8ca2195c340800b0ca607d446981bb0b960cfc01c86b1207a4a8c1a8832a807301a40199230806b195c01186810016194c01f81f511a606ec13c8651005e0f1c07785cb0042010c5fc8be90c524a8c5ff86f50bba1d14032402f804603bc01080430016194c340865702d200e40fa8279005e00d45fc8be917de2fac14180db0ca6195c0fa82550b96194486b834d072a0bdc46886f50de21d1438882b50c522ffc2ee8064806b089c60c812f188100be011800b004205a4077804319262fb463e8c6d191200bc646840b014500be2e5800b0ca2195c0178c8f06361d0c817834d05ee2342017c00b0802028a011c0430016194c3288657004607d40e281f304aa445c017804f006a324c5f68c07191a306c88384370262323c09b8401192900d601a8023038a445c027802f0ca6195c0fa825503e603bc01080430ca2014c1138c75180a31bc60c9107086e1b04098875b18e204dc2ea85dd080232fa029c0430cae008c0f981c5222e013c017865303ea0954077865117f22f7c5f99107086e1b04098875b17ea17542ee8bfe806b195c01181f30086071488b804f005e194c0fa825501de00840058651078e00d42e6805317f22f7c5f98629220e10dc5ff81310bba2fd2029c5cb0ca6194432a865700a631d46078c27050601a403b80c90d6e0bdc0b7810d0e26018415986930461014e2e5862900a631bc65881b90bba32aa029c5cb02a61ac4359873b0d7a0c6c8838c110bba303201ac00b19262fb46038c8d081a054a011c00b007e315c0108c6d037a2fb401a804313ee324c3288039078e03bc2e5865500460954880820f03c61ac4359873b207a1ba410681e1254e1a5416485dd138a323c44e831b0f1a19a424c83af206500fe328802100720f1c07785cb0086002c340803f00a62fe45f48629254a2ffc37a80230bba1d1413e806597ea4a0418d8bf680a703bc328802100720f1c01f85cb0086002c34089f700a631d43148c7b0046177413e8c7122021ac439d9099063631cc1d88c6e80a703bc328802100720f1c01f80350b964a9481e86b1062500fe2e5802100862f9c62a8c63037218a462f85dd18d100e601c803f17ce089c62a403f845a02ea01cc00b17da315c1118c6c804703bc2e586530ca2008c010800b0cae0f1c01c8c570d2a009201cc5cb0c5200e45f38c5518d206e42ee8c5e8073194c32886570025008e010804300162fe463a8c9318c627dc113828b2549008632986510be200e402186530ca2195c2f2802103ea008c5fc8be70bbe2ffc3148d5f02f611e40ec8a408047179401080390086008c2ef86510ca6195c5a6839503ea172c205803f00a618a46348cbf045a00d40128065196e13f444e40658caa195c488898880a718ec32886570c7e05ec0b4822d18b2319402984f5061e0d32029c6510caa29fa01fccbd1966318c143822d006a066c35886b70e761c4c940824519720ec460740238ca6195c2f2802103ea00e42e580430bbe008c0378cb28047008c2e5803f196e32c4634831b215a066a01fc62902f608b462f8c5d06361d0c82887770eae085c34884888043095401c85cb0086002c32986510d0218fc0108bf90bbe2ffc314817b02d22fbc01f806508162f9c13b8bfb04ca49cc5e8830f0f7a10f201fcbf90c520a1c5fa80db17e60c6c3a187130eee0ad43498216804300e402186530cae014c01f8cb30bbe32dc314817b02d208b464d8c5f00ca008484080f9195630346528c39086e067c103403f8bbe095401c85cb0086194c32b807d00de00fc658803706361cf43a286bd0d72441c0cd8c11004231a201fc00b008627dc01c85cb0d06194c32886810cae18a46af817b02d208b40458c591932008460480cf007d022e12a86510cae0d3431486530cae0c24187808b186230dc0108c031826033e07d80ce81170a1c32986570116316c65180210d5a302a045c629050e116430e821c80df002c4fb86510cae32f4656828700de021464e834d06120c3c653819f187501f6005868100ca09f413b83b100fa318c65c803514fa066a03ec07d18d232ec01a819b215a426203ed27306f60a1c314817b045a318462c879b0f3a0c3c62d819f186100e62e5804300161a046498bed0bca177c06a8c8f192e00e40458c0701b209dc939837b19121e741878c8b18660a4c0cf806f0f3601f464640d98016010c2e58bed0bca323c2ef8c971926022c603803918ae3e34329863d0ca21a0432b8b4d004a025c00885bd191210bc06c8c8d076217fa06cc05301aa002c3288657063641443ab834d07560c241878619191630cc0cf81c08147042c64a408b8016324c01c8c570ca61944340865700fe09f400940398016194c328865700ca4aec01081f5191a00bc6038255007101f61d88c9080cb013c95d4043882201943298651008631941fe808b0be1010e2d8810f00ca05dc1fe84070046)))) (q (q (ReplayFast.packedGroup 6 0x2740ce8041009a357c1568420813b0bac38e804502d5004e1a681f5002638a204cc0750001025604c8083033d02365e5871d0eca381a03ec72109b21a3c0d04045a04a020c0e0403f80f6005634780b48007000c03980a11795000e039800301fa1b62001c0031c31002e2a9834d01f5000e2a981872222011400180af0162037c1d083a5001614541a3835e8017444400180df074a0e8405880af0aa6061c0059029069a07ec1af400b8aa6061c888800301be0e841d28045011a02c40d487c101220c3418185890192056c28990fe800701142a98187019e4444001839700da14c4005820b22420d84186807c8017154c0c380452222000c01f8513072e01b42988b91019e1f0440981a9012a0994005809104e20054012809c812b154c0c380452222000c01f8513072e01b42988b910f82204c04a800b869a154c54186070b66192c00582f2807f44442a980fb0cfa0112001c045073e19f406783a10582154c0c381a9214201bc14d82972222000c022839f072e1f0442e851321fe097401f86430c0d00fe0c381a90742428487f825d0b12000c0a7803f0c0e192c17985c300ca002a0a7c3230c96181a070c1d91a7101160a783a12222479c2a98187035214340378449008a0054070848b003a1f0442e856504e20964913414fa222479c07085530a1a061c0d480cf0f820254420848f1426453400a827104b204642b240fb874a00e406f85b4814312bc28c821d01421eec2a79251095e146455184090ac902860a781a50d1e028407d805e845708ac7dd42718a46408a010c53f004109ae2a2802084cf10a401042658ade008212ec539004109662b6802082bb057401042538a9a0082127c547004109362548020824b0494212401b8c12006a124c16905cd091e0b4915e848b053c139423f8c1a091a11ec5190b2908e60b4870c846320fc2d641fb9a3e07ea035c16900d5087606787aa815705a4055421782d245da108c1690471010e0578042841f183440d420d81620cba01dc4cb0075081e0428ecc840b05a431141fb836e0c420fbc22319e907ce7a98f73043e3e2a0f8c649096507a6785867d1e45079e0bb812b014206045bc40f781ee1ea20adc15b004100360068b7683cb00341dd41e3801a08fa0f0c00d1289077e006889e83a300342c641cb801a168a0e4c00d05ad0706006866e837f00343f841bd801a20ea0ddc00d185506e60068a2c834b00340d241ad801a23920d1c00d11bd06860068ba4833f0034567419d801a29ca0cdc00d16bd060e006896882ef00344f54153801a29220a3c00d149904c60068bc6825b00345ee412b801a2d8a089c00d165103960068ba8816b003457d40a3801a2c92050c00d154d02660068a0c80f7003457b405f801a25b2026c00d13f50106006898e806b00344d0402d89460082008c5510135003634a8011001a41fa008c03500824acc008802d0c1a01341a0867706da079c12486950d1a2f2c593896b01460f6401040118022375a016c0111bae00441c7805f03ea01ec04c81d900220d040068677115a0bac714871f069a1e94016409980f6017c1a0800d11fe1894514407b8022017c0fa8aaf08e5017e02f8db706d9017e05a805f071e0e340ec869500220d0403d871f0e321e94016863101321a34892896b171226545b040998b4a1a540268677047a00843468bcb164e11b41c0407ba0ca17dc175405fa30201340488817071e1a5400886770d1a2be40508bd880231a3400840438186010a024c049148e0ac450e404985560ab45a44011808220d40f4801101ca4acc02f80491502010407286030cee1a54182838d179625ac04180fd0001017e34b86951791013600685eb11690126008860f0aa204b41e981a1091e02642cc80ad0aaa113a020c00d116900460f88834801b00341bd84f2801b044c33b812b02620044324864d094a128c279802d0f421df438b847303aa16fc2dc83bf0c6a0104306805f009a01ec00682e3095e2992020c4f324a213cc01687a10efa04ac23981d50b7218d438b81310226098c020401189e604c401687a10efa0044095847303aa16fc1df87d70d310046928812b0262004401687a10efa07542df83bf0fae16e431a804880bf1dd402f413189e625c401687a10efa04ac098872903aa11ca09cc0cf152d04c6182812b8226008c1b6412988760082089c38d230209341bd802d0f420e8c33b869524a2357a087c2f715522852086c553007209c4888410b81fa20b427f918681f3145c00e40ef871221fa074c1e505a5036e0ef82ea81b32cd43478b368017002c0fb40cf8016480a064c00b0f5d02ee005893e8147002c487409b8016386a04bc00b1fc9022e00584e280fb002c0e840778016493a037c00b240101960058fe880c300746d640538016481a027c0970665010e12783d4807f0d340e4403980161a1a01ac677030500ce9598113035e40a43a780c4805f003c7834021828e008459c801d0a3e1a445d6402580160faa010c0211769008e005846880431a340a3400b8042194c34086570016011c0fa9117038a36e2005c021082e008c09c802f0042002c32986510d02195c632802500da09f2011c6810016008c13e802f0ca6194432b825c805f195432b80330d1a00bc35440338caa0084341803318521a3420a859d0a0900ce20b8020805f) (q (ReplayFast.packedGroup 6 0x264c4ff8169065608246c1869d216d0096012803380e6002a012c00b005a008c3f4802524ba47d43d1851f02810096012802d8016147c8b54027823e096c09a8afe804b002c3f482f1053e047a011c00b0a3e0bba00dc01b045e272200dc55d0ac6276a00cc00b003a21f43ca40158a9e0184005c00b1699003682886ce8017002c006802d152d002e0068a9704c6409400581c1155e0032005c015001600341228a96801705cc0058dd300162a5c001842f003234e436c8083002a2a5c21780030016076401a80410e360514385825f04c208ec154836900ea0daa00ccdd301c206f436c814b0081005600a9091070e0e8200ac00d152e153c01d85190099002e9288a9700160054006808f00062abc13186d9003205cc006803b0d1e40940e081bd00f61f5403e86dc803300b4006400b801a023c68f823d004e00640058251013100660068d1f0af9005600681ad0afa0034047805f155e04ac001809f028e020c000400d952e00340198b4c801b2d3400a800d004a2de454b80030bd6013c0f280670f6a1e2c09540158036374a006cd39169a006c6e992511796008c0e0801b1ba600540f681e503aa2a5c5a6800d000600643da868f009d00560068015001a1a3c0218023152e2de40958b4d0036374c2f581e5037e068c12a8003019e16dc022805f0e46013c3da85671622075c3ae87670c6a1dbc39386e522861834089809d015640740a591230a5605fc1ae841d032e020418c404f8936126409480e4808b18b43178b10808702545a640258d1e0032011c01b1aa2374a00dca97001a1a3c00d80110255006e0b9800d0d1e008c812801b0db22d34001817703b2370402d4023801a1a3c5a6800305c2006401181e70bd6079200dc139169a003454b837d204a000c2a9816903b20ab4175871b0e16098403f818c801b026c00688c3001a1e2c6af8551169a000c5e581e50aaa00940c1801b0146025c0a9804f14fe002c04680da803706846af81df217900365e58b4d152e000c021800d0fee0682006cb4d152e02cc00d8071001a028c04881c902a605ec001819b025a22ec03d806b0e462a0c36f81830faa02d2021c09103922d3454b80b3003601c40bd812d0eba1c84021800d014601ac928807a80871d9c372875d0ed21dbc0488b4d152e02cc00d807102f605a4170812d0336068453f80b5008a14a42b4841b00f62a0c2d286090c060b0c1a180431bb902d61278609232902462f580b2803702cc5a68a97003601c62f580188037357c0598b4d152e000c5e5819b02a601c431a81731cfe0b940d0871d001a1b8c00d407182a6357c0388d5f169a02d416582c90146024403d40b583362f2c0a98d5f01662d3454b8003025a0ba438a871d0dc602d40d0800d0037006c05187d515061b6205ac4990cc61a9a00dc24f0a26096470c8d41003502ce0f280b502a605ec0ed819b17962d3454b80030be202cc3da404582a6000c2ad8e19030601143ea80a2816b2d3454b85f10336000c0f28bcb1a7206046af812d019e060c05985670eba02d439387630f0206e4928807b0b7e07548a1837f014502d6306809c8167126424d81290341029e3e685631229025600c8a96803f092c1b282df246e1ee423b83690c1a08c49438fe104ce245a009cb0f01e20442006c0130076003454b809500f6011400881c105922f2c0dd817b04920794301801e801b02545a68045001a1a3c0a380a702d20df2053c68f016a1b643e2871b0e162a5c00881c100b60df2006c0450076000c34d800c81330b4405340459ba62d3454b80030db2004402280988137026c098403585d60ba40b482c90069029e81c928706d502867e085d713fd019e0f18146807744f4033854f0a2200ec6d6409b8d2204b204ac0911699004e04a8609002502560378a9680272a5c09c8095169a000c0488012812b025409c91e302ae2d3408281fb0be221cc2d590ff172211f485087510c0d01360268596812b05748f1404d8a1a43fa01fc2d11bb643fa01cc253007100ce2f888c3003217c454186030006007e02180008037010c0e540198be2033c308897f012a027400d801f134a4acc2d2823f0032202200fc01b0be2101c14e401b8be2184404e809512fe033c00d804d053a17cc1e68758803717c400d85f1012a25fc067801f0066007c04d803e803f02542cc801f049d026e2f880950135027612780388137033c4bf804d03de1844029820f044207c42f9824f23061d641d283a100520c3418180c88067184417b82210066460c1d04095891a17c430885a501360254053859a813711d416140958be218442d28701016225fc06782210be207b46e980850476000c0ea815105d61c541d0872706de431c0de401f812a006605680b30be2033c4bf8611009a169411085f30dfe1d64014801916d6007c0a883a1070e215204ac5f1019e25fc026820f0e9e025442780c5041a0e941869028812b25fc10785f30e9e213c3ac80c50052006405d820d003e01d63cb83a4809b18441508220805b00b493f4043808a1b62005c00b008644340ae86d88017013402186d9049e05740058188809b093c01c860900861b64168824f02ba06241b5826905e5010e11a80030122093c04d80390c12004c16880430f2620240b780750b320f742ad8259000202540f0882703a1004e0b980128083) (ReplayFast.packedGroup 6 0xc00585ed24c639e403c806b0bde2f3c30692af1c82088c2e78ce7080a39ba03cc00b000629d4845806b04aa17b42f78061009e498c0ee8e790c1a4abc720822319ce10140718eb31cde207414c85cf1c92399c5a18375046501d60388075004d01c600582a91c6201ac2f6807080eb002c1548e3100d617b426a8071845a087c6738e41231a01b413a406b8006002c2f78061057e394402e806b03ea38c423c869d0f3d01ae00182e1009e0642030ce1d0016147400a84c9081e339c09e8e74809f1a44001801d00761354030804f00d601c48a1838a80e301c4001800b0076010c03a8073800600ec054406b801600ec03980030016013c01d804300f201ac03ac38b00e901e6001800b00861e8c8fa80758cfa3f02035c003007601ac00580430cfa0582027c00b000600ec021804f05da01d4587867d1cea12ac76540078006001a03ac003001600ec1b88aab0a3e39d407e85f9118e4822039c5ed21dd013e001800b06de00ec03992730d120dc428f85ed1ec2086c8bc8219015e3e3c00b822d1fce013a039c36f00e3002c001803b008619f42f68f611ef2088c10f804f1f1e101407190b322860282030c06700c101ae003816280cf04840938e1c80c3135400e805b800613e401d806100b60b445878e91026637d202dc00b000601b402d803b00ce0dc4463859d0b36482429981710bf1019e0078f1680c3017c67381331a31017e09e81371c39016e001803b071647d416880a9161e3a9c8a180ed0f463ac41138cf8807f16742cd803f049d013e00580430cfa35a2026c003016d01160bd868f004d010e00480850086353c786812f1cb5010e00480851e1a105c7d881331cb50106001802702d20644120402f8016002433e8014804f000c5524023800636b200ec0031bbd006e0058515049e09642cb40059cc2000e005801d0cfa000c005802700460214002802f003a13e400d849900e612ec85e87670da6010c0a1804102ca1c0c0d9892d0d1e24aa021c00b004600740818417040d01060118085004e132c54c8df08037002c00d8073167d009e00d802707b6002c013801b003a145459f4027805e03fc00585ef001600bc07c8073004e008c042801d0082095420884170802102c72d8ce11cb2395c3518001008638a40ee8a7b0d362e6a021c023010a001401c81d320960cac1138e4c8083002c07c80270046021401781f5042638a2013c17b001600740138ab8807317b400540038046006c0018822804b0b2c1648ab6800b0014012839f074a0a6416080df03090016012800501f60622002c00b01f201cc12980e70d0a007401183a5010a100420b82bb04aa009440085ed073e0a640c2818f04da024c00280f70a5a06ac87681170656115417b8039014e010441b903f090901060208ef71e02088c6d74041825e032c06882891c8d00e672f89fd1aa5009600580f9244e0092017c00b004601e2013c5150ce1009600584db0039008e00583490011006e005851d0039002601d8023001205a433840098016006c01180090bda08a2004c00b004a006c017802300123fb41c58393003a06dc2f6839d027e2c0c0d787cd082e02f4020810903ee0492004c00b0bda002c01787790656009400d8023004e145c3e6925d009a4ab491290630c3e346c660825504de09b4205841108021e540218041008a042401c8eb90012162c4ad40439d7a048c6a94027801600bc012801d1b7e47d43d18140804b010c012802680872044005401b8016204400585cb005e009402d805f003a006c3138b0108fa11ec0b3401b8016017c00e805b004a008c027801b02f23e64783813d080a352200dc00b0b96016c02f804f24ce00740178025003645b46df8eed1f2a3e6c292882b04d5006e02d805f009e172c012801b1f323ad42678f9a8037002c017821b0656499c00e802316020e441fa81a7077209ac00d8fb71f5a3c44202813d0dd5006e00d8042809f002c00e802f0b96086c1958025004648ec6df8179009d017e02d802f0b96086c195802309f2017c58180610802105c2058411090a019c07380a508aa11d40358fa11f6a3ebc06a84570862107c39a87530d36121a035c0570522173c75b8fa51f3e3e8c06a841f0e9a041c0f54067801600bc2e5821b065605d42e78eb7024607a2030c32b004a100491d405f80b600bc2e5802500be189c060847d08f6045c91e8f9a80bf00bc2e5806680b700bc2e5805b00be0184033c627244a331a030c5cb004a189c238845508ee11ec7cb8f951f260eb420583e31f22100c39e405f801600bc0128023003a189c5c98471160211f4030405b960600bc2e5821b06560094011805f00ce01ac7ce8ebf029a016a035c32b0b9e100475b805b882e1214091805a80cf002c01785cb04360cac0128023003a05e45c9923b07fa108a02fc05f080210140a040619f363e642c28f9680bf00bc2e5821b0656008c1158b9300be104402d858b1f4a173c7da405f86561d1c2c3805b9e16173c789404f86561d1c11584cf099a3ada017c00b005e0a6468d804d805e48941c54045801606dc2f6801b80360824053402f804a00bc57f402586de0e7c012404382aa46d457540418f9a2b9c2b08af4807706d400540358d1e1eb45624033958e0ac457c402d89a21f32012cdad00474894005802d004617b487780250066))) (q (q (ReplayFast.packedGroup 6 0xde01d801d0c2e05ec349803703ba020a01bc0a3006e026c041c0170105026e8d1809a8147183402488070496028c03480a48147183412580ee80ef34742e78d2680c31a44030402f81461a4c17b86170cc205ec10480a7011a03d401b82cd06c61c8c3be817b0b96012403a8017010616848cb879900ca125c306919500ee00bc7b880050a0e126c1278060814f05ec10482f70c2a0b4403980d9009201d400b809f0106019410b842b232e0f843bd876f0156024c27884f50ab6376c24b824d0ffe029a055c20902123aa409b8a0e81471a4c05186170101027e30682d101b2027c12580a59b721592051c2e105ee014204fc883246e44ac125811f0c9640e200cc0190215002e00c800a80072364001409b80324192042c30f000501d604f800280e30064175406b80320c02034c30b0005014603a8002802b0054264404980d6000a021c68f024101063498b54806744bc10840038006008a014c0bd0562007a009c1ab00260232001c0a10005007e22d8050801301244be8071055e05ea001c09b0006007c004807901da005c0fa8019008a00a401984791e7a0124349807b084e0202019c693010500a6347801e800703b40048085000500660b480448007028c00c80030182045a001c041014600648b680030066026c00f9279022a045c01480f1017e03e41fa83670c4e010c5358de501f6179a021c32b040a04bc06440418146497400c402d81f2047a00cc1410007026c019801901f2041c05b80e3023e2074020840500060d94323806880070cac00f800301463ad491d8f93005a3e62020c06d0032038c08380f9023e026c05b80330656028c00f916d023206141ad802902be034c1fa923b0d26025a00cc023082a006403682c50b39006602380191fcd000e06480fb0412000a00cc40f0012011c00b9119082a101412a80a3015a02c406e81190a6e06342ce857f003100ce04d80ed0432497c37f401f803e00e400480ab004e03b48bc832b024e00aa00fc09b003e00ae02a80258d3a2f6200fc017004e0024055802b0656082400f80630261007e02180170082009c00480ab00560cac1048033017e02bc09d812f03aa0a9c0118009015603b40678a5f15e2007c012919e8087005c0138009015600ac1958033018610141fe813b044a010c3d883f5014a04d42c78236805700cc15180c301da04b400480ab1efe3e0c10c81cd00564634051836507ea49a439980e0825b00cc0768219054a1bfc0904033825a009c00480ab065608240198063002e04c60768af914be2bc411c805e8067009c112800901560cac1048033026234f209acbc90d3a013a098c1371c9900ce01380ed006504be1958493090a173c8014041801207d42de8040825b03b410d409b813601a2095c219043600ac4a341298d1e0152087c16d00f5036e08780db15a1049e104850300bd00d6021806b1ec1000e00180348067000c01940138006004a077c00301dd01260018048821f000c087400b8292002a07ac00301e90496001817c8247000c50841218006064208fc00323d9044e001827a80bb000c02e4107800629d2082c0031431040e0018a1681f7000c4c940f98006422a07bc00302c503b644a800a81cf000c58040e580060dc2070c0030485037e001898a81b7000c55440d980062c3a06ac00320ed034e00185f881a3000c35a40cb8006176a064c00313fd031600184e6817b000c3cf40bb80062aea05bc00324c502d600192648167000c8fa40ab80060cd2054c00323f5029e0019154814b1fa400540a39c06002a050c51f0015027e33d800a813b19b4005409b8cd6002a04cc003165d025e001892e812b000c499409380060362048c0031655023e0018b2c811b000c1c5408380062d12040c00314d101fe0018b4280fb000c5a4407b80062b1203cc003057d01d6001834a80e3000c4d5406b8cfa002a034c67f0015019e0018a2080cb000c50f406180062cf202fc003158d016e0018b4e80af000c5a3405580062d2a027c0031681012e28d800a806f000c58440318d262f6200bc5ef0015003600585ef0bda01ac03880751ca2003400b8ce700fe07e40258045044e39048c6844c802f002c00680710bda17bc02183250e72018402a80471c8207e4170803b009e009c20980670a0e016a006c00b00be39cc03a8e5100e201ac2f78043064a1ce433d806501d2070c0e28e411c92015c00b8ce7080a103c03e8e6f1cda387473b857101ae065c232800c802f002c03881c31c8200ac00b805f1ce601d4728806b04aa17bc030822702f600dc73683df085e110400080310e0e41f470b4037844e034c01b807900d1017e005807b00be339a03fc00b00ea394403585ed00c20b8401d804f01d2009c10c82271c8101ee03a8e5100d60954202840f1cde39b422f807f0d7a01ea03fc0751ca201c402a8e410506010c70e80d7080a39bc02c840f1cda1cf40e390cf032606542658df51cce0c2c12d407d8962183402984430a4d01ee889806d000101e614186b70e260ed203ac07100ea3fc467340758016017e021832500be1ce2038c00b000601ac2f68043064a1ce433e80611c6201d4170803b009e03a48a1802704320bcc1c580711c820b547338e510446104c4ff908b19ce082427f8111080a178457040759c6201d402280031ca201e40ee8dde80f3) (ReplayFast.packedGroup 6 0x4c2658019002a01ec12d859d022601e4000800b018d006600180110092008c3d180ad0162160200ac00300120124011801122861e8c058803e802710140014011882a000a007c06d0005003601d8009801e001e01c80230006001c0508415001216742a8824f0d2601c424d800d00e2168434e896b170e2d82004c003014210548f340078d260092002c063000700e40028003009a1a4c00140058006001c002803b006d001e0018007000a01143498071005e11fc6d187890efa0fb43478065011e22a40304007802e037c001c00d000e016c003802b000a000c01d801301d2086457c80270b4208244b5807101fa06c400c8ba7002a141c5e480110012006a00ac0491dfd004e0138013062a292a009c00500762be2003c00300561a740028071004e168401d805f012a0ffc07e806701d208640038507010a013c008801b1b1a0262003c005004e00ec02f83ff00ce082404a804900e2300404c88a9016a3bfa001c01700560014013803b0006001c009869d00e2017c333820907fe019c8b3809900861b0c1f69147023a1e0c391876520b601aa009c13700e2004c34e80848027008c0248005004e168401d855300de004c588869d0132017c30983ff00cd004e01d84970936096401040099b1a2d82003c05b00561a7c002802700762be45e483150aa6014c05440038072000c00e8005001e011c00b8045179e08e45ec40038006160c01140038076002427c8003002a1c3c0098f6d01ca004c0434003800600ec00484f90072001c2aa80150e1e004c00f8f6d017e03042ba86270b36165c6a3840707fa154c12780331a2234fc6828d571aba2c1c6ac4015802a002200fc0170076002427c870f002604447b6801f010e00a406580db0786344c0998ce48017005c022803b0192032c062803503b6002a003c03b005a002427c80390aaa006c0188007010e00ce01d802901a6126c07e8032800f0b4400382f28067005c01d80c90196362c06d4031821a01e200ac4f90ac9000e01d8003011a002427c807109fe03840434003801213e4001856480130124004400b8066458a004c045009634d400a800f007600e400580b7007a0022005c04b1a6a002c6b18015001e00ec01c8d6f0b9e002403c802d013e00c2004c017002a00e403f80750096003c0388d9b0012024402083c31ac1012e00a800f007600e4039918d22f243bc10c84ed24be34ec6a18d29039e356c6b78257019200bc05c80668017005c00a800f007600e4005807322f2086409584ed24be350c0458d5b07f2062c01a8d610086184c080400b802e005401c804b00fe003c02a803b00e20fe46b083c30122002403c802d020e03e405b87fb115213840c5400980720054038800b0012459c67480fd012d012e69a8015001e00ec01ec209006e017a018c0c91ab5005601c8045007a356c025801509da039c69a90971ade00c4104802f15f100c601c804b0061005601c803b003a00144058014809700f46ad80450562350c03c802d01f2028c06a403d86de011401e804b00760b4403980d91a6a33ec17d80510562350c45e807880a300ec087404b808a00e400e8005009608e4018404b802e00f41b7804500722f345e782b106ea350c576880700f100f600b8045007200f401d801d000a012c11c8b1b06e62f3a025c4c117b100f634e803c808f1a4c007404380960492020c04b076500a602580ba803f012c424401580962e0a007c039001e001403e400f807204a4002c005001b005c020400580e2007407f801d008a439400e821500890006000807b0086012c0228081000a012402880ff00d2005c0fa801f0c6d0006090800f082a103c2028015005201b4347804b002e07d400280450102007c07f800d05ba0002014c00f008a00ec0149143006b01dc01e402980960114090800f002a001427f8105002e017401a803b007200240178661080a01d402481fd0f46011c27780ad155a3a2424b811101e61a247259057007a0d5409140158096048401c8009005e198400b805d080a103c20a800500c601140248029007600d400a81fd0f4602b455681111e5239f408d8ed0806b00ec0ea81db22860312014c04b00ba001402281f50052005614280491df238cc7aa80351eb6035c0ca83c5078212d402c8459048e415c0e3820301d60802007c0450092003c2078f191c2a005478a408794da24c470a81371a21004e01d801280f700ec04680b300f5001e01d800701ed0216025800509fe024a03dc7a3228501de15680c4807b00f46c2920480e3012c0024021813a056401040418082037c02b404b8046153c93e804b080e132201ec0f500f500de347803c805f00dc0178617007b1a4c03d4037806e00ec30b80850c36026c0bd8017003e07d403c8049014a017412381ff0b9e00f403b83f91a4a01c400ac4b7002a040a01ec17b002e007c0fa807900da105420784051b963d640f980cd007a10dc24387550d7a022404382ab02de034403840a59a4201b420a840f080a371c7a18f3f03323d0204dc0370076185c0bd8017003e07d403c8085026e04f477a8071803e01748b187850e3e01c4040c86f0101021601b803b0092186c30b801702f601e40fa801f1e8a017404d8705010a1fba04dc17b0092018c0368415081e10146e680351eaa3d6c06684370b9e121c10b84f70ea9)) (q (ReplayFast.packedGroup 1 0x15a000c039000e000c0098009009200140228007001a000404982cf05e6075401e8246800704a403e4001801a008c008800f0006001401c80090092) (ReplayFast.packedGroup 0 0x868f0005000600080070105000e0008007002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25393 : (runProg 6 (evenMask 217) (s25393,get4 s25393 0) p25393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h94 h100 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25393 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4248,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z919,Z5209,Z919,Z919⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6030 u74 74),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7058 u74 74),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z262,(R Z4579 u120 120),Z262,Z262⟩,⟨(R u7 Z1132 7),(R Z5379 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z6466,Z2030,Z2030⟩,⟨(R u126 Z3204 126),Z7175,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z459,Z4937,Z459,Z459⟩,⟨Z1365,Z5512,Z1365,Z1365⟩,⟨(R u12 Z2249 12),Z6765,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3521,(R Z7424 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5071 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1581,(R Z5778 u127 127),Z1581,Z1581⟩,⟨(R Z2453 u127 127),(R Z6892 u74 74),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3780,Z7690,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4294,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z972,(R Z5246 u127 127),Z972,Z972⟩,⟨(R Z1894 u53 53),(R Z6138 u74 74),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2851 u53 53),(R (R Z7079 u74 74) u80 80),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z298,(R Z4619 u127 127),Z298,Z298⟩,⟨(R u71 Z1171 71),(R Z5411 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z6558,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3317,Z7211,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z550 12),Z4961,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1391,(R Z5578 u120 120),Z1391,Z1391⟩,⟨(R Z2291 u76 76),Z6795,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3572,(R Z7465 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),(R Z5100 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5808 u120 120),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z6918,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3859,Z7747,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4342,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1047 u53 53),(R Z5300 u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1957,(R Z6298 u80 80),Z1957,Z1957⟩,⟨(R u121 Z2953 121),(R Z7102 u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4672 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5437,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2183,(R Z6713 u74 74),Z2183,Z2183⟩,⟨Z3380,Z7261,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z566 12),Z5016,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u12 Z1414 12),(R Z5637 u127 127),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R Z2345 u125 125),Z6832,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3647,Z7515,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),(R Z5151 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,(R Z5842 u127 127),Z1720,Z1720⟩,⟨(R u116 Z2590 116),(R Z6940 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z4088,Z7787,Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4466 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5335,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6378,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),(R Z7136 u74 74),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4730 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,(R Z5480 u127 127),Z1288,Z1288⟩,⟨Z2225,(R Z6738 u74 74),Z2225,Z2225⟩,⟨Z3454,(R Z7302 u80 80),Z3454,Z3454⟩⟩,⟨⟨Z641,(R Z5041 u127 127),Z641,Z641⟩,⟨Z1487,(R (R Z5751 u120 120) u127 127),Z1487,Z1487⟩,⟨Z2407,Z6859,Z2407,Z2407⟩,⟨Z3710,Z7557,Z3710,Z3710⟩⟩,⟨⟨Z885,(R (R Z5182 u84 84) u127 127),Z885,Z885⟩,⟨Z1765,(R Z5958 u74 74),Z1765,Z1765⟩,⟨(R u116 Z2647 116),Z7005,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4260,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z926,Z5216,Z926,Z926⟩,⟨(R u100 Z1857 100),Z6062,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7063 u74 74),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z270,(R Z4587 u127 127),Z270,Z270⟩,⟨(R u7 Z1141 7),Z5385,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u36 36),Z6494,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u64 Z3220 64),(R Z7191 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z503 12),Z4944,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1372,(R Z5518 u120 120),Z1372,Z1372⟩,⟨(R u12 Z2258 12),(R Z6779 u80 80),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3530,(R Z7445 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5078 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1590,(R (R Z5787 u120 120) u127 127),Z1590,Z1590⟩,⟨(R u64 Z2462 64),(R Z6896 u74 74),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3786,Z7701,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4310 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,Z5271,Z978,Z978⟩,⟨(R u117 Z1905 117),(R Z6154 u74 74),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2888,(R Z7085 u74 74),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),(R Z4639 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5420,Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6586,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3322,Z7223,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z554 12),Z4970,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u12 Z1397 12),(R Z5586 u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6802,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3591,(R Z7485 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z746 71),(R Z5121 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R Z5816 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6923,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3868,Z7751,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4364,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1056 117),(R Z5310 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1966,(R Z6318 u80 80),Z1966,Z1966⟩,⟨(R u121 Z2961 121),(R Z7113 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4688,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),Z5458,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2188 u74 74),Z6718,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3386,Z7278,Z3386,Z3386⟩⟩,⟨⟨Z605,Z5021,Z605,Z605⟩,⟨Z1433,(R Z5644 u120 120),Z1433,Z1433⟩,⟨(R u126 Z2380 126),Z6839,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3663,Z7531,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R Z5158 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1735 u36 36),(R (R Z5851 u120 120) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2611,Z6950,Z2611,Z2611⟩,⟨Z4096,Z7812,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4543 u120 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1108,(R Z5349 u120 120),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z6398,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),(R Z7141 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,(R Z4905 u84 84),Z387,Z387⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5491 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2233,(R Z6744 u74 74),Z2233,Z2233⟩,⟨Z3489,Z7314,Z3489,Z3489⟩⟩,⟨⟨Z649,(R Z5054 u120 120),Z649,Z649⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5758 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2426,Z6874,Z2426,Z2426⟩,⟨Z3716,Z7581,Z3716,Z3716⟩⟩,⟨⟨Z899,(R (R (R Z5191 u84 84) u120 120) u127 127),Z899,Z899⟩,⟨(R Z1790 u36 36),Z5978,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2665,(R (R Z7038 u74 74) u80 80),Z2665,Z2665⟩,(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4276,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z942,Z5222,Z942,Z942⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6098,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u126 Z2816 126),(R (R Z7071 u74 74) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z289,Z4595,Z289,Z289⟩,⟨(R u7 Z1148 7),Z5397,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2069 100),Z6510,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7197 u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4950,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1377,(R Z5558 u127 127),Z1377,Z1377⟩,⟨Z2271,(R Z6784 u80 80),Z2271,Z2271⟩,⟨Z3547,(R Z7450 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5087 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u127 127),Z5796,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2482,Z6903,Z2482,Z2482⟩,⟨Z3825,Z7733,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4330,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z987,Z5279,Z987,Z987⟩,⟨Z1925,Z6178,Z1925,Z1925⟩,⟨(R u57 Z2941 57),(R Z7090 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4651,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1200,Z5425,Z1200,Z1200⟩,⟨(R u121 Z2128 121),Z6626,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,Z7243,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z558 12),(R Z4988 u120 120),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u12 Z1402 12),(R Z5614 u120 120),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2323,Z6811,Z2323,Z2323⟩,⟨Z3610,Z7494,Z3610,Z3610⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5126 u84 84) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1692 65),(R Z5827 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6927,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z4052 u84 84),Z7759,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4391,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u117 Z1067 117),Z5316,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,(R Z6338 u80 80),Z1974,Z1974⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7123 u74 74),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4707 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),(R Z5463 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6727,Z2198,Z2198⟩,⟨Z3433,Z7289,Z3433,Z3433⟩⟩,⟨⟨Z621,Z5027,Z621,Z621⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5652 u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u126 Z2388 126),Z6844,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3679,Z7535,Z3679,Z3679⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5169 u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1749 100),(R Z5860 u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2635 u52 52),Z6967,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z4116,Z7831,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4555,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,Z5364,Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z6422,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3058 121),(R Z7155 u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4914 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5498 u127 127),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2237,Z6751,Z2237,Z2237⟩,⟨Z3501,Z7367,Z3501,Z3501⟩⟩,⟨⟨Z653,(R Z5059 u84 84),Z653,Z653⟩,⟨Z1554,Z5768,Z1554,Z1554⟩,⟨Z2431,(R Z6884 u74 74),Z2431,Z2431⟩,⟨Z3737,Z7601,Z3737,Z3737⟩⟩,⟨⟨Z910,Z5195,Z910,Z910⟩,⟨(R u100 Z1796 100),Z5994,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z7043 u74 74),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4283,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),Z5238,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1866 100),(R Z6118 u74 74),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2834,(R (R Z7075 u74 74) u80 80),Z2834,Z2834⟩⟩,⟨⟨Z294,(R Z4610 u120 120),Z294,Z294⟩,⟨(R u71 Z1163 71),(R Z5405 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6538,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7202,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z545,Z4956,Z545,Z545⟩,⟨Z1386,(R Z5571 u127 127),Z1386,Z1386⟩,⟨(R u100 Z2279 100),(R Z6788 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3566,(R Z7457 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),(R Z5095 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z5802,Z1614,Z1614⟩,⟨(R (R Z2504 u80 80) u128 128),Z6909,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3835,Z7737,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4335,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z996 u52 52),(R Z5284 u127 127),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6206,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7097 u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4667,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,Z5432,Z1210,Z1210⟩,⟨(R (R Z2157 u46 46) u58 58),Z6654,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3359,Z7252,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z562 12),Z5012,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1409,(R Z5629 u120 120),Z1409,Z1409⟩,⟨Z2336,Z6818,Z2336,Z2336⟩,⟨Z3635,Z7508,Z3635,Z3635⟩⟩,⟨⟨Z782,(R (R Z5145 u84 84) u120 120),Z782,Z782⟩,⟨(R u65 Z1700 65),(R Z5837 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6936 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z4064,Z7765,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4416,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z5321,Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z6362,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3019 57),(R Z7130 u74 74),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4726 u120 120) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),(R Z5472 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,(R Z6734 u74 74),Z2219,Z2219⟩,⟨Z3447,(R Z7297 u80 80),Z3447,Z3447⟩⟩,⟨⟨Z629,Z5036,Z629,Z629⟩,⟨(R (R Z1469 u30 30) u61 61),Z5733,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6849,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3694,Z7547,Z3694,Z3694⟩⟩,⟨⟨Z875,(R (R Z5175 u84 84) u120 120),Z875,Z875⟩,⟨(R u100 Z1754 100),(R (R Z5867 u120 120) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u116 Z2643 116),Z6987,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4564,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),Z5374,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),Z6438,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7166 u74 74),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u12 Z444 12),(R (R Z4920 u84 84) u127 127),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1346,(R (R Z5507 u120 120) u127 127),Z1346,Z1346⟩,⟨Z2242,Z6759,Z2242,Z2242⟩,⟨Z3509,(R Z7407 u80 80),Z3509,Z3509⟩⟩,⟨⟨(R Z674 u46 46),(R Z5066 u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1566,(R Z5773 u127 127),Z1566,Z1566⟩,⟨Z2449,(R Z6888 u74 74),Z2449,Z2449⟩,⟨Z3763,Z7623,Z3763,Z3763⟩⟩,⟨⟨(R Z914 u84 84),(R Z5205 u120 120),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6010,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u117 Z2758 117),(R Z7050 u74 74),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4251 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z921,Z5211,Z921,Z921⟩,⟨(R u100 Z1853 100),Z6034,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7059 u74 74),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z267,Z4583,Z267,Z267⟩,⟨(R u7 Z1135 7),Z5380,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,Z6470,Z2044,Z2044⟩,⟨(R u126 Z3205 126),Z7178,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z493,Z4941,Z493,Z493⟩,⟨Z1368,Z5514,Z1368,Z1368⟩,⟨(R u12 Z2252 12),Z6769,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3522,(R Z7434 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z687,(R (R Z5072 u84 84) u127 127),Z687,Z687⟩,⟨Z1582,(R Z5780 u120 120),Z1582,Z1582⟩,⟨Z2454,(R Z6893 u74 74),Z2454,Z2454⟩,⟨Z3782,Z7693,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4296,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,Z5266,Z973,Z973⟩,⟨(R Z1895 u53 53),(R Z6142 u74 74),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2863 117),(R Z7082 u74 74),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4620 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5415 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z6570,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,Z7216,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z551 12),(R Z4963 u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1393,(R Z5580 u127 127),Z1393,Z1393⟩,⟨Z2295,Z6796,Z2295,Z2295⟩,⟨Z3574,(R Z7470 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5101 u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5810 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2535 121),Z6919,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3861,Z7748,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4343,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u53 53),Z5301,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1959,(R Z6306 u80 80),Z1959,Z1959⟩,⟨(R u121 Z2955 121),(R Z7103 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4682 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5438,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2185 u74 74),Z6715,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3382,Z7266,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z569 12),(R Z5018 u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1421,Z5638,Z1421,Z1421⟩,⟨(R Z2346 u125 125),Z6835,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3649,Z7517,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5154 u84 84) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z5844 u120 120),Z1729,Z1729⟩,⟨Z2593,(R Z6941 u80 80),Z2593,Z2593⟩,⟨Z4091,Z7788,Z4091,Z4091⟩⟩⟩,⟨⟨⟨Z141,(R Z4467 u127 127),Z141,Z141⟩,⟨Z1103,(R Z5337 u120 120),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6382,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),(R Z7137 u74 74),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4731 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5487 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2226,(R Z6739 u74 74),Z2226,Z2226⟩,⟨Z3456,(R Z7303 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z644,Z5042,Z644,Z644⟩,⟨Z1490,(R Z5752 u127 127),Z1490,Z1490⟩,⟨Z2413,Z6865,Z2413,Z2413⟩,⟨Z3712,Z7558,Z3712,Z3712⟩⟩,⟨⟨Z887,(R (R Z5184 u84 84) u120 120),Z887,Z887⟩,⟨(R Z1787 u36 36),Z5962,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2648 116),Z7017,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4262,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R Z5219 u120 120),Z938,Z938⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6066,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7064 u74 74),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z271,Z4591,Z271,Z271⟩,⟨(R u7 Z1143 7),(R Z5387 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2057 100),Z6498,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3231,(R Z7192 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z519,Z4946,Z519,Z519⟩,⟨Z1373,(R Z5541 u127 127),Z1373,Z1373⟩,⟨(R u12 Z2261 12),(R Z6780 u80 80),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3531,(R Z7446 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5081 u84 84),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R Z1601 u127 127),(R Z5788 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2463,(R Z6897 u74 74),Z2463,Z2463⟩,⟨Z3822,Z7705,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4311 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z981,(R Z5274 u120 120),Z981,Z981⟩,⟨(R u117 Z1911 117),(R Z6158 u74 74),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2901 u52 52) u54 54),(R Z7086 u74 74),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z319 71),Z4644,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,Z5421,Z1193,Z1193⟩,⟨(R u121 Z2123 121),Z6602,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,Z7227,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z555 12),(R Z4976 u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1398,Z5603,Z1398,Z1398⟩,⟨(R (R Z2318 u46 46) u61 61),Z6803,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3593,Z7490,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z748 71),(R Z5122 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z5817,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6924,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3875,Z7753,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4367 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1058 117),(R (R Z5311 u120 120) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1968,(R Z6322 u80 80),Z1968,Z1968⟩,⟨(R u121 Z2962 121),(R Z7117 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4691 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),Z5459,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6719,Z2189,Z2189⟩,⟨Z3388,Z7283,Z3388,Z3388⟩⟩,⟨⟨Z609,Z5022,Z609,Z609⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5646 u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u126 Z2382 126),Z6841,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3665,Z7532,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5162 u84 84) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1740 100),(R Z5852 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2613,Z6952,Z2613,Z2613⟩,⟨Z4100,Z7820,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4547,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1109,Z5350,Z1109,Z1109⟩,⟨(R u71 Z2007 71),Z6402,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),(R Z7146 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4906 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5493 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2234,(R Z6745 u74 74),Z2234,Z2234⟩,⟨Z3495,Z7337,Z3495,Z3495⟩⟩,⟨⟨Z650,(R (R Z5055 u120 120) u127 127),Z650,Z650⟩,⟨(R (R Z1498 u94 94) u125 125),Z5759,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2427,Z6875,Z2427,Z2427⟩,⟨Z3719,Z7584,Z3719,Z3719⟩⟩,⟨⟨Z907,(R (R Z5192 u84 84) u127 127),Z907,Z907⟩,⟨Z1791,Z5982,Z1791,Z1791⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z7039 u74 74),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4278,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,Z5229,Z943,Z943⟩,⟨(R u100 Z1862 100),(R Z6102 u74 74),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u126 Z2818 126),(R (R Z7072 u74 74) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z290,Z4596,Z290,Z290⟩,⟨(R u7 Z1149 7),(R Z5400 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z6514,Z2071,Z2071⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7198 u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4951 u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1378,(R Z5563 u120 120),Z1378,Z1378⟩,⟨(R u100 Z2273 100),(R Z6785 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3550,(R Z7452 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z710 7),(R Z5088 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),(R Z5799 u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2485,Z6905,Z2485,Z2485⟩,⟨Z3829,Z7734,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4331,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z992 u52 52),Z5280,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1928,Z6190,Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R Z7091 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4654,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,Z5426,Z1203,Z1203⟩,⟨Z2131,Z6634,Z2131,Z2131⟩,⟨Z3352,Z7244,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z559 12),(R Z4990 u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u12 Z1404 12),(R Z5616 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2325,Z6813,Z2325,Z2325⟩,⟨Z3613,Z7497,Z3613,Z3613⟩⟩,⟨⟨(R u12 Z771 12),(R Z5140 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1694 65),(R Z5831 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6928,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z4059,Z7760,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4392,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,Z5317,Z1070,Z1070⟩,⟨Z1976,(R Z6346 u80 80),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7124 u74 74),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4722 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),Z5467,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,(R Z6731 u74 74),Z2207,Z2207⟩,⟨Z3439,(R Z7293 u80 80),Z3439,Z3439⟩⟩,⟨⟨Z625,(R Z5028 u127 127),Z625,Z625⟩,⟨Z1447,Z5711,Z1447,Z1447⟩,⟨(R u126 Z2390 126),Z6845,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3689,Z7539,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5171 u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1750 100),(R (R Z5861 u120 120) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2637 u52 52),Z6976,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R Z4119 u127 127),Z7845,(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4556,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,Z5371,Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z6426,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),(R Z7158 u74 74),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4915 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5500 u120 120),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2238,Z6753,Z2238,Z2238⟩,⟨Z3505,(R Z7398 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z654,(R Z5060 u84 84),Z654,Z654⟩,⟨Z1557,Z5769,Z1557,Z1557⟩,⟨Z2432,(R Z6885 u74 74),Z2432,Z2432⟩,⟨Z3741,Z7605,Z3741,Z3741⟩⟩,⟨⟨(R Z911 u84 84),Z5198,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1799 100),Z5998,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u117 Z2749 117),(R Z7044 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4284,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),Z5241,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,(R Z6126 u74 74),Z1871,Z1871⟩,⟨Z2842,(R (R Z7076 u74 74) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z295,(R Z4611 u120 120),Z295,Z295⟩,⟨(R u71 Z1165 71),Z5406,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z6542,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7203,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4957,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1387,Z5572,Z1387,Z1387⟩,⟨Z2280,(R Z6789 u80 80),Z2280,Z2280⟩,⟨Z3568,(R Z7458 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),(R Z5096 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,(R Z5804 u120 120),Z1637,Z1637⟩,⟨(R (R Z2505 u80 80) u128 128),Z6911,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3840,Z7738,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4336,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z5285,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z6214,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),(R Z7098 u74 74),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4668,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,Z5433,Z1222,Z1222⟩,⟨(R (R Z2159 u46 46) u58 58),Z6670,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3372,Z7253,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z563 12),Z5013,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u12 Z1410 12),(R Z5631 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2339,Z6825,Z2339,Z2339⟩,⟨Z3642,Z7509,Z3642,Z3642⟩⟩,⟨⟨Z811,(R (R Z5147 u84 84) u127 127),Z811,Z811⟩,⟨(R u65 Z1703 65),Z5838,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6937 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z4068,Z7767,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4450,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z5322,Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z6366,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),(R Z7132 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4727 u120 120) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),Z5474,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2220,(R Z6735 u74 74),Z2220,Z2220⟩,⟨Z3449,(R Z7298 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z632,Z5037,Z632,Z632⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5744 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z6852,Z2401,Z2401⟩,⟨Z3696,Z7548,Z3696,Z3696⟩⟩,⟨⟨Z877,(R (R Z5177 u84 84) u127 127),Z877,Z877⟩,⟨Z1757,(R Z5868 u127 127),Z1757,Z1757⟩,⟨(R u116 Z2644 116),Z6988,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4566,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),Z5375,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),Z6446,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z3106 116),(R Z7167 u74 74),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u12 Z452 12),Z4921,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1358,(R Z5508 u127 127),Z1358,Z1358⟩,⟨Z2243,Z6760,Z2243,Z2243⟩,⟨Z3512,(R Z7412 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5067 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1569,Z5774,Z1569,Z1569⟩,⟨(R Z2450 u127 127),(R Z6889 u74 74),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3775,Z7627,Z3775,Z3775⟩⟩,⟨⟨Z915,Z5206,Z915,Z915⟩,⟨(R u100 Z1849 100),Z6014,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u117 Z2761 117),(R (R Z7053 u74 74) u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4254,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,Z5212,Z922,Z922⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6050,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7060 u74 74),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z268,Z4584,Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z5381 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u36 36),Z6482,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3207 126),Z7179,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z499 12),Z4942,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1369,Z5515,Z1369,Z1369⟩,⟨Z2254,Z6770,Z2254,Z2254⟩,⟨Z3524,(R Z7440 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R Z5073 u84 84),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1584,(R Z5782 u127 127),Z1584,Z1584⟩,⟨Z2459,(R Z6894 u74 74),Z2459,Z2459⟩,⟨Z3783,Z7696,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4302 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z975,(R Z5267 u127 127),Z975,Z975⟩,⟨(R Z1897 u53 53),(R Z6146 u74 74),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2864 117),(R Z7083 u74 74),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z316 7),Z4623,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R (R Z5416 u120 120) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6574,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z7220,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z552 12),(R Z4965 u127 127),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1394,(R Z5584 u120 120),Z1394,Z1394⟩,⟨Z2310,Z6798,Z2310,Z2310⟩,⟨Z3575,(R Z7479 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z742 71),(R Z5102 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5814 u120 120),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6920,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3864,Z7749,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4344,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,(R Z5302 u127 127),Z1051,Z1051⟩,⟨Z1963,(R Z6310 u80 80),Z1963,Z1963⟩,⟨(R u121 Z2956 121),(R Z7104 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4683 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5440 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2186 u74 74),(R Z6716 u80 80),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3384,Z7267,Z3384,Z3384⟩⟩,⟨⟨Z599,Z5019,Z599,Z599⟩,⟨Z1424,(R Z5640 u120 120),Z1424,Z1424⟩,⟨(R Z2347 u125 125),Z6836,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3651,Z7518,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z843 65),(R Z5155 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1732,(R Z5846 u127 127),Z1732,Z1732⟩,⟨(R u116 Z2599 116),(R Z6942 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z4092,Z7791,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4530,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1105,Z5345,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6386,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),(R Z7138 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4732 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5488,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2228,(R Z6740 u74 74),Z2228,Z2228⟩,⟨Z3458,Z7308,Z3458,Z3458⟩⟩,⟨⟨Z646,(R Z5046 u127 127),Z646,Z646⟩,⟨(R (R Z1495 u94 94) u125 125),Z5754,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2423,Z6866,Z2423,Z2423⟩,⟨Z3713,Z7561,Z3713,Z3713⟩⟩,⟨⟨Z895,(R (R Z5186 u84 84) u127 127),Z895,Z895⟩,⟨(R Z1788 u36 36),(R Z5970 u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2649 116),Z7026,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4271,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,Z5220,Z940,Z940⟩,⟨(R u100 Z1859 100),Z6074,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7068 u74 74) u80 80),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z284,Z4592,Z284,Z284⟩,⟨(R u7 Z1145 7),(R Z5389 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2061 100),Z6502,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7193 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z535,Z4947,Z535,Z535⟩,⟨Z1374,(R Z5548 u120 120),Z1374,Z1374⟩,⟨Z2269,(R Z6782 u80 80),Z2269,Z2269⟩,⟨Z3533,(R Z7448 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R (R Z5085 u84 84) u120 120),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨(R Z1602 u127 127),Z5790,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u64 Z2471 64),(R Z6898 u74 74),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3823,Z7717,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4316,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,Z5275,Z982,Z982⟩,⟨Z1919,(R Z6166 u74 74),Z1919,Z1919⟩,⟨(R u57 Z2939 57),(R Z7087 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4648 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1195,Z5422,Z1195,Z1195⟩,⟨(R u121 Z2125 121),Z6610,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3328,Z7238,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z556 12),(R Z4978 u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1399,(R Z5605 u120 120),Z1399,Z1399⟩,⟨(R (R Z2319 u46 46) u61 61),Z6807,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3595,Z7491,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5124 u84 84) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z5820 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6925,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3881,Z7756,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4383,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1062 117),(R Z5312 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,(R Z6330 u80 80),Z1969,Z1969⟩,⟨(R u121 Z2963 121),(R Z7118 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4698 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z5461 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6720,Z2194,Z2194⟩,⟨Z3390,Z7284,Z3390,Z3390⟩⟩,⟨⟨Z615,Z5023,Z615,Z615⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5650 u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u126 Z2384 126),Z6842,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3670,Z7533,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5164 u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1741 100),(R Z5854 u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2629,Z6955,Z2629,Z2629⟩,⟨Z4104,Z7822,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4548,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1114,(R Z5351 u127 127),Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z6406,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3047 121),(R Z7147 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4911 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,Z5494,Z1316,Z1316⟩,⟨Z2235,(R Z6749 u80 80),Z2235,Z2235⟩,⟨Z3498,Z7353,Z3498,Z3498⟩⟩,⟨⟨Z651,(R Z5056 u127 127),Z651,Z651⟩,⟨(R Z1499 u125 125),(R Z5760 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2428,Z6878,Z2428,Z2428⟩,⟨Z3722,Z7585,Z3722,Z3722⟩⟩,⟨⟨Z908,Z5193,Z908,Z908⟩,⟨(R u100 Z1792 100),Z5986,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z7040 u74 74),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4279,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z5234 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z6110 u74 74) u80 80),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2825,(R (R Z7073 u74 74) u80 80),Z2825,Z2825⟩⟩,⟨⟨Z292,Z4602,Z292,Z292⟩,⟨(R u71 Z1158 71),Z5401,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2074 100),Z6518,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7199 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4952,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1381,(R Z5565 u127 127),Z1381,Z1381⟩,⟨Z2274,(R Z6786 u80 80),Z2274,Z2274⟩,⟨Z3563,(R Z7453 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),(R Z5089 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z5800,Z1606,Z1606⟩,⟨(R Z2501 u128 128),Z6906,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3830,Z7735,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4332,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z994 u52 52),(R Z5282 u120 120),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1931,Z6194,Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R Z7092 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4662 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1206,(R Z5428 u120 120),Z1206,Z1206⟩,⟨Z2145,Z6638,Z2145,Z2145⟩,⟨Z3353,Z7248,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z560 12),Z5006,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u12 Z1406 12),(R Z5622 u120 120),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2332,Z6814,Z2332,Z2332⟩,⟨Z3620,Z7498,Z3620,Z3620⟩⟩,⟨⟨Z773,(R Z5142 u84 84),Z773,Z773⟩,⟨(R u65 Z1695 65),(R Z5835 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z6932 u80 80),Z2560,Z2560⟩,⟨Z4060,Z7762,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4396,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5318,Z1076,Z1076⟩,⟨Z1977,Z6350,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7128 u74 74),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4723 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),Z5468,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,(R Z6732 u74 74),Z2212,Z2212⟩,⟨Z3443,(R Z7294 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z626,Z5029,Z626,Z626⟩,⟨Z1458,Z5715,Z1458,Z1458⟩,⟨(R u126 Z2391 126),Z6847,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3690,Z7542,Z3690,Z3690⟩⟩,⟨⟨Z864,(R Z5172 u84 84),Z864,Z864⟩,⟨(R u100 Z1752 100),(R Z5862 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 Z2640 116),Z6978,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4559,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5372 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),Z6430,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3060 121),(R Z7163 u74 74),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4916 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5502 u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2239,Z6754,Z2239,Z2239⟩,⟨Z3506,(R Z7400 u80 80),Z3506,Z3506⟩⟩,⟨⟨Z657,(R Z5063 u84 84),Z657,Z657⟩,⟨Z1560,(R Z5771 u120 120),Z1560,Z1560⟩,⟨Z2434,(R (R Z6886 u74 74) u80 80),Z2434,Z2434⟩,⟨Z3754,Z7614,Z3754,Z3754⟩⟩,⟨⟨(R Z912 u84 84),Z5199,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1817,Z6002,Z1817,Z1817⟩,⟨(R u117 Z2755 117),(R Z7048 u74 74),(R u117 Z2755 117),(R u117 Z2755 117)⟩,(R (R Z4178 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4286,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z5242,Z969,Z969⟩,⟨Z1873,(R Z6130 u74 74),Z1873,Z1873⟩,⟨(R Z2848 u53 53),(R (R Z7077 u74 74) u80 80),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z296,Z4616,Z296,Z296⟩,⟨(R u71 Z1167 71),(R Z5407 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2091 57),Z6550,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7204,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u12 Z548 12),Z4959,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1389,Z5575,Z1389,Z1389⟩,⟨(R u100 Z2282 100),Z6793,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3569,(R Z7463 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z720 7),(R Z5097 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5805,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6912,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3854,Z7740,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4339,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R Z5289 u120 120),Z1044,Z1044⟩,⟨Z1951,Z6218,Z1951,Z1951⟩,⟨(R u121 Z2951 121),(R Z7099 u74 74),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4670 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),Z5434,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6686,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3373,Z7254,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z564 12),Z5014,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u12 Z1411 12),(R Z5635 u120 120),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R Z2342 u125 125),Z6829,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3644,Z7512,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R Z5148 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5840 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6938 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z4084,Z7772,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4458 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z5324 u120 120),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6370,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),(R Z7133 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4728 u120 120) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z5475,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R Z6736 u74 74),Z2222,Z2222⟩,⟨Z3451,(R Z7299 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z635,(R Z5039 u120 120),Z635,Z635⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5746 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,Z6853,Z2402,Z2402⟩,⟨Z3707,Z7549,Z3707,Z3707⟩⟩,⟨⟨Z879,(R (R Z5180 u84 84) u120 120),Z879,Z879⟩,⟨Z1758,(R (R Z5872 u120 120) u127 127),Z1758,Z1758⟩,⟨(R u116 Z2645 116),Z6998,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4570,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),Z5376,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),Z6450,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z3117 116),(R Z7169 u74 74),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z453 12),Z4927,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1363,Z5510,Z1363,Z1363⟩,⟨Z2245,Z6761,Z2245,Z2245⟩,⟨Z3515,(R Z7413 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5068 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1574,(R Z5776 u120 120),Z1574,Z1574⟩,⟨(R Z2451 u127 127),(R Z6890 u74 74),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3776,Z7639,Z3776,Z3776⟩⟩,⟨⟨(R Z916 u84 84),(R Z5207 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6018,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u117 Z2764 117),(R Z7054 u74 74),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4256,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z924,Z5213,Z924,Z924⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6058,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7061 u74 74),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z269,(R Z4586 u127 127),Z269,Z269⟩,⟨(R u7 Z1139 7),Z5384,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u36 36),Z6490,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7188 u80 80),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z500 12),Z4943,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1370,Z5516,Z1370,Z1370⟩,⟨(R u12 Z2255 12),Z6775,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3527,(R Z7444 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R Z5075 u84 84),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1585,(R Z5786 u120 120),Z1585,Z1585⟩,⟨Z2461,(R Z6895 u74 74),Z2461,Z2461⟩,⟨Z3784,Z7698,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4303 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z5270,Z976,Z976⟩,⟨(R u117 Z1903 117),(R Z6150 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7084 u74 74),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4624,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5417 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z6582,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z7222,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z553 12),Z4966,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1396,(R (R Z5585 u120 120) u127 127),Z1396,Z1396⟩,⟨Z2313,Z6799,Z2313,Z2313⟩,⟨Z3589,(R Z7483 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5112 u84 84) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R (R Z5815 u120 120) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6922,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3866,Z7750,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4346,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1053 117),(R Z5304 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1965,(R Z6314 u80 80),Z1965,Z1965⟩,⟨(R u121 Z2957 121),(R Z7108 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,Z4687,Z334,Z334⟩,⟨Z1235,(R Z5442 u127 127),Z1235,Z1235⟩,⟨(R Z2187 u74 74),Z6717,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3385,Z7274,Z3385,Z3385⟩⟩,⟨⟨Z602,(R Z5020 u127 127),Z602,Z602⟩,⟨Z1427,(R Z5642 u127 127),Z1427,Z1427⟩,⟨(R u126 Z2377 126),Z6838,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3661,Z7528,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5156 u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u36 36),(R Z5850 u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 Z2602 116),Z6948,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z4095,Z7809,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4531,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1106,Z5346,Z1106,Z1106⟩,⟨(R u7 Z1996 7),Z6390,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R Z7140 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4904 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1312 u58 58),Z5489,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2232,(R Z6743 u74 74),Z2232,Z2232⟩,⟨Z3472,Z7311,Z3472,Z3472⟩⟩,⟨⟨Z647,(R Z5050 u127 127),Z647,Z647⟩,⟨(R (R Z1496 u94 94) u125 125),Z5755,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2425,Z6870,Z2425,Z2425⟩,⟨Z3715,Z7578,Z3715,Z3715⟩⟩,⟨⟨Z897,(R (R Z5190 u84 84) u120 120),Z897,Z897⟩,⟨(R Z1789 u36 36),Z5974,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2657,(R Z7037 u74 74),Z2657,Z2657⟩,(R Z4156 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4274,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R Z5221 u127 127),Z941,Z941⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6082,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u126 Z2815 126),(R (R Z7069 u74 74) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z287,Z4594,Z287,Z287⟩,⟨(R u7 Z1146 7),(R Z5396 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2067 100),Z6506,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7195 u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z538,(R Z4949 u120 120),Z538,Z538⟩,⟨Z1375,(R Z5550 u127 127),Z1375,Z1375⟩,⟨(R u100 Z2270 100),(R Z6783 u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3534,(R Z7449 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z705,(R Z5086 u84 84),Z705,Z705⟩,⟨(R Z1603 u127 127),(R Z5795 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2472,(R Z6900 u74 74),Z2472,Z2472⟩,⟨Z3824,Z7723,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z35,Z4318,Z35,Z35⟩,⟨Z984,(R Z5276 u127 127),Z984,Z984⟩,⟨Z1924,(R Z6174 u80 80),Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R Z7088 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4650,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,Z5424,Z1197,Z1197⟩,⟨(R u121 Z2126 121),Z6614,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,Z7239,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z557 12),Z4986,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u12 Z1400 12),(R Z5607 u127 127),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6808,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3596,Z7492,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z751 71),(R Z5125 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1675 1),(R Z5825 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),Z6926,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z3903 u84 84),Z7758,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4388,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1064 117),Z5313,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,(R Z6334 u80 80),Z1971,Z1971⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7119 u74 74),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4699 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1265 121),Z5462,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,Z6726,Z2196,Z2196⟩,⟨Z3427,Z7287,Z3427,Z3427⟩⟩,⟨⟨Z620,Z5024,Z620,Z620⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5651 u120 120) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2386 126),Z6843,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3677,Z7534,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z853 65),(R Z5165 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,(R Z5856 u127 127),Z1746,Z1746⟩,⟨Z2632,Z6956,Z2632,Z2632⟩,⟨(R Z4111 u120 120),Z7823,(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4554,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,Z5363,Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z6418,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),(R Z7153 u74 74),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4913 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1336 u94 94),(R Z5496 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2236,Z6750,Z2236,Z2236⟩,⟨Z3500,Z7359,Z3500,Z3500⟩⟩,⟨⟨Z652,(R Z5058 u84 84),Z652,Z652⟩,⟨Z1553,(R Z5767 u127 127),Z1553,Z1553⟩,⟨Z2429,Z6880,Z2429,Z2429⟩,⟨Z3733,Z7593,Z3733,Z3733⟩⟩,⟨⟨Z909,Z5194,Z909,Z909⟩,⟨(R u100 Z1793 100),Z5990,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z7041 u74 74),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4280,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),Z5237,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z6114 u74 74),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2830,(R (R Z7074 u74 74) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z293,(R Z4609 u120 120),Z293,Z293⟩,⟨(R u71 Z1161 71),(R Z5402 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6530,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7201 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z544 u76 76),Z4953,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1384,(R Z5569 u120 120),Z1384,Z1384⟩,⟨(R u100 Z2276 100),(R Z6787 u80 80),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3564,(R Z7456 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),(R Z5092 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1611,(R Z5801 u127 127),Z1611,Z1611⟩,⟨(R (R Z2503 u80 80) u128 128),Z6907,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3833,Z7736,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4334,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z995 u52 52),Z5283,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1937,Z6202,Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z7096 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4663 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1207,(R Z5430 u127 127),Z1207,Z1207⟩,⟨Z2151,Z6650,Z2151,Z2151⟩,⟨Z3357,Z7250,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z561 12),Z5007,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u12 Z1408 12),(R Z5624 u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2334,Z6815,Z2334,Z2334⟩,⟨Z3633,Z7506,Z3633,Z3633⟩⟩,⟨⟨(R u12 Z777 12),(R Z5143 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1698 65),(R (R Z5836 u120 120) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6933 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z4063,Z7763,Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4411 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z5320,Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6358,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7129 u74 74),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4724 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),(R Z5470 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2213,(R (R Z6733 u74 74) u80 80),Z2213,Z2213⟩,⟨Z3446,(R Z7296 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z628,(R Z5035 u127 127),Z628,Z628⟩,⟨Z1461,Z5723,Z1461,Z1461⟩,⟨(R u126 Z2393 126),Z6848,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3691,Z7543,Z3691,Z3691⟩⟩,⟨⟨Z868,(R Z5173 u84 84),Z868,Z868⟩,⟨(R u100 Z1753 100),(R Z5866 u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 Z2642 116),Z6979,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4563,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),Z5373,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z6434,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z7164 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4918 u84 84) u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1341,(R Z5506 u120 120),Z1341,Z1341⟩,⟨Z2240,Z6757,Z2240,Z2240⟩,⟨Z3508,(R Z7401 u80 80),Z3508,Z3508⟩⟩,⟨⟨Z663,(R Z5065 u84 84),Z663,Z663⟩,⟨Z1564,Z5772,Z1564,Z1564⟩,⟨(R Z2448 u127 127),(R Z6887 u74 74),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3756,Z7619,Z3756,Z3756⟩⟩,⟨⟨(R Z913 u84 84),Z5201,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1846 100),Z6006,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u117 Z2757 117),(R Z7049 u74 74),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4291,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,(R Z5244 u120 120),Z971,Z971⟩,⟨Z1893,(R Z6134 u74 74),Z1893,Z1893⟩,⟨Z2850,(R (R Z7078 u74 74) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z297,(R Z4618 u127 127),Z297,Z297⟩,⟨(R u71 Z1169 71),(R Z5409 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z6554,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7205,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u12 Z549 12),Z4960,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1390,(R Z5576 u127 127),Z1390,Z1390⟩,⟨(R u100 Z2285 100),Z6794,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3570,(R Z7464 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5099 u84 84) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5806 u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2507,Z6913,Z2507,Z2507⟩,⟨Z3858,Z7741,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4340,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u53 53),Z5292,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1955,(R Z6294 u80 80),Z1955,Z1955⟩,⟨(R u121 Z2952 121),(R Z7100 u74 74),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4671 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5436,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6698,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3375,Z7256,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z565 12),Z5015,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u12 Z1413 12),Z5636,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R Z2344 u125 125),Z6830,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3645,Z7514,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),(R Z5150 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z5841,Z1712,Z1712⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6939 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z4087,Z7778,Z4087,Z4087⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4459 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5326 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6374,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),(R Z7134 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4729 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5478 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z6737 u74 74),Z2224,Z2224⟩,⟨Z3452,(R Z7300 u80 80),Z3452,Z3452⟩⟩,⟨⟨Z637,Z5040,Z637,Z637⟩,⟨Z1485,(R Z5750 u120 120),Z1485,Z1485⟩,⟨Z2404,Z6855,Z2404,Z2404⟩,⟨Z3708,Z7556,Z3708,Z3708⟩⟩,⟨⟨Z882,(R Z5181 u84 84),Z882,Z882⟩,⟨Z1763,Z5954,Z1763,Z1763⟩,⟨(R u116 Z2646 116),Z7003,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4578 u120 120),Z247,Z247⟩,⟨Z1129,Z5377,Z1129,Z1129⟩,⟨Z2024,Z6462,Z2024,Z2024⟩,⟨(R Z3120 u128 128),Z7174,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z456 12),Z4931,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1364,Z5511,Z1364,Z1364⟩,⟨(R u12 Z2246 12),(R Z6764 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3519,(R Z7419 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5070 u84 84) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1580,Z5777,Z1580,Z1580⟩,⟨(R Z2452 u127 127),(R Z6891 u74 74),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3778,Z7688,Z3778,Z3778⟩⟩,⟨⟨Z917,Z5208,Z917,Z917⟩,⟨(R u100 Z1851 100),Z6026,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7055 u74 74),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z4243 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25393 ok25393)
