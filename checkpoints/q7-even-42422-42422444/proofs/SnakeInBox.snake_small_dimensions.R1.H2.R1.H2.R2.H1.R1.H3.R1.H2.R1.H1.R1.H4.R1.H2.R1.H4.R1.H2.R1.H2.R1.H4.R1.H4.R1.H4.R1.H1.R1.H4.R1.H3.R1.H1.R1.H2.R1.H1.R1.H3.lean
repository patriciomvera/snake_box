import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s22217 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035933474257109016) (lf 90117) (lf 90117)) (node (lf 129204361715875) (lf 8486421118188385828936) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040845519) (lf 999890383050047526) (lf 16040845519) (lf 16040845519)) (lf 1040481)) (node (node (lf 81000834017446539126980612) (lf 819740902544556060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387139475112869924) (lf 1117010363386036310) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 16711950537) (lf 3260711)) (node (node (lf 14362534034) (lf 819754095744565300) (lf 14362534034) (lf 14362534034)) (node (lf 106115691372719) (lf 8191093033839028895752) (lf 106115691372719) (lf 106115691372719)) (lf 128108474425509) (lf 3506533)) (node (node (lf 87046201075363972919787536) (lf 963870383332311094) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729796874249) (lf 7010501419716539875348) (lf 57729796874249) (lf 57729796874249)) (lf 69826438324327) (lf 105561572507659))) (node (node (node (lf 1597579) (lf 112157702848536) (lf 1597579) (lf 1597579)) (node (lf 11611234469) (lf 1026930674659786824) (lf 11611234469) (lf 11611234469)) (node (lf 123709085556937) (lf 1044942872669356088) (lf 123709085556937) (lf 123709085556937)) (lf 3178761)) (node (node (lf 1695919) (lf 8265123215508996046876) (lf 1695919) (lf 1695919)) (node (lf 1107989974220161190) (lf 119855224062042) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 999919527894007962) (lf 3473717)) (node (node (lf 50031738724379) (lf 918833288486420532) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 5903624713299868942348) (lf 1597507) (lf 1597507)) (lf 15638257831) (lf 3539315)) (node (node (lf 12013887651) (lf 1116992771602710582) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035209) (lf 693636809745448982) (lf 128107132035209) (lf 128107132035209)) (lf 62129856913457) (lf 136347495825419))) (node (node (node (lf 10000343173) (lf 119855223881752) (lf 10000343173) (lf 10000343173)) (node (lf 7449600047) (lf 112158642667596) (lf 7449600047) (lf 7449600047)) (lf 14698569923) (lf 3293455)) (node (node (lf 10134659219) (lf 837764096207568940) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 125352782200932) (lf 34638576050203) (lf 34638576050203)) (lf 123160269373654) (lf 3195205)) (node (node (lf 1279039888305635348) (lf 1026919678603984948) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926681115943860034904068) (lf 7231817308207136849932) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 66527500738633) (lf 123151744958475)) (node (node (lf 10847144912193109417990) (lf 1008908578629353530) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8634058124478159274122) (lf 7231844337501482516506) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023603) (lf 1116978477548142616))) (node (node (node (lf 9740205143286557491204) (lf 7379508363183486566428) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11216124835161333661712) (lf 8265123247394833252438) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 14967038103) (lf 3293467)) (node (node (lf 117108525670547) (lf 1035922479812231212) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482925) (lf 7231790284410349322248) (lf 1482925) (lf 1482925)) (lf 15772459235) (lf 3375445)) (node (node (lf 4228128799) (lf 7896071254737473241142) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167501956) (lf 675621311724306452) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1630363545429098538) (lf 954862082686615563)) (node (node (lf 11879620745) (lf 8265123235300205346880) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 1044923081459957792) (lf 1695823) (lf 1695823)) (lf 16712130791) (lf 837769590141796376)))) (node (node (node (node (lf 155659) (lf 954873077803057176) (lf 155659) (lf 155659)) (node (lf 8633913990596238000266) (lf 8043744296414825070664) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843418185) (lf 936842186350592042) (lf 62127843418185) (lf 62127843418185)) (lf 991297)) (node (node (lf 918828892453707914) (lf 7822320292945868685340) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 99517816152213) (lf 8486511200076538052698) (lf 99517816152213) (lf 99517816152213)) (lf 136353804878024) (lf 3195179)) (node (node (lf 13745439023113) (lf 7379562419573154644020) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565935550638) (lf 936823494652919816) (lf 105565935550638) (lf 105565935550638)) (lf 127558718603428) (lf 3457383)) (node (node (lf 15033958561) (lf 981884781841825846) (lf 15033958561) (lf 15033958561)) (node (lf 15638012101) (lf 855765297222058004) (lf 15638012101) (lf 15638012101)) (lf 110621361578709332299202606) (lf 1026943867054456843))) (node (node (node (lf 873787397950750852) (lf 1035944469373550616) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11611185293) (lf 1035937873914544200) (lf 11611185293) (lf 11611185293)) (node (lf 123159329751240) (lf 1071971067906097208) (lf 123159329751240) (lf 123159329751240)) (lf 3293449)) (node (node (lf 3288473613) (lf 1008892085954936860) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 1026943868799320160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332690034719) (lf 3408183)) (node (node (lf 85232590957989897410068490) (lf 8486457135990288580660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1663171) (lf 6493920523659648335884) (lf 1663171) (lf 1663171)) (lf 16040911015) (lf 3539321)) (node (node (lf 55528894341157) (lf 900822188511789114) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 8191093041535610290198) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584161873) (lf 136347898544139))) (node (node (node (lf 11074117765) (lf 125352782102552) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 8634058127770183745620) (lf 16040468655) (lf 16040468655)) (lf 186922681647124) (lf 3162391)) (node (node (lf 10403111059) (lf 900814491930394668) (lf 10403111059) (lf 10403111059)) (node (lf 12819325099) (lf 1117019159479058534) (lf 12819325099) (lf 12819325099)) (lf 53332689952801) (lf 3490121)) (node (node (lf 88521223397517) (lf 9150620987438333214772) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840344261) (lf 738667308461096972) (lf 125907840344261) (lf 125907840344261)) (lf 13282196226605860044872) (lf 837755296490422283)) (node (node (lf 12282355879) (lf 1035930177333149754) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 936833390257569818) (lf 42336231399437) (lf 42336231399437)) (lf 135255098540210) (lf 94565516541976))) (node (node (node (lf 106507) (lf 8486313007608072929308) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 981902374967394390) (lf 1466419) (lf 1466419)) (lf 14430134423) (lf 3522845)) (node (node (lf 954862087049461892) (lf 1053936879261270060) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356244535) (lf 6124994647185017716744) (lf 35738356244535) (lf 35738356244535)) (lf 15504007331) (lf 3490133)) (node (node (lf 6375596059) (lf 864791192469504054) (lf 6375596059) (lf 6375596059)) (node (lf 15503843523) (lf 6051225691885624573972) (lf 15503843523) (lf 15503843523)) (lf 130857656139978) (lf 1116991672963498036)) (node (node (lf 96768164659336) (lf 9150566950839874437184) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989323) (lf 765702100364902436) (lf 6375989323) (lf 6375989323)) (lf 16577781943) (lf 1026920777309929496)))) (node (node (node (node (lf 548899) (lf 1053952271081603096) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 8265123239698251857992) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 1044931877552980016) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162371)) (node (node (lf 647185) (lf 8412670146501176623132) (lf 647185) (lf 647185)) (node (lf 31339772698647) (lf 8486529214475047567450) (lf 31339772698647) (lf 31339772698647)) (lf 52232909840411) (lf 3522861)) (node (node (lf 31337759301641) (lf 8412580087702768582708) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738356228129) (lf 7453367386077380771848) (lf 35738356228129) (lf 35738356228129)) (lf 1892455) (lf 3457387)) (node (node (lf 2886000675) (lf 1008906380545622070) (lf 2886000675) (lf 2886000675)) (node (lf 1908937) (lf 999880487445397524) (lf 1908937) (lf 1908937)) (lf 131407344877774) (lf 125353654616164))) (node (node (node (lf 2483101701) (lf 981902372551442456) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 8486457149184428113996) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 7674755369545411149892) (lf 6107603027) (lf 6107603027)) (lf 3244301)) (node (node (lf 5435957257) (lf 1116978477548830748) (lf 5435957257) (lf 5435957257)) (node (lf 35737953558553) (lf 123153758945376) (lf 35737953558553) (lf 35737953558553)) (lf 105784551419033653416149022) (lf 3359035)) (node (node (lf 981886983818403978) (lf 963869283820683316) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 15235375299) (lf 7453151215494289850380) (lf 15235375299) (lf 15235375299)) (lf 62129454243941) (lf 3383707)) (node (node (lf 15369281699) (lf 918836587021303866) (lf 15369281699) (lf 15369281699)) (node (lf 129206509478091) (lf 999881586957025302) (lf 129206509478091) (lf 129206509478091)) (lf 974931) (lf 837755296490422296))) (node (node (node (lf 13221798021) (lf 136347495825432) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 1008922873220038740) (lf 12819226791) (lf 12819226791)) (lf 14295916693) (lf 3293463)) (node (node (lf 14161240211) (lf 9150539918246993887276) (lf 14161240211) (lf 14161240211)) (node (lf 855786745484361882) (lf 128651317084266) (lf 855786745484361882) (lf 855786745484361882)) (lf 123710025113761) (lf 3342667)) (node (node (lf 10537361549) (lf 1116991671688364084) (lf 10537361549) (lf 10537361549)) (node (lf 125908377247941) (lf 882782497342423052) (lf 125908377247941) (lf 125908377247941)) (lf 15638257865) (lf 1116978478823964700)) (node (node (lf 127005875364007) (lf 1116994970625966138) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 7674728324857902694426) (lf 114912724082829) (lf 114912724082829)) (lf 8121147479) (lf 900818886352863256))) (node (node (node (lf 1155211) (lf 7084369465202851627036) (lf 1155211) (lf 1155211)) (node (lf 12550856883) (lf 1008923972731666518) (lf 12550856883) (lf 12550856883)) (lf 14430150857) (lf 3277089)) (node (node (lf 30238650343447) (lf 7084369478396991160372) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956087) (lf 8559964864919107715080) (lf 69823350956087) (lf 69823350956087)) (lf 1876069) (lf 3440987)) (node (node (lf 1318945) (lf 900819989488533558) (lf 1318945) (lf 1318945)) (node (lf 126457663258818) (lf 8781343814799604269076) (lf 126457663258818) (lf 126457663258818)) (lf 1071985919098699946) (lf 100063074762763)) (node (node (lf 127555161325704) (lf 1026926275673751616) (lf 127555161325704) (lf 127555161325704)) (node (lf 1712335) (lf 1071946878650089508) (lf 1712335) (lf 1712335)) (lf 1693419988264484920) (lf 864793387331960856)))) (node (node (node (node (lf 1335429) (lf 954875276826345496) (lf 1335429) (lf 1335429)) (node (lf 1351104630041640972) (lf 1008916276150272072) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901350691461164236816) (lf 936853181466918968) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3260675)) (node (node (lf 647199) (lf 954848891365916700) (lf 647199) (lf 647199)) (node (lf 105015642742935) (lf 1035947769519194202) (lf 105015642742935) (lf 105015642742935)) (lf 122060489244874) (lf 3309873)) (node (node (lf 31338296188937) (lf 900818889037381684) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953575585) (lf 8191291192222633558024) (lf 12953575585) (lf 12953575585)) (lf 15638257891) (lf 3342703)) (node (node (lf 15235063971) (lf 1035927977370370102) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 7674728321559367811092) (lf 13490495625) (lf 13490495625)) (lf 131407076245678) (lf 126452293746699))) (node (node (node (lf 4630618117) (lf 117656200593432) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 1026932872743518284) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 8560226109981379395658) (lf 14295916739) (lf 14295916739)) (lf 3162383)) (node (node (lf 1204243) (lf 810742498443296812) (lf 1204243) (lf 1204243)) (node (lf 66524279119897) (lf 1035953267077333092) (lf 66524279119897) (lf 66524279119897)) (lf 123710025195727) (lf 3277119)) (node (node (lf 18143888236565) (lf 981883683269722164) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 8781316788803793485836) (lf 55531042054213) (lf 55531042054213)) (lf 62129454243913) (lf 105562444922904)) (node (node (lf 8412526040113556504708) (lf 954865384040333370) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314768067) (lf 8560172038198548529174) (lf 129207314768067) (lf 129207314768067)) (lf 679987) (lf 1008892084880637976))) (node (node (node (lf 1122313) (lf 7822194192156302082076) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681342992) (lf 1035944470984310868) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1540295950055694418) (lf 3162395)) (node (node (lf 46731190542357) (lf 8634085127377715462188) (lf 46731190542357) (lf 46731190542357)) (node (lf 1532061) (lf 8190984947447971807240) (lf 1532061) (lf 1532061)) (lf 6913040483) (lf 3244369)) (node (node (lf 10537312397) (lf 837769593765707830) (lf 10537312397) (lf 10537312397)) (node (lf 8412670172896167502018) (lf 1044912086343680012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1117020816129425608) (lf 94567329038380)) (node (node (lf 15637733541) (lf 954868682575216704) (lf 15637733541) (lf 15637733541)) (node (lf 936861435992506508) (lf 8191093047033168429088) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523800631) (lf 1035926877187244056))) (node (node (node (lf 1155085) (lf 8264961085922410414108) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 1035945569556414550) (lf 12550824083) (lf 12550824083)) (lf 16711868617) (lf 3227941)) (node (node (lf 84023517546408279848181766) (lf 8043600170231632674868) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 96111964126363120197550110) (lf 8559982879317617229832) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1603338648727339044) (lf 3514795)) (node (node (lf 53330676293661) (lf 954863184077553718) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 8191075026037589147668) (lf 1646665) (lf 1646665)) (lf 62129856929871) (lf 1116994971498381370)) (node (node (lf 90067113590792198824411146) (lf 1116998268758130752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 855775192826708006) (lf 14966972619) (lf 14966972619)) (lf 8523604031) (lf 900825483422728216))))) (node (node (node (node (node (lf 155653) (lf 105560632983576) (lf 155653) (lf 155653)) (node (lf 6862972516324592599178) (lf 918844282663174216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 1044926379994841126) (lf 1712209) (lf 1712209)) (lf 1040449)) (node (node (lf 774704907278172292) (lf 7822257242551085383708) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1387139475112869908) (lf 117656200806486) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1117015867253227720) (lf 3309863)) (node (node (lf 117659959222418) (lf 819754096684089396) (lf 117659959222418) (lf 117659959222418)) (node (lf 864796144299327662) (lf 747672308692598792) (lf 864796144299327662) (lf 864796144299327662)) (lf 125909316706469) (lf 3539301)) (node (node (lf 123708011454621) (lf 9150548930943806783542) (lf 123708011454621) (lf 123708011454621)) (node (lf 1477237857751474244) (lf 747678905762365460) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 61030076833871) (lf 112157702848519))) (node (node (node (lf 1335443) (lf 1117004865827602456) (lf 1335443) (lf 1335443)) (node (lf 11611234445) (lf 8634112164368642523208) (lf 11611234445) (lf 11611234445)) (node (lf 1008921229322191048) (lf 936859778536783928) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211529)) (node (node (lf 13825851530) (lf 8412697168098940895260) (lf 13825851530) (lf 13825851530)) (node (lf 1107989974220161174) (lf 1117012562812010586) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1826911) (lf 3506485)) (node (node (lf 50031738740763) (lf 7896161325630509187124) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 6051198665889813790732) (lf 5033730115) (lf 5033730115)) (lf 16040911075) (lf 3252619)) (node (node (lf 15235113123) (lf 8265042167208377647162) (lf 15235113123) (lf 15235113123)) (node (lf 15638012041) (lf 720658407509721110) (lf 15638012041) (lf 15638012041)) (lf 7584211025) (lf 136348770959472))) (node (node (node (lf 11074084997) (lf 123152819290136) (lf 11074084997) (lf 11074084997)) (node (lf 11879702699) (lf 1117004866230616140) (lf 11879702699) (lf 11879702699)) (lf 14698569875) (lf 3326223)) (node (node (lf 10403094675) (lf 9150422824656682041388) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629418) (lf 1117018060370149476) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123160269340878) (lf 3227973)) (node (node (lf 1279038238836817932) (lf 9150611980239078457396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907571876035) (lf 6051252709085342334988) (lf 125907571876035) (lf 125907571876035)) (lf 66528037642313) (lf 136348770959384)) (node (node (lf 88859811120685952352403462) (lf 1008908579568877626) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 8191093043734633545754) (lf 1679437) (lf 1679437)) (lf 1859795) (lf 85770362912792))) (node (node (node (lf 9740205143287027277830) (lf 7896017197248293535772) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12953460911) (lf 8486484176279750525014) (lf 12953460911) (lf 12953460911)) (lf 2023639) (lf 3326235)) (node (node (lf 810733704834072708) (lf 9150620983040286703660) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482909) (lf 7674512142180183867400) (lf 1482909) (lf 1482909)) (lf 15369789635) (lf 3391829)) (node (node (lf 6375612447) (lf 8043645207327418089526) (lf 6375612447) (lf 6375612447)) (node (lf 15503794371) (lf 7231799298206673846292) (lf 15503794371) (lf 15503794371)) (lf 131407411962059) (lf 954862086377865268)) (node (node (lf 15637815461) (lf 8412697187890150195264) (lf 15637815461) (lf 15637815461)) (node (lf 5436465227) (lf 1071944679626833952) (lf 5436465227) (lf 5436465227)) (lf 16712130775) (lf 864791188308672536)))) (node (node (node (node (lf 286731) (lf 981894675969933336) (lf 286731) (lf 286731)) (node (lf 8633913991695749628042) (lf 8265105225299742343240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192781) (lf 1044928579018096682) (lf 62128917192781) (lf 62128917192781)) (lf 925793)) (node (node (lf 7527046286980775231620) (lf 900805694897848348) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 1008926170815397978) (lf 1499191) (lf 1499191)) (lf 136354475983048) (lf 3260715)) (node (node (lf 31337759301653) (lf 7822284277342989189172) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015844192430) (lf 999873890375630856) (lf 105015844192430) (lf 105015844192430)) (lf 1044961022799544484) (lf 3309929)) (node (node (lf 1335331) (lf 981884782781349942) (lf 1335331) (lf 1335331)) (node (lf 1712329) (lf 882786895388934164) (lf 1712329) (lf 1712329)) (lf 110621361574202983892762670) (lf 123152819290123))) (node (node (node (lf 1089541) (lf 116555749425176) (lf 1089541) (lf 1089541)) (node (lf 792728653582860428) (lf 1117002666804641864) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123159329734856) (lf 1044957166320730168) (lf 123159329734856) (lf 123159329734856)) (lf 3326217)) (node (node (lf 5435957261) (lf 1008892086894460956) (lf 5435957261) (lf 5435957261)) (node (lf 35737953558581) (lf 1035951068054077536) (lf 35737953558581) (lf 35737953558581)) (lf 69825498701911) (lf 3424567)) (node (node (lf 120407060603027) (lf 954862084565925940) (lf 120407060603027) (lf 120407060603027)) (node (lf 1728707) (lf 666609714423037964) (lf 1728707) (lf 1728707)) (lf 16577781927) (lf 3187075)) (node (node (lf 55528357404677) (lf 8486421110491804434490) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291233317385855918090) (lf 747680005273993238) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7584161841) (lf 136348771008632))) (node (node (node (lf 13221601413) (lf 126451354222616) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 981901274516242516) (lf 11745452199) (lf 11745452199)) (lf 1531270608053633044) (lf 3211543)) (node (node (lf 12013723795) (lf 918828889500385324) (lf 12013723795) (lf 12013723795)) (node (lf 12550758555) (lf 126452293828710) (lf 12550758555) (lf 12550758555)) (lf 6510338081) (lf 3162443)) (node (node (lf 10805813403) (lf 1035926878798266420) (lf 10805813403) (lf 10805813403)) (node (lf 125908377215173) (lf 747674507715854348) (lf 125908377215173) (lf 125908377215173)) (lf 128108608659657) (lf 954848888546885643)) (node (node (lf 15503581351) (lf 1053944574903140410) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 999883785980280858) (lf 44535388872717) (lf 44535388872717)) (lf 2023543) (lf 94566456066072))) (node (node (node (lf 221195) (lf 810733702350274588) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 8486511197877514797142) (lf 3691421747) (lf 3691421747)) (lf 14967038103) (lf 3178785)) (node (node (lf 7822230220957683957892) (lf 1116987273641852972) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738356244511) (lf 675614714654539784) (lf 35738356244511) (lf 35738356244511)) (lf 15772442819) (lf 3539285)) (node (node (lf 4228112407) (lf 8412616117599299239990) (lf 4228112407) (lf 4228112407)) (node (lf 15503909059) (lf 693635710233821204) (lf 15503909059) (lf 15503909059)) (lf 130857656139946) (lf 98964502642699)) (node (node (lf 127555161342116) (lf 981890280339488832) (lf 127555161342116) (lf 127555161342116)) (node (lf 7449731147) (lf 792723698129174564) (lf 7449731147) (lf 7449731147)) (lf 16577650871) (lf 1035927976698888216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109958679560216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 9150566955237920948296) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 1071953475719856176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3187075)) (node (node (lf 647179) (lf 8486457122796149047324) (lf 647179) (lf 647179)) (node (lf 34638307581975) (lf 8634103167064992415834) (lf 34638307581975) (lf 34638307581975)) (lf 1558295504352788506) (lf 3178801)) (node (node (lf 18143619751945) (lf 864790092018352180) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 8191237149027105013768) (lf 35738356162593) (lf 35738356162593)) (lf 61029942616103) (lf 3162479)) (node (node (lf 11208532131) (lf 8486529194683838267446) (lf 11208532131) (lf 11208532131)) (node (lf 1646729) (lf 1044916484390191124) (lf 1646729) (lf 1646729)) (lf 131407344877742) (lf 1117018061242564708))) (node (node (node (lf 4630585349) (lf 1008923970718318616) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 954875278705459276) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 8560199085085080240196) (lf 6107619411) (lf 6107619411)) (lf 3260685)) (node (node (lf 3288604689) (lf 85770363600924) (lf 3288604689) (lf 3288604689)) (node (lf 66524279136281) (lf 1117015861346893920) (lf 66524279136281) (lf 66524279136281)) (lf 105785658228184424395685918) (lf 3440955)) (node (node (lf 8043618171440365453450) (lf 963869284760207412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 7674512144379207122956) (lf 1613893) (lf 1613893)) (lf 66527500755045) (lf 85763786211339)) (node (node (lf 15369347237) (lf 8486457139288823463994) (lf 15369347237) (lf 15369347237)) (node (lf 129206375243971) (lf 1044917583901818902) (lf 129206375243971) (lf 129206375243971)) (lf 974899) (lf 864776894657298456))) (node (node (node (lf 73735) (lf 8456634392) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 1026937270790029396) (lf 16040452263) (lf 16040452263)) (lf 14295802005) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 954857687458938924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581243) (lf 1117021358905032810) (lf 1581243) (lf 1581243)) (lf 15101206689) (lf 3457357)) (node (node (lf 88521223348365) (lf 98964503134260) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289221) (lf 909804095509299212) (lf 117111747289221) (lf 117111747289221)) (lf 16712016101) (lf 85770362912779)) (node (node (lf 1035927981531652258) (lf 900825486107148352) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713566560397) (lf 8560172040397571784730) (lf 112713566560397) (lf 112713566560397)) (lf 8121147447) (lf 918833285130780696))) (node (node (node (lf 1269899) (lf 7379517370382741323804) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 8486529212276024311894) (lf 12282388643) (lf 12282388643)) (lf 16711868629) (lf 3293473)) (node (node (lf 47832447000599) (lf 7379517383576880857140) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823350956063) (lf 8781325793804024987656) (lf 69823350956063) (lf 69823350956063)) (lf 57731139264581) (lf 3277151)) (node (node (lf 18144022470681) (lf 8412634131997808754742) (lf 18144022470681) (lf 18144022470681)) (node (lf 126458200129730) (lf 6051252713483388846100) (lf 126458200129730) (lf 126458200129730)) (lf 1957999) (lf 954865381221548043)) (node (node (lf 58827831877675) (lf 1026926276613275712) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 8191291207615796346916) (lf 14966989007) (lf 14966989007)) (lf 16712130793) (lf 954865381221548056)))) (node (node (node (node (lf 1597573) (lf 963882476215304216) (lf 1597573) (lf 1597573)) (node (lf 1351106279510409228) (lf 8486529204579442917448) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912858317001) (lf 1044939574134423608) (lf 114912858317001) (lf 114912858317001)) (lf 3318163)) (node (node (lf 81605370723245044590002182) (lf 8043744272225569259548) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505322663) (lf 9150639022727563657306) (lf 135802505322663) (lf 135802505322663)) (lf 122060489244826) (lf 3375413)) (node (node (lf 10330428900450345598996) (lf 900818889976905780) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115691323553) (lf 8560289124092278980616) (lf 106115691323553) (lf 106115691323553)) (lf 16040927463) (lf 3482023)) (node (node (lf 11476983971) (lf 1035927978309894198) (lf 11476983971) (lf 11476983971)) (node (lf 128106595131529) (lf 8191237155624174780436) (lf 128106595131529) (lf 128106595131529)) (lf 1076488969238724782) (lf 128652189499498))) (node (node (node (lf 4630683653) (lf 1008926169741606936) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 1026932873683042380) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 8560289163674697580624) (lf 14295916691) (lf 14295916691)) (lf 3211535)) (node (node (lf 1543675923) (lf 9150395803058917769260) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023577) (lf 1053967664647323748) (lf 66524816023577) (lf 66524816023577)) (lf 123710025162959) (lf 3309887)) (node (node (lf 18143888236557) (lf 1008905280094470196) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 8191029985643268849676) (lf 55531042086981) (lf 55531042086981)) (lf 66527500755017) (lf 116553869885451)) (node (node (lf 1368103) (lf 9150548933142830039098) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 8560226081394077073430) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1666396739890462770) (lf 1026906483658555416))) (node (node (node (lf 9739988966106397196292) (lf 774704905331245084) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11216124835161333678124) (lf 1117009263874408532) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1540295949585891350) (lf 3195163)) (node (node (lf 46732801155093) (lf 1026915280557473836) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581237) (lf 5534689829625983565832) (lf 1581237) (lf 1581237)) (lf 7181475939) (lf 3260753)) (node (node (lf 720662262378037388) (lf 9150422830154240180278) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7822338331541218279556) (lf 1071933684510556172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1925227) (lf 1116987274916986924)) (node (node (lf 11879637129) (lf 8043744292016778559552) (lf 11879637129) (lf 11879637129)) (node (lf 114362968260748) (lf 747685502832132128) (lf 114362968260748) (lf 114362968260748)) (lf 7986798679) (lf 98963563118616))) (node (node (node (lf 42334217805837) (lf 8412535038512355262492) (lf 42334217805837) (lf 42334217805837)) (node (lf 6863008549520194945170) (lf 9150621006130030886998) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15101239497) (lf 3162407)) (node (node (lf 84023517546408279781031942) (lf 8264961099116549947444) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96114251527134608588390430) (lf 720650710928326664) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1603336999258325028) (lf 3375461)) (node (node (lf 53330676293657) (lf 9150539923744552026166) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874309) (lf 6272631656766815633428) (lf 57729796874309) (lf 57729796874309)) (lf 62129856929839) (lf 105560632983559)) (node (node (lf 90068884478223274941366282) (lf 105561572900928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 882796790993584166) (lf 16040714443) (lf 16040714443)) (lf 69826438225983) (lf 954868679756480536))))) (node (node (node (node (node (lf 286725) (lf 105561572507672) (lf 286725) (lf 286725)) (node (lf 8633859947400709554314) (lf 954873079682203720) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192783) (lf 1071947978161717286) (lf 62128917192783) (lf 62128917192783)) (lf 991345)) (node (node (lf 918820095354028164) (lf 837755300114546716) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1387137825643986964) (lf 1117010363788755030) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 123159665344712) (lf 3326247)) (node (node (lf 14362787991) (lf 7822257255745224917044) (lf 14362787991) (lf 14362787991)) (node (lf 105565935583414) (lf 855758700152291336) (lf 105565935583414) (lf 105565935583414)) (lf 128108474179749) (lf 3359079)) (node (node (lf 12886220956) (lf 963870384271835190) (lf 12886220956) (lf 12886220956)) (node (lf 14027399365) (lf 765693304271880212) (lf 14027399365) (lf 14027399365)) (lf 110620845065368920025317422) (lf 1008923970718318603))) (node (node (node (lf 1597587) (lf 981901273039798296) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 1035937872975020104) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791199944) (lf 999913472794427448) (lf 114912791199944) (lf 114912791199944)) (lf 3227913)) (node (node (lf 1140957193) (lf 8486484144393913319452) (lf 1140957193) (lf 1140957193)) (node (lf 1107986125593821334) (lf 1026943867859796064) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332690034775) (lf 3522869)) (node (node (lf 85231410240267290920763402) (lf 8043735278220454035508) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1614019) (lf 6124985642184786214924) (lf 1614019) (lf 1614019)) (lf 15504007335) (lf 3408249)) (node (node (lf 8338730055520019054755) (lf 900822187572265018) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 8191075027137100775446) (lf 1663051) (lf 1663051)) (lf 7584210993) (lf 8456634379))) (node (node (node (lf 13221568645) (lf 123153758814232) (lf 13221568645) (lf 13221568645)) (node (lf 11879702695) (lf 8043744303011894837332) (lf 11879702695) (lf 11879702695)) (lf 1744981) (lf 3195157)) (node (node (lf 12013707411) (lf 8486367059599694495788) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629402) (lf 9150639029324633423974) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 122610177982670) (lf 3342661)) (node (node (lf 1279039888305586188) (lf 1026919679543509044) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289283) (lf 720652909951582220) (lf 117111747289283) (lf 117111747289283)) (lf 13282196226605860044900) (lf 9329164312)) (node (node (lf 12282290339) (lf 1026922977138868282) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921925) (lf 747682204297248794) (lf 44535388921925) (lf 44535388921925)) (lf 1859763) (lf 810742494416699416))) (node (node (node (lf 13490004101) (lf 8043591149838238384156) (lf 13490004101) (lf 13490004101)) (node (lf 12953460909) (lf 981902374027870294) (lf 12953460909) (lf 12953460909)) (lf 1761431) (lf 3440925)) (node (node (lf 954848892909928580) (lf 1035922480751755308) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1417373) (lf 8559955857719852957704) (lf 1417373) (lf 1417373)) (lf 15369789603) (lf 3424597)) (node (node (lf 2080595991) (lf 8412580088802280210486) (lf 2080595991) (lf 2080595991)) (node (lf 15503843529) (lf 7674521155976508391444) (lf 15503843529) (lf 15503843529)) (lf 131407411962027) (lf 963869282075574283)) (node (node (lf 15637717129) (lf 8486484164185122619456) (lf 15637717129) (lf 15637717129)) (node (lf 6376005711) (lf 8191291205416773091360) (lf 6376005711) (lf 6376005711)) (lf 16712130743) (lf 900819985864507416)))) (node (node (node (node (lf 286739) (lf 1008916274136809496) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 963880278936961096) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 1071950177184972842) (lf 62128917192777) (lf 62128917192777)) (lf 925761)) (node (node (lf 253969) (lf 900805695837372444) (lf 253969) (lf 253969)) (node (lf 34638441930791) (lf 9150593986731289870426) (lf 34638441930791) (lf 34638441930791)) (lf 136354475966664) (lf 3309867)) (node (node (lf 18143619768329) (lf 7896071253637961613364) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 1044909887320424456) (lf 1581121) (lf 1581121)) (lf 125909249589412) (lf 3342697)) (node (node (lf 2617548835) (lf 8486511180285328752694) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 909808493555810324) (lf 15638077641) (lf 15638077641)) (lf 131407411994831) (lf 1117015860944044043))) (node (node (node (lf 872488965) (lf 1117009263874179096) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 109959619412040) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1071978764487606328) (lf 1728595) (lf 1728595)) (lf 3178765)) (node (node (lf 2214731785) (lf 1026906484464451612) (lf 2214731785) (lf 2214731785)) (node (lf 31339772813337) (lf 1053965466563592288) (lf 31339772813337) (lf 31339772813337)) (lf 69825498701855) (lf 3178809)) (node (node (lf 837755303000948874) (lf 9150539922645040398388) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1859779) (lf 7010429357724455305228) (lf 1859779) (lf 1859779)) (lf 9076870068535266394278) (lf 3219847)) (node (node (lf 10773348923200854310916) (lf 918836586081779770) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 792716001547780118) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129454063665) (lf 774704900767711256))) (node (node (node (lf 11074183301) (lf 126452293746712) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 981901275455766612) (lf 12819226795) (lf 12819226795)) (lf 186922681532436) (lf 3227927)) (node (node (lf 14161207443) (lf 918828890439909420) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 1117019159881777254) (lf 105015911276715) (lf 105015911276715)) (lf 15101321425) (lf 3195211)) (node (node (lf 86322065875085) (lf 1053941276368257076) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853765) (lf 765688906225369100) (lf 117111478853765) (lf 117111478853765)) (lf 15638257893) (lf 954848892238331932)) (node (node (lf 15503646887) (lf 1116994970223247418) (lf 15503646887) (lf 15503646887)) (node (lf 1495239061920104460) (lf 1044919782925074458) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 8523817079) (lf 819754091852234776))) (node (node (node (lf 352267) (lf 9150395794262824747036) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 1008923971792142422) (lf 3959857203) (lf 3959857203)) (lf 16577650839) (lf 3211553)) (node (node (lf 954862087519248516) (lf 94566456623148) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 69823350956091) (lf 7674521149379438624776) (lf 69823350956091) (lf 69823350956091)) (lf 15772442787) (lf 3359063)) (node (node (lf 6375596055) (lf 900819988549009462) (lf 6375596055) (lf 6375596055)) (node (lf 15503909071) (lf 7231817312605183361044) (lf 15503909071) (lf 15503909071)) (lf 130857655943338) (lf 98965375664180)) (node (node (lf 127554490237064) (lf 1008911877164236864) (lf 127554490237064) (lf 127554490237064)) (node (lf 7449862223) (lf 936838887815708708) (lf 7449862223) (lf 7449862223)) (lf 2039929) (lf 100063074762776)))) (node (node (node (node (lf 1138821) (lf 1117002666804314136) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 981894678385999944) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 8191291214212866113584) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3195139)) (node (node (lf 385031) (lf 954848890426392604) (lf 385031) (lf 385031)) (node (lf 93696104730989123407855638) (lf 1026940569324912730) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 122610245066955) (lf 3211569)) (node (node (lf 31338296188949) (lf 864790092957876276) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953509409) (lf 7674755336560062316552) (lf 35737953509409) (lf 35737953509409)) (lf 13208400242012188368994) (lf 3285391)) (node (node (lf 11476967587) (lf 1026920778115612726) (lf 11476967587) (lf 11476967587)) (node (lf 15638012041) (lf 1071938082557067284) (lf 15638012041) (lf 15638012041)) (lf 1076488969238724782) (lf 125353654730852))) (node (node (node (lf 1409392645) (lf 1053959967663112216) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 9150548943038434689100) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 8191291225207982391364) (lf 14430150867) (lf 14430150867)) (lf 3293453)) (node (node (lf 5436088337) (lf 1116978477951549468) (lf 5436088337) (lf 5436088337)) (node (lf 35737953542169) (lf 1035953266137808996) (lf 35737953542169) (lf 35737953542169)) (lf 105785658223678075989245982) (lf 3506491)) (node (node (lf 981886983751221386) (lf 8634058110177997701172) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 46734412161093) (lf 8191020978444014092300) (lf 46734412161093) (lf 46734412161093)) (lf 57731273498697) (lf 85771235328024)) (node (node (lf 15369412773) (lf 954865383100809274) (lf 15369412773) (lf 15369412773)) (node (lf 129207314784459) (lf 1071939182068695062) (lf 129207314784459) (lf 129207314784459)) (lf 811091) (lf 900805692213133336))) (node (node (node (lf 188423) (lf 136347898544152) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 1026937271729553492) (lf 16040583343) (lf 16040583343)) (lf 117112082825364) (lf 3408153)) (node (node (lf 1220629) (lf 9150548925446248644652) (lf 1220629) (lf 1220629)) (node (lf 1532085) (lf 136347898544240) (lf 1532085) (lf 1532085)) (lf 123709957996704) (lf 3178833)) (node (node (lf 10805813397) (lf 1116991672091082804) (lf 10805813397) (lf 10805813397)) (node (lf 125907840311429) (lf 936825693676175372) (lf 125907840311429) (lf 125907840311429)) (lf 15638241481) (lf 864785690750451719)) (node (node (lf 11879637157) (lf 900825487046672448) (lf 11879637157) (lf 11879637157)) (node (lf 114912724033677) (lf 8191291202118238208026) (lf 114912724033677) (lf 114912724033677)) (lf 8523800679) (lf 981883680853491736))) (node (node (node (lf 1400971) (lf 7822239228152575868956) (lf 1400971) (lf 1400971)) (node (lf 12282388627) (lf 1026938370301657174) (lf 12282388627) (lf 12282388627)) (lf 15101255881) (lf 3326241)) (node (node (lf 84022336846697872777953286) (lf 7822239241346715402292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576148527) (lf 7231817306008113594376) (lf 34638576148527) (lf 34638576148527)) (lf 57731139018789) (lf 3318163)) (node (node (lf 35736342732825) (lf 8043735279319965663286) (lf 35736342732825) (lf 35736342732825)) (node (lf 126458200178888) (lf 720657307998093332) (lf 126458200178888) (lf 126458200178888)) (lf 62129856929895) (lf 981886982677020730)) (node (node (lf 32438747488291) (lf 1035933474928508992) (lf 32438747488291) (lf 32438747488291)) (node (lf 16040730831) (lf 765703199876530214) (lf 16040730831) (lf 16040730831)) (lf 16712122600) (lf 102262098051096)))) (node (node (node (node (lf 1204363) (lf 1008918473160097816) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 1026930673720262728) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 909834881834975288) (lf 123709085573325) (lf 123709085573325)) (lf 3350935)) (node (node (lf 1433739) (lf 963856089681149980) (lf 1433739) (lf 1433739)) (node (lf 135801968320663) (lf 1053962168028708954) (lf 135801968320663) (lf 135801968320663)) (lf 122060489179290) (lf 3391797)) (node (node (lf 10330428900450345582600) (lf 918833287546896436) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953460897) (lf 5534689831825006821388) (lf 12953460897) (lf 12953460897)) (lf 131407277777063) (lf 3359091)) (node (node (lf 12013854883) (lf 1116992771199991862) (lf 12013854883) (lf 12013854883)) (node (lf 15638077641) (lf 7674755343157132083220) (lf 15638077641) (lf 15638077641)) (lf 7584211049) (lf 1117021359777448042))) (node (node (node (lf 4630814725) (lf 1026940568519524376) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 9150639015030982262860) (lf 4228243495) (lf 4228243495)) (lf 14698602707) (lf 3244303)) (node (node (lf 1812111379) (lf 8486322023603420708908) (lf 1812111379) (lf 1812111379)) (node (lf 11511308769138242404376) (lf 1053967665586847844) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 122610245099727) (lf 3350935)) (node (node (lf 15944730714125) (lf 1008905281033994292) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 6051225687487578062860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66528037642341) (lf 116557561364504)) (node (node (lf 10846928735012479320070) (lf 981886980865081402) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634004080183119200394) (lf 6051252716781923729434) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023651) (lf 1035913683047514136))) (node (node (node (lf 79791760533807327459983364) (lf 6715425576528734748700) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11216124826914795126800) (lf 116556689178708) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1761491) (lf 3244315)) (node (node (lf 46732801187861) (lf 9150611975841031946284) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581229) (lf 5903624711100845686792) (lf 1581229) (lf 1581229)) (lf 7181492323) (lf 3293521)) (node (node (lf 2214846491) (lf 7379562420672666271798) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 8191291194421656813580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 61030076604459) (lf 864790093830291508)) (node (node (lf 15637815463) (lf 963875880890449984) (lf 15637815463) (lf 15637815463)) (node (lf 112713499443340) (lf 936836688792453152) (lf 112713499443340) (lf 112713499443340)) (lf 7986798647) (lf 1116991671687872536))) (node (node (node (lf 80999653353768227677749252) (lf 8486322014807327686684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 1035945570495938646) (lf 1482805) (lf 1482805)) (lf 16711950549) (lf 3211559)) (node (node (lf 118209782145171) (lf 8412535051706494795828) (lf 118209782145171) (lf 118209782145171)) (node (lf 96114251522628260181950494) (lf 8191075019440519381000) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1603338648727093284) (lf 3391845)) (node (node (lf 87045020344130017658339344) (lf 954863185017077814) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535120437257) (lf 6493992585651732906004) (lf 44535120437257) (lf 44535120437257)) (lf 69826572574823) (lf 105560632983563)) (node (node (lf 90068884532267569981440010) (lf 1116998269160849472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1827023) (lf 909818389160460326) (lf 1827023) (lf 1827023)) (lf 1040505) (lf 981890277923356696))))) (node (node (node (node (node (lf 548869) (lf 918844280247222296) (lf 548869) (lf 548869)) (node (lf 8633913991695816810634) (lf 954873080621727816) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750395977) (lf 792726996664057898) (lf 53331750395977) (lf 53331750395977)) (lf 991329)) (node (node (lf 918828891447050372) (lf 7822284264148849655836) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1387139475112755220) (lf 8412724223781565628506) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 136354475983060) (lf 3162411)) (node (node (lf 18143619768341) (lf 837768494254080052) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565935583406) (lf 882780298319167496) (lf 105565935583406) (lf 105565935583406)) (lf 127558718603460) (lf 3408231)) (node (node (lf 15033704604) (lf 8265123229802647207990) (lf 15033704604) (lf 15033704604)) (node (lf 1646789) (lf 792714902036152340) (lf 1646789) (lf 1646789)) (lf 110621361578709332567638062) (lf 119856096477274))) (node (node (node (lf 1597603) (lf 1026937269984591896) (lf 1597603) (lf 1597603)) (node (lf 11879686285) (lf 9150620998433449492552) (lf 11879686285) (lf 11879686285)) (node (lf 123159329751244) (lf 1044949469739221048) (lf 123159329751244) (lf 123159329751244)) (lf 3260681)) (node (node (lf 2214731789) (lf 981870488190664732) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220062870) (lf 9150612004428334268512) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 69825498701915) (lf 3359031)) (node (node (lf 85232590831888008332066826) (lf 8412670159695316156468) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 6272559594774731063308) (lf 13624713411) (lf 13624713411)) (lf 16577847527) (lf 3449251)) (node (node (lf 1351717) (lf 9150485882748046737466) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 8560009908611962896406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856716849) (lf 9329164400))) (node (node (node (lf 10000375941) (lf 125351842578456) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 963886876006727764) (lf 12819243183) (lf 12819243183)) (lf 186922681647172) (lf 3227925)) (node (node (lf 14161191059) (lf 900814490990870572) (lf 14161191059) (lf 14161191059)) (node (lf 1414162721943142426) (lf 1053968765098475622) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1843297) (lf 3457353)) (node (node (lf 88521223397525) (lf 1035926877858742324) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182403) (lf 7231844329804901122060) (lf 125908377182403) (lf 125908377182403)) (lf 13282160193960349040712) (lf 810733704162213916)) (node (node (lf 15503515811) (lf 1026922978078392378) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 8781415875692177211418) (lf 44535388921869) (lf 44535388921869)) (lf 1728691) (lf 954857684640038936))) (node (node (node (lf 13422895236) (lf 8412526031313100505116) (lf 13422895236) (lf 13422895236)) (node (lf 105564995961004) (lf 9150566962934502342742) (lf 105564995961004) (lf 105564995961004)) (lf 14967038163) (lf 3490077)) (node (node (lf 954862087519248530) (lf 1053936878321745964) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564735) (lf 5903633718300100444168) (lf 1564735) (lf 1564735)) (lf 15772475619) (lf 3473749)) (node (node (lf 4228112411) (lf 8486367065097252634678) (lf 4228112411) (lf 4228112411)) (node (lf 15503909065) (lf 8191029990041315360788) (lf 15503909065) (lf 15503909065)) (lf 131407411765419) (lf 98963563118603)) (node (node (lf 15637815433) (lf 981890279399964736) (lf 15637815433) (lf 15637815433)) (node (lf 7449747535) (lf 747687701855387684) (lf 7449747535) (lf 7449747535)) (lf 16577781975) (lf 954863182198259736)))) (node (node (node (node (lf 548883) (lf 1026930672914726936) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 963880279876485192) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 936845484885475376) (lf 53331750363153) (lf 53331750363153)) (lf 794689)) (node (node (lf 385041) (lf 8043735265026314502172) (lf 385041) (lf 385041)) (node (lf 34638441930775) (lf 1008926171754922074) (lf 34638441930775) (lf 34638441930775)) (lf 1794139) (lf 3457325)) (node (node (lf 31338296188951) (lf 8043645206227906461748) (lf 31338296188951) (lf 31338296188951)) (node (lf 35738356228145) (lf 1071931485487300616) (lf 35738356228145) (lf 35738356228145)) (lf 127558718357668) (lf 3359083)) (node (node (lf 2885984291) (lf 1008906379606097974) (lf 2885984291) (lf 2885984291)) (node (lf 14027399305) (lf 936830091722686484) (lf 14027399305) (lf 14027399305)) (lf 131407411994799) (lf 123153758814219))) (node (node (node (lf 1409359877) (lf 116556688949272) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 1117002667207360584) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 1071984262045827128) (lf 5839167571) (lf 5839167571)) (lf 3195149)) (node (node (lf 3288473609) (lf 1026906485403975708) (lf 3288473609) (lf 3288473609)) (node (lf 66524279136309) (lf 1117015860944175200) (lf 66524279136309) (lf 66524279136309)) (lf 69825364451415) (lf 3211577)) (node (node (lf 981870491076804746) (lf 954862085505450036) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161633475) (lf 7231790286609372577804) (lf 14161633475) (lf 14161633475)) (lf 1908841) (lf 3416479)) (node (node (lf 10773348927598900822020) (lf 9150503897146556252218) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416455883) (lf 936831191234314262) (lf 120410416455883) (lf 120410416455883)) (lf 7583965233) (lf 819740897712504856))) (node (node (node (lf 13221666949) (lf 128650377510936) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 1008922872280514644) (lf 16040452267) (lf 16040452267)) (lf 14295916741) (lf 3277079)) (node (node (lf 12013756563) (lf 954857686519414828) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 1117021358502314090) (lf 105015911211163) (lf 105015911211163)) (lf 15101321377) (lf 3244363)) (node (node (lf 10537361557) (lf 1053941277307781172) (lf 10537361557) (lf 10537361557)) (node (lf 125907571875973) (lf 792710503989641228) (lf 125907571875973) (lf 125907571875973)) (lf 16712016103) (lf 981870490002604060)) (node (node (lf 127005875298467) (lf 102263038017594) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 1071941381091950618) (lf 114912724082885) (lf 114912724082885)) (lf 8121147495) (lf 837768490630152216))) (node (node (node (lf 614411) (lf 810733703289798684) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 9150593984532266614870) (lf 3959873587) (lf 3959873587)) (lf 15101255893) (lf 3244321)) (node (node (lf 1237015) (lf 1116987274044571692) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 8191029983444245594120) (lf 35738356211759) (lf 35738356211759)) (lf 8634112179769926238370) (lf 3408215)) (node (node (lf 6375858207) (lf 9150485880549023481910) (lf 6375858207) (lf 6375858207)) (node (lf 117661570236610) (lf 8191048004439824875540) (lf 117661570236610) (lf 117661570236610)) (lf 129207784521898) (lf 1008906378532012043)) (node (node (lf 127555161342088) (lf 1008911878103760960) (lf 127555161342088) (lf 127555161342088)) (node (lf 14027448523) (lf 1044925280483213348) (lf 14027448523) (lf 14027448523)) (lf 8121032761) (lf 100064014286872)))) (node (node (node (node (lf 1204357) (lf 109959619084312) (lf 1204357) (lf 1204357)) (node (lf 1351106279510458404) (lf 1008916275210747976) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553901350691461298454544) (lf 882809985133166648) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3252619)) (node (node (lf 385055) (lf 9150539909450900865052) (lf 385055) (lf 385055)) (node (lf 105015642841255) (lf 1026940570264436826) (lf 105015642841255) (lf 105015642841255)) (lf 122610245001371) (lf 3244337)) (node (node (lf 31337759285257) (lf 7822320306140008218676) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575601) (lf 8560199052099731406856) (lf 12953575601) (lf 12953575601)) (lf 108203214782563847118798886) (lf 3309935)) (node (node (lf 12013838499) (lf 1026920779055136822) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 8560145015501272629268) (lf 114912455598217) (lf 114912455598217)) (lf 131407344681134) (lf 126451354222603))) (node (node (node (lf 2483134469) (lf 117655261069336) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 8486529206778466173004) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 8560289157077627813956) (lf 14698586323) (lf 14698586323)) (lf 3326221)) (node (node (lf 5436219409) (lf 7822230229749414133804) (lf 5436219409) (lf 5436219409)) (node (lf 66524816023605) (lf 9150621013826612281444) (lf 66524816023605) (lf 66524816023605)) (lf 123710025195735) (lf 3244351)) (node (node (lf 1286173) (lf 981883682330198068) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 8559955859918876213260) (lf 55530505183301) (lf 55530505183301)) (lf 66528037642343) (lf 98965375057944)) (node (node (lf 15369281669) (lf 9150539925943575281722) (lf 15369281669) (lf 15369281669)) (node (lf 129207314800843) (lf 7674728322658879438870) (lf 129207314800843) (lf 129207314800843)) (lf 811059) (lf 981870486713761816))) (node (node (node (lf 319495) (lf 6641602571436743295004) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 1035944470044786772) (lf 1450033) (lf 1450033)) (lf 1761367) (lf 3490073)) (node (node (lf 29139004497941) (lf 963864886713696300) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532077) (lf 5460866824533992112136) (lf 1532077) (lf 1532077)) (lf 1859683) (lf 3211601)) (node (node (lf 10805813389) (lf 8264979114614571089974) (lf 10805813389) (lf 10805813389)) (node (lf 125908377182341) (lf 999876089398886412) (lf 125908377182341) (lf 125908377182341)) (lf 16712016073) (lf 1008900880973791243)) (node (node (lf 11208532105) (lf 954868681635692608) (lf 11208532105) (lf 11208532105)) (node (lf 114362968260804) (lf 8560226083593100328986) (lf 114362968260804) (lf 114362968260804)) (lf 8523800663) (lf 1026919677798285336))) (node (node (node (lf 1663115) (lf 8043600157037493141532) (lf 1663115) (lf 1663115)) (node (lf 12550824099) (lf 1026938371241181270) (lf 12550824099) (lf 12550824099)) (lf 16711950551) (lf 3195173)) (node (node (lf 84023517438318590189256710) (lf 7896026217641687826484) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216705591) (lf 7674539163777948139528) (lf 69823216705591) (lf 69823216705591)) (lf 1603338648727339076) (lf 3342687)) (node (node (lf 53328528777241) (lf 8486457137089800208438) (lf 53328528777241) (lf 53328528777241)) (node (lf 126458200178882) (lf 7231844334202947633172) (lf 126458200178882) (lf 126458200178882)) (lf 69826572574827) (lf 102263910432826)) (node (node (lf 58827831894059) (lf 1035933475868033088) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695947) (lf 792724797640802342) (lf 1695947) (lf 1695947)) (lf 8523735103) (lf 102263037575192)))) (node (node (node (node (lf 1335435) (lf 1026932871938015256) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 9150611991234194735176) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573321) (lf 936856480001851448) (lf 123709085573321) (lf 123709085573321)) (lf 3514795)) (node (node (lf 1695883) (lf 9150548916650155622428) (lf 1695883) (lf 1695883)) (node (lf 855784546461073558) (lf 1117012562409291866) (lf 855784546461073558) (lf 855784546461073558)) (lf 120410617757850) (lf 3424565)) (node (node (lf 1269787) (lf 9150503893848021368884) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 5682263784414951669772) (lf 106115624206496) (lf 106115624206496)) (lf 16577798375) (lf 3506547)) (node (node (lf 15235080355) (lf 100064014762038) (lf 15235080355) (lf 15235080355)) (node (lf 14027399305) (lf 8191291198819703324692) (lf 14027399305) (lf 14027399305)) (lf 62129856913489) (lf 136347495825415))) (node (node (node (lf 9463472261) (lf 119854284357656) (lf 9463472261) (lf 9463472261)) (node (lf 7449468967) (lf 1117004865827897420) (lf 7449468967) (lf 7449468967)) (lf 14430134419) (lf 3260687)) (node (node (lf 1812127763) (lf 819749697698054188) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 1117018059967430756) (lf 1531963) (lf 1531963)) (lf 1008928926708973774) (lf 3547567)) (node (node (lf 18143888187405) (lf 8486529193584326639668) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 693631312187310092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129454227529) (lf 117653515730955)) (node (node (lf 10847144907794593103878) (lf 981886981804605498) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478226456714) (lf 720660606532976666) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2023635) (lf 85769423388696))) (node (node (node (lf 9740205138888510980100) (lf 7084360458003596869660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11216124835161333678096) (lf 1117009264277127252) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1827031) (lf 3277083)) (node (node (lf 83418980732527781374738436) (lf 1026915281496997932) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581213) (lf 666607515399782408) (lf 1581213) (lf 1581213)) (lf 15504023779) (lf 3342673)) (node (node (lf 2214846487) (lf 7822284278442500816950) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 5903633724897170210836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1630363545429098570) (lf 918833289358835764)) (node (node (lf 15637733513) (lf 963875881829974080) (lf 15637733513) (lf 15637733513)) (node (lf 114362968211596) (lf 999887084515164192) (lf 114362968211596) (lf 114362968211596)) (lf 7986667575) (lf 98964502642712))) (node (node (node (lf 81000833945388945089052676) (lf 819740901605031964) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 1053959969005453398) (lf 31339638464533) (lf 31339638464533)) (lf 16711852233) (lf 3227943)) (node (node (lf 12215050386) (lf 8486322028001467220020) (lf 12215050386) (lf 12215050386)) (node (lf 106115691405495) (lf 8560009900915381501960) (lf 106115691405495) (lf 106115691405495)) (lf 128108474425541) (lf 3457381)) (node (node (lf 87046200935750735069642768) (lf 8486466144289054965814) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259970569) (lf 738671706507608084) (lf 57729259970569) (lf 57729259970569)) (lf 69826572574799) (lf 1116998270033264704)) (node (node (lf 129205167038635) (lf 8265060189303468556360) (lf 129205167038635) (lf 129205167038635)) (node (lf 1958095) (lf 936839987327336486) (lf 1958095) (lf 1958095)) (lf 1040497) (lf 1026926274868150296))))))
set_option maxRecDepth 524288 in
private def p22217 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2637c86c88ccf1be433347118e361c42384c71b0e111b4e38d86d28d8f1c6c36346ff8e361bfa30cc7310c311c3e398870e8e0b1cc438246bd8d7a1c62386c6bd0e191bde35e86f68dbf1af436f46c58d7a1b1237ac6f50e2d1c2e37a870a8de71c5437946718e2a19c230ac72d0c291b0639686c08cef1cb433b45bb8e4216ea38ec71f0b75186638e85ba8027186400946158c2a004a308c611002533ce056805319e534fe02b8d3e998702fc02a8cc29abf05746af4c7b80ea31ea63ec07518f90a260268288844301d411043bb80ee0eea045c0710115021e0388086877b01dc1de420b80ea082a101c0750405081603a8204840f01d41034c4380ea310a104c075041102160388084810701c4041408980e20222620c073188104be039812e825b01cc096413380e604ca632c32918c931760228c5c9a33054c68c46878d0e07ea679ccf300b5357e03580bd027204926aec6a10d1f1c6c3474d1980e2020c16e81848d2b005c65f46898d2a1a22680c043197d197e035865e99d3133c0c34c75899e31d232fc1290cbe07f2653c45f0985197e674865e8d771bd435d4683847a015c0b38d011a3119fe148868285fb08f40b382c1194e0bf433f87230d6d1b4635e86d08cb31cac32c4cb3994e07cc6594d5b8176041c07a4d59849233fa650c60d03012786547860313c131260228c488137026c2d38ca09aaf08540548ca4837f015c0df4d5580ea354e1278cfe8c7f18fc04d4d5188ea019a6a7c6051541353613180a29a03340435b4d4b80a6331a6a4c5a70825351e03980a298df014c6374d2b849e34aa6a2c3c30849350e2fd8aa09a83182c55046998d32026a69fc237194d1b3639686cc9a7b01d469e43bf80ee0efa69ec243014534ee23281008c73014c04d86390e56188402f8005195112d62fd84b49a730fcc0514cc98136332407b4d3785320c2a1e0c077078134d61be84109a6709140514d31805a0202697c4c7096531be12f8c6f194d34b636a84129a5701d4051459b87fe166a694c2550b2d349e12a80a29a4b134c21446438c86026a691c5fb05f9348604d86390e56188402f4d1f8992315268ec6250db1346e31c809a9943328412f4ca9995206fa68ac0531a29346616082f89a2f0c941b7406380a6018a68ac03100b5344e08680ad04621a0a688c60f02fd343e294859a9a1b014c019837f00b9342e189825e996f132420b468380a6334437a8683037a00340028cb699a3014c314865119a11a6634c81c08d731c5435c468d8dea1a32684c461020119860b3806b0cc11b0e39186c28cc30be409286bb0dea198231dc63b0135315604d841718aa18e2679ccf302f9341e2fe8ac09a0b189431841f9858207e2681c06d03f133a638a868a8e5f01c41128ce88c3b187436f46418c82026a371c72f0dc531b61368282858b09b416246878d0e31b412c4d018e4619fc6534ad18c0a2b4267fc3ff014533f6136828099f710042cb4cf987ea028a67bc72b0d0d33d6391867e99e719bc312c7230c4933c602a809b199203ea358c7310d6133be126830699db1a2434a825c99d70104033462f8e5a18ba651cca304b933a6024808299cf00fc0334ce58e5a1a2234cc6990cfd337e02b8cde99c7134c0c34ce180e200fc041461d81361874321463d8c7a026a66fc191037d33761d0806699b700fc65f4cd983d60e540334cd788ca041266ac04318c5334e02280668c9b134c0c44617899e0622309c055015e044404d86390c7a184c30b86210c9a334602d800301e9333e03e82590c5e1a563968694999b01dc1f780a299971c8c3264cc98c9a1a66391863c8c37186c34c46498e561922663c05b193f026c64f8620998b1c5432f4cb398de096233dccb30cf5330e0b280f499831cac33d465b8e5a196a65fc39300cd32f604d865b0e5a18ea65dc66b02fd04c603981309973030407f464f8c9e1c543404cb781ea016c65ac64919671cac3104cb18cda19163968644995f00fc6314cad87e2028a655c61b0d0532a6341809b0c36190209ac0730269329e0c881bc826b032409a4ca584b2328e04d8ca18d26327e3958638993b326c64ac5fd1929326e4778c998bfe23aa3e5c7cb0bfe1f2264bc0730269325630288ec991b32343584c93833a067c2e44c918242050234ec72f0d39323e0cb80288d4f1cc43534c8d8e621a6a645c4310891322607982948dcb199432bc7270dc9187e30f8656990f1b84376c7310dd9321614188df8d46187c374844891b7237c2ff88da990713bc2e44c81850631fe332869f8e4e1a7a277c023004a13ba63ec24d040531ee125820498f310bc2234c77802e00941ad4221832a08841014c7587fa31d2233c46b08ce034a144c289018a038a628c32918a131d622f84be98e701dc1fb8329078131c612e8c6f8cf631b6395869298d70dc42f3836e98d31c543274c678a32147c2e44199813e00a20cbc19703321722632c3f706dd318e1cf806698c310040514c5f87c6105262ec39900cd316e2688c5987e610a262bc31d04cd315639586d498a709242cc4c5180ee0fdc1dd4c4f87e20e14626c32506e131161f88c4498970fc41c7837098930e5c0334c4787e20e3c1b74c45871e10a2621c19b04051bf639786fc987b14a461e441f883e028a620c0d1025d30fe21c843b005130f60cd824b03a5) (ReplayFast.packedGroup 6 0x1a741414e8181b637ac73fce3f18d937ae06d8dea9cfb08c4393467f822219fa73dc18d047e06fa73cc4111ac7358c36c4e7783320dc273ac3ff06e134de1288d3687770c9c1dd4e73817a04f40934e71892204a2691c16f0482348a737c165017e03ea736c05502da1902493c49718a1224611b81c288d30334234810290cf05ac07d43af875e12f23ebc357009a1432387c70f0d3513ce34d86a50c321ca427985f08f771f5c43387bb01b62242433c0d701ba209a3ebc7d710ce03644934e6b820239a600e80a28dcb01ec3724e67886a17ac2e44c85867216ce26d84f68b6316c42d98c849ccb10f41b084989bcb13846be8de50ad1152e26f854a869f0d0c1a780288dcb0514372844a9cc7012c0454e6197ea2ff42ae8c048f33136c27c87990e0519ee33d805e9cbf302c5ac82111821397606c8dea8a97152c2834e5b80ee01cc24e4e598bc217d265bc09f00ee01c465b4e578aae17d272ac5fd0c0a1e9a725c07700ea35f40388021002a392a38ec71d1ca71ba42234e518dd21c72727c5990ae139365ba8b6b02762caa725c3dd07b610841af4e498dfe1a82723c26b01ae0a0a3b1c26b05051d365b9813b16451d1e26d84f88e7b136c0f985608e6b1cd43a3873701ba1cf23a3c0d901ae1d8a39ac7350e8e036c3a64e458bbe3222721c6a30dd237aa720c2831c7f1a943754e3d8dfe13da698c1811a6219ba65bc42907b50a562e9826f055e0a0c65b82949c77012c04341a18342068c2e44e3980da08bc3204e37810e0b940424e35899e130a6cfc3251b3d38ce05f8cc89c63379c1e04e2f80de0fa437c4e2d847a05bc31e4e2b843e021a714c3ff06e9389e1f884249c4b090c10e8e23832a080a710c04300cd38762fe8e1c9c3f150429e8a249c3b18145654e1b8a6e14ec2998a1c9c33181470bc5fd145938567098e150bfe180c4fc4e1595aa18344fe4e138c0a17f430489fa9c230f1c1e28b2e9c1f183454f4e0d8c0a279a705c55d1b59382601683c700fd381e24883a69c0b01340744e038a52074a092c165017e0492700cd310c613416682807c9bff15742c34dfd80ea09340514dfb817602fc58f46158c2a188a664c055199137e611782590d12340a0fdc22f031e083c0fd4df78b4e097a6fac45f1be70ff41ba436187ee0d826f8c2cf18f937be237847506b5314e2008c529bdb136427c4deb885e112228bc5171bd31c1437d4de7887a126a076c0c30259039e076801701cd3796127822086c30ca41b8435986b2006c1b04de380960f4c193835a8f331a9414047978f3217fc3cb4de1876a36c26efc5eb054537766468c6c9bb713842b44dd9876a12626ebc4e509c600a26eac4370931374e06e81429ba313842844dcf84da0b1a6e6c1950409124e21884929b970934167830a9b93002c0df4dc780de0fac37c4dc5864a0e1c1b74dc18096021238bc03500aa029c6e087171b8719243164dc1827e01f26dfc033015e0dfc02f4dbd89ce15a26ddc03f010936e612483f50b2936de06480fe897b12f421e84989b6b03240964db3851e03d26d8c43d096e12626d7c0c3028e04b26bbc32508d635da6d6c20f031e33b26d5c025018a031c1bb8da98a46149c2e4432d865a0cac2e4467b8cf606fa6d3c3f106e136961c5837498af0b9462b4da387160dba6d0c3fd06ed367e1c483709b3b0f9437c4d9b805a0df41e5805d1b33341403f415582aa061265dc6491975365e27085069acf08dc0c8806d00ae18f43208cf50d1a359a27dc4d909f53656052802d00b5364e11d863c9b23091c6564d8f862e099a6c6c5990b2e139c2b74d8b8182040a6c4c05106b5361e2328d85820200941b74d8382fe01fc317866c8c2f0c3430b4d81872633aa6b4c4011ad135fe11885130b421612630c25518c135f6270856e9af7191c3184d7988be35de1fe836e9aeb09b41614d73879601fa688c3f106dd05f6688817c802703dc63480129ae30fc42114d6f864a0d6a638c2310a26168463881be9adb1be465d4d2d8df234b26b5c023037135a612a85989acf06f40fe828b057e0c0a6b2c4570a220dda6b1c62500bd31361ff8c4c9ac30adc3ed4d5b84aa33fa676c22f19da07ea6abc32507120d7a69ac62500c534c6312805a9a37057409c802f19e53466192835e8d0f01b4107818f0d0d344e12e860d04b1342e0608d3a996b32d402d4ccf80b632d46614cb78d4e1a6a396c231015200dc10a872c996733d469f4ca9821a330a637c0471a31318e08085eb05410a9e232836e853f0a7c2e082a68e63015c6594687845e1a1a396c069199d1cae0348d568e4f015c654469980ae1a62391c04118c51c861188c6e85fb015c17e41f980da07e238fc0b11a691c6e1f28cb68e3308cc68544b587da12d238bc15f1ab51c560af8d128e2701a4698405f80a6017a02dc05300b50186029806080bb014c02e412580d604920dec05703790206034808083f701b40fd412780d6049a094c06b025101f6034807c875301bc1d441c380ae070a0e0c057038103ee02a80fa81ef015407b40f980aa03e207ac05501e90e9e03783a6875701bc1d5407f80d201fa0fec06d03f90eb603783ac8d571c9c35546798e4619e2323c7230c8d1be63958d1a8c231cac30846cb8e561c4a35fc72b0d951a9635f86a48d231afc34846698d7e19a2374c6f90dd1)) (q (ReplayFast.packedGroup 6 0x20e27cbc5e51f29031e06280c70b9117662e685d89f2b09d4150495784da09ac4ab4f938886126a7c8c5cf14f93e3e41785ff10553e362ff88c69f173e2c306860310a53e2e4018f898bfe20127c3c8131f0b17fc40b4a0d941a17fc5074f8388fa3b6a7c0c5cd0ba22a0a7bfc5cd0ba6267a7bec5330a7a251a7bdc91505761f7a7bcc5a70c3929ee2ea8a7a9eef0ff426249f993f20ad44284f75864a0dca7b9c1ef1c4207aa7b8c53515913dbe2ff89369edb28b430189d2921f243c30689369ed715d428a4f6991d606a44a84f67945e17fc5154f659eca2a8a469c8d3119d3d962ff8a9e8bb3175c2ec89828daf1b3436b4f639ea6246a707ce0f1ec3180c7afc60d1541383e4f585ff13cd27a670789e89ebb10740514661817a19821a2c34508a93d6e4fe82b510a93d6635f862c954b2a94300860b158126464c885ff131d3d5e19d833914053d5652688411ea709ac1568e4093ff0cec19c89fe9ca339442254f518a5e39627a7c4a709562992418c4a7095620c27a6c4db0ac11fa615587e88f3306a43cc4f4b8d3a195220dc41b01453bc677884fc9e93210c7a3c5ff10893a7e06d8e9e8e3b10bc38e4f458bea178c24248d38bfe234a720c0db1c813d0e1fc83bc98f30cd463c4f37832a3cda7a0c4df0a153cfe39285f09e7b0064013835a9e7715542834f3987f2130a13cc101053d09de13b827900513cde12182049e6b06dc2854cb181be32c40bf4f33864e0ef2798c5e9039a137c2a6852c9e5f14b4796c3ff06dd3cae2a78e589dc3035c7704f299c9237b2793c5b705093c96023808294df12bc2538a6e990309ac06b82ad1902050a272c4e503621422791c04d08a9394e2178339190a394c3804aa98c0e2aa2790c0db08911dae0e6876a9e3f03643ef4f1d9d262c92781cf030e01186613585dd0c313c6e26e85810a293c6613582809e2f39241434f1583920a7a138c2711e2717a41524f1181b61ed2720ce411bd53c3e2f784f89e1b01240454f0b84d60abc1404f079e0e0a0a784c11f09353c1e78186a2954f2b0c3008aa68ed717a43b54f058e021c0c35286e9050a16e42254f038dd21132780c0dd0676113277fc3ef07793bf619483f70779222e29e854111153bee77d86030bfa27a277dc9eb0c122a8a77cca5f0bfe17f452d4a5f94ba181452f4aaf955e17fc3008a4e955f29743058a50927b24f477c85ff0bfa2aba77cc93d15621814559493d8c02182c3038ad492773bdc49d85ff12793bde300860b12a53bd6012801b01d12a462c08a90991b32346ba4ef388963bc637487008a970d242a54eef819204ba776c7250d3a1b8c14185b908913bae2ff89549dd3037406d87c29dcf00a413c8ee5887e1722535c4af14d51ece06e80db0f6534b605b8d2c8de31a7c37849d99b9e323467e49d79dca27642ff89d69dcb180c3068a5c9db324bc2ff892a93f713742ed89ef84da39424f6c9ed0c1a183c76c49ed93de18042ff89ec93df27ec30589ee9dc70ce463c4ee1855e1d8a568cad10bfe17f45674ad195a22b4a76fcedf0bfe183448a4edf92a6180c4894edd8bfa18144a94edb9d4217fc3028954954b2aa42ff8aa49db32ac430189ec8f73036c06e87b89d3f3a7c2264ed78c02245276ac19b0496082a750c9530bfa254273cc0b11cf1145e298851680fb02cc03e4d83814e360a716c5d51d4137de05b8df69b57015c716472187fe36aa040c0af0e4100de01b80809ce305a47384e1f8a66387a6b9c0ab1ae53b4e12380a29b6705ac6d94d9b8156366a68dc1131a3507e611c81f88e3702d438d471981661c6225ac16f09693ad61f18eb49d4f00d47534ed1819234ea767c5311bd9380e1298e028e27029438942c9849a0b22621c24b18853b3602481b8877f0efc1de8437064e11523c5c78b0c021e92265c4cb02fd3b2e035806d1b9d3b261fe845f1b893b1e2fe87a48f0317fc3068780843306a410c4ec5830613523b5c27105411d9e3b385ff0ed53b0e2e382a49d830fec12785670b2922460c888909d7f01340754e1b8bb617442eb8acc956f17ac2f48372944f14fc29c8543156d287e298853f0a7a289a50dca1f1c36286a682c02d1a093af632780f89d77063411e81bc9d7310dc24d4eb7864a344275ac323078a0e9a759c51b1ce931ee0cd8c7a9d5308f414686989a0b0294682805a867f0464754403d807a0dec27a833e9d6313ac1d985688b27064c0e945918b2202842c9451789b237b42be851698ab08cc05b85ad18a93abe0c681bd035e19dc33e4ead8096020a1cdc0450736019a03ec13f00f9111e21884469b0700d46c142c98592088203ec21500f93aae0b680f49d5302b402d4ea7827e029c03f465d8c8e19726c1c13f1b0535ee01a80a71af53a96246848b086b10d422a471585261c52040c2150101194e25886f70ca5187630e84149d4706340de4ea18afa145274fc6eb0d4a0a1a74ec1910e4d3a6e0d482871c9213f266fc23719bd3a6630d82589d2f137c2844e959c0201fa6bdc13f1af53a4e0c68e7c9c6705947194e91835213f26bdc07f1af6037a747c03300ba0cfc36086229d1b136427b4e8b8c16104a5d1c0db08992b6e0878ada95d7041c5754b5f96be0464086811316c12d7e5d18b7502222d7a5d1c109022e2e8a744c1c30c9e03ea743c10d17bd3a162f285f49d07) (q (ReplayFast.packedGroup 6 0xf0c2ad84131afe1bd436e446996661444118867b0e6e18e41f383e516722cd420c8b2118c22cb438a8b1d08d611a4632467b8002002c33d441987fa146c59b87370832028a291c06f07c618e2234c36306ce1cdc291851108d20a2c80f8cc10c42017c0158101019a3e9a20cc51b166e14a459282310a22093c2c78b2700da064466f87270d0a1b7c20c8c5b16660f8c24a8b3088330ff41bc83670986131c2688b330b5a0f8c20c8b3107863bf26b1c16b163a34be2358ff088d3040c23480cb1b51312e14c80fe8fc3064411f839503ca2c8c10781bf1a7e14441458361166215743f08b331896009407f47e18b4e1f82676c7370b3e16845998d9116512cfe22b846b166a10a41f685fb02de34ba45bcddd058921661c48eb290af2cfc726480588c611742e447e1816e33b2174c7c705d220122c9c59303e11f1e3f087ee8f8b21bc417446d88da17223d6c7ad0f8a216406d88568f8b035c06c88b68f5b1f1c3d680dd0f892e766b18b9d07922cca6b1c3cb078a2cc25dec0b11ac62d7a075c04f01d52d7e1e28fe6912708fc31c48699a3a01723f1c23b1bfd1ef63de889301b621a23f0c7e10fc521be7748f1f10dd2b9e067812c95bb0b6c56dc2df01cd1c3e5af870f15b62b740858ae691bf0064013835e8f4f237c142475d839a07ba39cc43101b2112230ac0530c291cde5de8605177a17f43d342b7856e1cdc15b82bb0eb90ade15b82b90e7139de5c78b7f170e2e1405b8df8977b40b404f8021003a005400f8f511cee11e41bb4b7d842608445be4b73886618623a6c74d16d12d0e5a18bbd027a2dca6aecd5d042d32de65b83491f6d40b63d185ff0f55393e59184f5165d1e562ff879498b3027c04e807700ea393a3cdc13b02fd1dde2668c588eb31d643cd81f30eed40ae1b08da707b540a6013802504f51f9e03a80771af91f363e687e701ba1eba813c5fd12a53df62fe8852927f3df449f85371281409605d816d01ed408e24b84bea02316dc1404a4f8bfe293a455c3d120211f7e3ed85ff0fbd22a645488aaa0430f546e04fc18c5e01fa7cdc0b11f81225e44b80db10d920c64188f9b1089026e05b809a855317a415442c784da07cc163449588be3192197c32f092a0f027b5c0c70051399e1528fa31cce040279ac4011e6932c629c8f6a977f02ec0af8cb085870bdc13782c2967f408459f813d177d344e10a80a919ea1a5c6895021827e2cfa80fc23d038127f62df89fca00b029402f4bc187e20dd25a3c1cd03d52d065a0813d02722d1a5a0cb41027e2f025b6c1db20092d165b6813b16ed2cfe5a28139167d1e4e3c9875b03521da280ec02301c540262fe9008a03717f430288b2a03302fc07b50178bfe1efa80ac0bf024d08062c782010ad5404e0d08202a00705c4801846f08f63ada808c3ef0849403e1c28eb6a01b00b402e4f3387de3cca805c8550bfe21427ffc0171ffd40263028852a00f0abc3ed4adb822a05c45af8adb0e1d401614c831ea0073b2426a409b846a026a6fcc18f041e37e2800cb2916461a1c5934fff804a0d727fec7c10c0a1efa7fdc107021e2caa7fcc06d045e083c6524ff7845e097a7fac6c50c6d3fce2ab8ce69fe303240804fef808203a27f6c3f706520dda2a3c5131cf61a14386854686630cc424f849b0a160c9c7a14fe189be3f822c5c3ed0b153fae1da849e9d07036c7414fe984d60abc7204fe787c6104a7f2c0d908990cc62e1849b093e0cc47a14fe38b6a116a7f0c54d0a110ee61dc8498915317fc4544d49816e3522690c0531a413f7e2908d9e951b00bc05e8139015a049c546805c9fbb0f1401e4fdb852234fa7ecc0750496028a7ebc0bd02ba049a0d1c2070406068c2b44fd58aaa37427e9c1b30a11390e72187629fa302bc02f4fcf8aae3a127e6c62700b93a1e5d88e8716153f2e21784589f9317142de82a48c2b185402f45178baa145a03ec03500f937de11a8df69f87041c7e14037815200da7e3c38d1c4d1cc6060810083ef07dc3984fc5851a3aea7e1c15f1f593f061be803300b93efe340862700b600140df4e3380d638ca7dec04f18ee03927ddc0dd18d93ee6027835a9ef7324463fcc7f18d93cd612480a2869f09d413984df06c60d3c79a8f7a9f6f01c403b83dc955b29fc55684a515391dfe3a1877f056a1da2271c5e9039a3cba1a3c4e3068e141a7c8c5c50b7a0a8a546c65b0c4529ee2e68a7a8fc30bb43f044bd897a028a537c04f01d1299e5378a671519386e70d8f90842f07cc10b4afb896e379a575cbef16b2084c605470f96be2bec5758ade8ac31c3c2b04f938d4a1ca42f84ee5868e301e21c845497d3179c7724b4d980e2fa410a8b4c825704ac7c94fb58486081a7d9c24304053ec60f982c29ae700e46b94faf832a08227d6c0bb01ed10ee22a846f0b7e171c21d8c3f03263eae08082a494f7386c53d46618472198279ccf39093d198616086609f530ff41b84f9f9f3e23ba631cc63053d3e9e2f48f7b0b913e96017805c9f470a947d0c0cd0b913e7e56981f313a130a66148c249f3b17ac7724f7b84e609d401443f387e6108a533c4ab14cd30a661485fb18313d6e2f5843f04ea17224fec5c70541245648a8f7b1eb6255248ac80513fa0ae448a4f7b856e3dea667c109199d0ba617487f6906320c441d84af10653e6e4208f99894a) (ReplayFast.packedGroup 6 0x25ce1f28d2092d700c4591478387da0f9c1f58b3516662cc41c584948e1b0fb40ef81db166e2ca459582350b4202cc18a8e6d0c36097a147c28f16551b762d0825e8d771cdc0518dfd045a09441238b27164a2ca403681911ab606fc0578e7d0d0a1b7435e83811afe2ccc2ae8d9116611ade11f83e107fa0fc41fb8589166a2ccc59883810162148c25684168d13008c6254677816234822cdc3ff06ed15fe39b8547845a32b2246c22f04762ca459c83f51a650e560b5904284e300c428e840307fe367c1388b2f0ab60df47db862119ee1afc0fd8b271d822cc45ce830787c60c8c1d4427b8b3e169c59b81dd165109c6129859a84b70e5459b41f983ce2cda0d6c28f031a08f40de868119ea31a431e800901e903e607c81ad03b62ca20d6c271166e1cdc07c81ad04f62ce462e8307165a168412d81f9061e2caa12dcb37167216841198b2f07c20ff41f883f7166a2ccc59883d9173a05bc1bd806f0f0634b20fcc0f903ae2c8c1838b2d046609c459b873701463f640e48b271b6e083c0c78b1f04b61a240fc427b84a633fa0d6cb1d01f20c1c59681db16562ca4147827a81f309c459b8b25091a31741c98d5500ce3884593801b00562c8c72781911cea3cb4288846519be2c7433e8677035a083c5948b2b052203e22a2c5ad16bd123662e8b390a8e2cbc1388b37164a144c6808b231c9e123473d837906f61a14599870d09a615142f68ea48a8f09c459b859f166612c62698c44891b2c8c727854684e33f9c1ca827116723acc21ac01b00cd09c61388b2d1656079c594828d086a09ec58e4435872a07945918271165a2cac7e28cf50d2e079c594830f1bee2ccc1f886810de62cfc6c2430783be2cdc39b825101460fc459983ff1672167c1fb8b3118ba0e4c59783d91c220dec5014271872a317c21a40f981de31740f081e7165e2cdc7a08e4f01f22cb4123831b0c9a2ccc0ed837b072625ac138830681f331740f081e7166e393c59780ef05ce0e4c07c806708ae006c0ed8c65188e0a7c1ec8b9d12e503e60f08b2301f219440ed8cab1d762c9217cc37906fe0dc41928b2e84fb117c71a427b82d608cc187827b15ae02bc33f8111164a334435d861b05f60be412c825f057e08346218b2700da184c1f0857f1672094c294859884f705ac1c9903d18ba38840338b35165e2c8c00a801b04f61adc246427b8726332c67a86c301f23aec22b8b2518ca311c0ef8b3116662cdc1918fdc81f305ac02a8e6f01f2219c58f810f022202e40048003001a2c8456b903d18ba0e4c59a8e21164609ec35b86bb0cf233d475d8b2503be076c59b8b291c9e08cc0d6820f164e3f641f083f10c8202dc599427b82222b5c033801b00323884591807302d603bc173848d1652076c0f38b25053e2cdc11e8e4f1d5e09f415a82fb05f217ec15f8b39192e09ec73a8f2d087a36a2246c25704660c3c17d85fb16720ffc73a8eb30146072c0f544359bfa2c9c0f28b2303ce2ca411b818d037633640de867d19ca07ec2ad86810de6417c59c855d16620d84632854f20ae31746328c73091e115c1b0851108ca10d458e9059163e393459a816d091a131c2584c5f9fce0fdc1f883fd07c20e5482f8b39205a08fc0f28b23031a06ec02b8b3100de2cd45998257016e169c1cd8b2f1c2233640de867d0d0a33d436686df0c7a3ad42548c5ea0bf095475983ff20bb00840514d5b8e6e144c6ad8b3899b30a2c5928b2b05222c7407f801719b137ee1258b2700da091459482531672015411680a1016e0f9c2d386430c761af432d85850b1215742fd8b31166a13142478497163e37ec1608128854f2ce42d383e7016e144411680a108ae0d9c1538b1d00aa05ac0e18b2504962c9c71c86f50b1217ec82a41c382d601541498e890c7a33c467a800d03853a26004800b1d110a9e1b582a6a0b701b40c88e7ca0b3070c3278e6e9a5b169c696505796720fb482ac45f1669414e58e829916593e860658fa0a0a3063c11b81bea09f03fc58e504d84a201cc67f504b822203e268fc3e51a3d41261c58b32a08f0f9c599425d8b4e0972822c28b05322c747fd8cc2a08701b411c863ca08316540ec855b20011066048809907c60f941f38b31166a2ce403b8fed1e6a1064594503f8716319281ec4cf072640ee6fa845f1e56122a697c15f02ba34ba81cc63d206f058c0af815d166a34be58e8d2f163d40d60f28b229e3b37d428885211e3940ce1188fe6a0630c540c0502f80623eda816c1e716513f9e0ef8b249f6f02c402f4f51816e16b420b4f33841e097278fc30f1fed3a760368e9c9dd301b40378b2716620fbc6fe4e93879e3cca726c49718e51b76046851319be1a1435e8e4d0aba1b745984e4d8e6e35fc1f383ed16662cd47268191164e093469c4e4d8b42144c11881bf0d0a33d438686971bff1524304825e840f16842898231059201b4035800b164e2c7c63881bf059e09341068685040e1af42ad8584859308c43938e9303222c8c1648b269127144c33d88928dbb026436e8d9187ee168428982311bfa2c9c0c88cdf18e21a14660820f0d7a188459185850ab63bf41e78b2f1b7e335456b46dd8b42144c04c823116660fdc19486dd1b222cb46fe8b2719be1a1436f86bd1a9216141e1855b077936460b78167166a125c58f46dd86520fdc2d08c510782)))) (q (q (ReplayFast.packedGroup 6 0x312c599838b06de0dc422b851110ce193c448429587c62ce4598852903fe165213dc0c9051e2c7212dcccb19ea03ec6b28890840f0ff41fb8b3509222cc20cfcdbf166d03be14981bc8193025c05c80250192032c0668b1f00d603bc14c82071672092412a824f04a62ca45968b27164a317c160805704b6158c59a819f166239c41f48cbc84b7081c13d8b38840f03bc1038b29048609145938b2504b619f414a851119bd0a5607782071652091459280570532032458f806b012e096c14e863b18962ccc1238b2d04862c9c16080cb05a20284012837706e2119c1c68b35166e17ec28989c884b7032458f80ef040e2ca41238b2d04862c9c1608245164a064414c80a1012e02e40128ce50cb607f4094855b0aba123c1e08b30840f081c59280ef014200940e5846506ed081e62f829901de02840648b1f00d6025c0128207166a0fb414a8ad706ba1444289825b06e10d7662f8e9d164e09345968ea916550a5614c80c9163e01ac04b80ef01420a541bc8d86852b18e469088930a2200cc59b8d9f165d081e3c1805718be0a6407780c9163e01ac06680cb012e009400b86410c3632ac1038b2d052a2b5c07c8b210e3216842d38b3719ba2cca14ac29901922c7c035809701de0284012846b06ee0dbc28883790c71081e62f80a1049a081c5938b370fc20a5214cc0ef0142032458f80cd0196009400e809902d205740b38b3516422cb463080f916720a5656b86bb08d62cdc633837681df007407780a284f7032c0668da881fb0afc73840ef81fa2c9414c83ad164e06441f0827b165a015c0648b1f00d60334077809701720ff41fb83ff166a12845988b3902d212442ae86410c861c9c236865f1ace32ac36885131a7e0d7459b82db0aa624d414a8a9a8533312c14c43ad81922c7c2b28169075915961fb80c9163e01ac04b83e101fa2c9402b863f198a0ffc05c8023166211b410582bf1ce20eb2236cb3107c201ac04b80570c861b442ad8ddb06ba12441d6c3fd16690d761f08025002e0eb41d5832307862cbc1c3835c84f709ec1ff827b019a032c6d4859904f5067e2cd819f08d9158e235859a84f7007413d841b9896028c14cc3f1166509ee59c829908ca032458f806b012e059c07e8b2500ae0a7432186d10c821bd4012841b166a09ec2898b371fda0dcc7278b3107122ccc2488eb5165d09ee2fd80970b16156c13d441b804a368214ec0cb01920fb41f58b351662119c7f642998532179c2f4810484f7032458f816701fa2c9402b8097004609ea14cc5111672032458f816701fa2c9402b80cd0196025c01185c909ce09ee13d8b2703220b0414c81fd0aba2cc474e80cb0192009400e83e107da0f9c1de8b351666106c2338d10853301ac04b80b90d163394662863b02520fac2478c73166109ee10582d7040903f60648b1f0ac60a6459680cb019a0a742e480fd004a14942cd8fed06ee2ce459883f107fa2ccc59a84a104f612446a14563819a032c01181d3091b149429585c883ff00940118e030a52158c13a848c812f007411680971cde2cc204bc689012e023c05c86bd051609d42b28b2d053207fc58e8b2b0ae62ce411d8235164e2ca47128b2303b62b5c0888031196a03d22b9c0250a52166c21f904d01a5159613a857f0d120094120823916722c9c2948565091b3e742cd41ff857e1af41458689012e02e414c8b1d03fe2b5c07c8b211ff603d4325865b091a0ffc1fe8b39166a08ec7388b27059e2c7a246c22d1cd107fe35e8689053209d4012801d03fe2ccc24683f1164e0b3c82480d3087e0dba0ffc0970d7a1a2414c8b1d051602e4595811101ea31a431382d5074a08b400e81ff19fe2ce20ffc57f0d12005c0118573047608d46ed8b27165207fc6db81b912d51af61d2857f0d1208b401181d31c0636f22bfc689045a02e400e86bd1672090411d8235165a2c9c5948ed518f60b3c15f821d163e2c8c0ee81db166e028c56b857f00622ccc1c08fb70c420ff41fb8659100b2cd47388b308d7b0ffc344822d1a1d1a2600e822d01462c9411f83ff1671123624682371649067e1fd85631c610676344819d033e2012344c02706ee3fb42cd837307fa2cc459c806f0d7a2c941c8819b164e08ec0c98b23166a312c59b839315ae00c44b9816d02de2c743448b2c8d7b01bc1fe8b3506f2312c0c58057047e0e4459b859f0d6e2b5c07c8b2102c6347a35bc513047e06fc34286df0d7a1ada727c38d1a2138d6011904f0a2238d40e38b249c6b38d400f8e4f00da01bc5938b31048639be1fb80a29c9f08fc1f38c4b03161c9a71ac01f02da05ac59a8b2d07fa3b4a6fbc3e707d62ccc6668b309b6f312c02e83811af3077459b4d2f87ce090431e41f987fe0924051873703f133e639b8b36988b092467c4a039af2280c59b8c4503ce2ca41948b3100de2ccc1f180f9164202cc6978f1d2069280e6bc832916620c94597802107fa03e45908c4516660f645ce8c4b07c60dec6fa8d2f0a22280c69980a31a7a2c941168e9d164d280e5998b290b5a280a622c4cd188936461498ebd203d1c6e306871a989702c405a8c4a9aff35442144d5b87da0fa459c8b3106523aca6aacd251641224e11f88929a0306841054cd9879e1092668c38b06c125ce1c0897298bf02cc0578c4b964203e456b46dd846a1b7259fc3810162) (q (ReplayFast.packedGroup 6 0x2459b85ad18be03e459081ad030219bc3398ccb0c363fdc38c82610dba2c9c596820d1672066c61e8df1208a2c7a0d6c0f9164213240d68b348127000404982919a762c72049c0f91642057c118805700122cdc2d68c5f01260e4c14886410c36097c18a8b2a85230f8c1f28b31092a2cd2049c06f166201ac58f806d164e024c07c8b2102be08c462f839318ca0d8422b85111d12070c1458dcb165906b61c98a02801303e4590839d163a01540af81ad1666312c0f381df03ca2ca45928b2316563fec819831505223a8c3408cf5195631a4338869701ea0f0412f8009080a19020d6d02d0a5e034459c83a1073a2c7407c8b211ff61ddc59a83ed03ca2c8c0af805518be40cc0ef8b2516560a4475181ad19ea2cb4774863c8783317c81843ad81f240dc590439d800234ea1aecb290b5a317c1ff83f716722cc41ae819303362c8c7058b2686bb0fdc598806f07fa2cd41ff8b390b5a0f8462f800103a60cbc17e8ad701f22c84595870d062a2c7404d8b6d0ef50bf61c082fc865f05b40b7905285fb014c037823507c234b46908e1100560c940cc42f385a22cd462581d5164600c417983ff07ee2ce459881dd166e0e042cf805f177a18845978649064a0e1c1b9845708ca11742318b1d192605b40e98b2b0516412a179cd3303ba33e2168c3fd1d920b4422f8df5165e0ddc7f68391006600845988b371a662ca42d68bbc85a30de41c08b370a4237d214ec4030462317c02985110a4619ec59886f908d20f9c59b851b16710a3e270850c81a32cdc1ce828f01a22cda14ac051064a00a2068c0d1165509ee192885881a30fd421484251652317c26684d3166a2c840688163062a0a745928057052a144413d8255049e2cb4593828d1966410a13dc59504f6028a14ecb2918be094c28e8fd920810a5662f905b1a562c9a147cb370a362cdc1fa8db9073a10942148c4504f71f9c725847d0ab1000e56b8c5f1652091459282491672144c1218b2719be1a0437986b9048e2cb4001825b8002040407f845708d60a2c59a85fb1a4612d417e82bf091e067a001cb1d1656317c5948245164a092459c851304862c9c66f8cc10c421a046348247165a312c599808d022236446d98457000601841bc837f1d6e2cba0ffcad7015a2c8462f8b2918962ccc0ff82630c9907fe6258b330e6e32b20cfcc97163d03ee7ec8b270c52186c31086cb00a61cdc0518d3304a609445948b39165a317c2d083eb1b8e1b7417987e281a7058c71740d1871a356a067c3e101931334653409784a6095459287151659024624b84c4800b0fe48114001800a000413d8b2c8003032458e8055012200040698b25019e2c7c0b2809700d6034432086f50c76196c2908b370a522ce40e5852b0a4a1444002828b0172009400b801d004633b418582bf04ee3b9c246844302521614103855b18e6131440240d18002034c59281cb003a106a067c0cf01a21232069c0c9163a03ec0024091800a032458e8091051e2cb2048c09115ae0f84012801d0146095482b8b39188e411a048c0c9163a0b44069809101320f84000851101922c7404b80b9004a018c1bc836f08ae03dc6348fbf164a14a43c18b3881a70f8400280c9163a07fc59983e31662034c0cf41ff804a0f8405c809901922c74310864901ee115c6d141c1965a37f45934001804a07041b89049004a07041bb9055189600940e0837101922c740b683e500020e4c56b4001804a07041b8837906ee115c0648b1d012e02e40ff80f7199231a40008fcc83ff03241688b1c8383001414580c9163a008c05081d3033f2c9407dc291165500160648b1d00aa025c05c8025000a0f841fe83f707e20ffc59a8b3116662ce40b6806f1896190c67886df08ae03ec1b98379070e0e445978b370b3e2d7a07dc00507fa2cd40648b1d07c205b41f88b33189602e404b83f7166201bc67880550c861b7c32086f519560ffc59c80170a220d940338ad701f62cdc29081c1164903ee1c0859f082e12ac2c44005802e001407d806715ad03ee0ff8b29033e2ccc012800506de10fc22b837101922c7405c845f166a05b407d8c6904b604346aa425b98be14440648b1d012e3efc592848d0a52033c59c8b1f07da38ca0ffc19f16660094002836f003a096c6229056833f0094002836f20aa312c012800506e214441b7843f08ae032458e8097017205b41f28cf100d63a2458f8b25019e1232002c29d18d2189c1c98ad7000a2c9414a8b29070e0e440cf8b2e81a7032401183e707ca2ce459a8e0303fe09d4726832f01a50a5600e825b048a32b46fb8295166500161c98ad7053a31a4313865119560de404b835d000a2ca4048825a800b0de404b800500bd0d767e88005800a06f214ec37901922c74012829d165a0d74046809902da057c0b28b3516422c7c07c80cf01a22b5c1d68b2508be0ddc1e08da916662ce41c686bb166d0f0612d8b29012e00941bb85111b52070459c86850b4e1b7c20b84c709850eb61288e6886bb032458e80b901ea0e4c56b82d182222caa14ec37901922c7404b80b9004a05ac43380f508ae0ddc288839315ae04346e2838b07222c845978b33166e10640198c4b04b60a645948b250b5a34840e68770853319ec34c425b81922c7402a8097017200947348245048e090c5928b2d164e05ac036825b0c7a) (ReplayFast.packedGroup 6 0xfc407c851106e20c8404b8b31167203c404c8dfd164e15740498d45075103e604b8b3116720fc41c580f1013237f4593855d00be2c940c88093000608c40008cdf0cfa339436681fd057e10941e183ab091e048c0cf40f1812e2cc403783f10126000c02f8b250462317c0788e9d019e0702078c00300be2c941188c5f012e2cc4037800915ae014c04986430da22ce46e3869307e20e2c2888c4f06e22f045978321006611946638b1d021a03e459040cf8126000c02f8b250462317c00082610d310266596816f02c22cd462d8b20812f3344288838b00be000c59c8097165a024c592823118be319422b81c30335025e19483f10126002456b800300be2c9462f8dfd0d762c9c59b838d1c9e0d84288905b08ca125458e816d1669024e1ce8b1d07c2000c0048ad70f062ce40498b3507ca0fa45998b310716333404b8d5481273b2422f8b2f0126033c599409380122b5c01980990006017c59283e306fa3edc5988621053a3fb2046c28b000203c4827405f83322ccc0498251165a092c593822d0142000c0048ad700be3f7c597803306fa067202fc08d0126094c59c800303322ccc1288b2d04962c9c1168c5f00122b5c59b838100be072c591836101f5023604982531672000c0cc8b330b4e0f9c1258b2700da0944596822d013a317c0048ad700020de402f8b2303260e4459b808d166a0b44288836703a2040c58e816b1bf502360048ad700a600040b789730df200ac36a808c8333024c00181bf04a62ce40cc824b164e0944596800915ae317c1c68385166e2cbc6df86290c363c7c59541998b420e3459b405f80da014c018820f031e017c310862919ee186c0fd8d030332096417585790df106fe049824b164e094c59c800318be002456b81bf166e16840e38b231b5a06642ad855d0d2e2cc43128e931b7e2cba0e3c093037e2cdc07d81cb06c103ee0c9800300122b5c049822d014202740008b3101f636fc14a8b2e837f024c1258b2704a22cb41298b39000614841b08b3118be095c2ae81d916560c3c800419d98be002456b81d900be2cac5918629061e083c74c409381262ccc1f880a300421cdc59b8521071a369a07cc23509a61934186825f0aea10ac1e183a88127000c12b80f9166e1cdc051835d00122b5c59b800318be000429483fd07ee0db459c8b35166207340e3810301260bf20ccc22f1e6503e6001800915ae000429082d1166a0f9407c8b39033a08d40e9828b065e2cac1c88361166201bc309829081f3000c0048ad703b209c4591409382da2c72001c0f916662ca40498003166e078c0ee8b2b16462c940cc86211982414473d8b2716720ffc69e419980122b5c62580011a2a044414840f99652024c0018b3700122b5c06883f1071a2ce469e8429164e08ec0ee8b250322078c0df8b2b164633040188621067e134c590409380062cdc288809316660e2c7e38c4f06c20f72049c00915ae000c59b81e3164600c45958093164a144462580f907c20ff41fb83ff166a2cc459c823f07220664597832506e6119458e816d0cfd066e2328b1c8333100c1be8b9d177a0c8c7db85750c421afc1d440f980122b5c0018b3703c62c8c0188093164a2cac2888d9f165e0df47db862119823f1459682470722028c0108370812735e4001c00915ae1cdc001851103ee000c39b85131ab22ce2001c09316721cdc0048ad703322c9411f80f91a7a028c5938003048e01b466f8b2d0d0233d435c86f30336096c58e816b05261e0c14c419b80122b5c1bf8b2f1d921e0c6d58b348333066c0498b390e6e34cc1f082450e6e0004656836906da0d9459981f9005606640e78e3483f3002456b82450e6e32b459983810b3e312c7db86290c561c2c36f8549082e17b4263848a83371cdc0048ad7033607de5928245195a0bcc599419b81262ce439b800901f234f40518b270006337c660862100122b5c17c800915ae017c0198b2f064a0e1c1b840f9847e1cdc0048ad7014203e465683fd07ee2ccc59a8b310b3e0e0429186b702d205bc0c88b1f165a2c9c1678e25031a2c8a07cc00903fd024e39b8d58811b00a41928329165e2cc41bd8b5e8013002459b873701f22c840498b2903c2076c5918b2b164a066c047808d18962ccc6228b390a2639ec34086b907e232b41c7824708522cb4146831105f617ec2668b348337024c59481db164a066c11f81f68337024c594819b03ef07e459c419b80122cdc39b80931652066c05183e103b62c9402b81e1164603e459085131cf633d481c806f07ee2cc20cdc0931652076c5928009166e03e4590822d0492091c1218b39165a2c9c28981610f063a72049c009166e1cdc07c8b2118be024c59983f1071e028c116819b167207dc0eb8b251656015c2898315075a280c36e8b350d2e186c1f68cf51b9219020fbc009166e066c59c85a10e6e024c59983f1014608b462f825701f22c8459181f7164a3f6412881cb16560c7c593822b062a0eb4036820f1b5a1d546518583118907de0048b370b4208b462f80f91642144c0c681bf18e233d41078697164e1c641268b2c8337002459b873701262ccc1f880a318be095c07c8b210002094c1278255164a2c9c596831303362c8c8008df903ee098614581ad8526413a0cdc09319aa2cca049c0f91642024c5928b2b062a0e7458e815f1ff6))) (q (ReplayFast.packedGroup 6 0x129450745fb80823daa2efc1c10f7e03743ed45cd916a17fc45845c1950217fc542459596fa00022c4cacd15aa14c4561458791c623ac29888dc85f300bc056811300b50bce17c82f283970cec78181ca8b070f6c75683d6877f070c1df458187f60eea276c4ed0349112e18a844a8aff3e4c636457990de1f1444c80d7125d15ce00e80e28acf163c6de405180a214146ab41bf837e209406e87d48463159c11887ce8acf035c06c89048ac70b742b18e148acb159444b80d901ae24b22b2c82d0f8203743ee41ad835a21422b1c47705ba27b22aec47713d915265738c83025914ae19c80f0847b154c7e942318462220c06d87b08463037406b87f2831b08f411c8bf481df08c40c68d1301dd14a62268e3f058d14962308db51bcd148e2e085c71a01148644588ac8a3b04b424f4459886612bc22c45158ba617344c244e98bb2177c4d044c594ce2a8a1e0c15d078109660ae825881df08f407744c387ce352225ec38b1c4d12d61e2830689670e04817427d87fa09f2100c4e90401125e2708f3a891b0294806446d805a4012235c1391fad11762f6845c88d3054c042446784ea3e8a15bc2b70efd11762e68e1a887f0c946034421941228542558a108837194c7d6441998ca3adc1ed44058ad2354c2b743ed809a323a1e0c0a70f350ede0b29018875b0fbc66c43a1849e159c6e6439d8b7e3b0a1c7c5bd0b8a07f21c6c42106920f5a1b4c3151dc50d7663283d684a31554128433f839a0a7a198c94d0bfe253a197cc79066a1b9c3638382865b321c22d43159c7a1b9a189c4d90a6a1452188c0dd02810c3e27c8e49058d0bf6550812111650bee6068b5b0422304a17cc2f91592160456742f98aee15f456242f3959a2b542ba8ad285db2f8c5da810d161d0bae25e83b701450ba62b78569049e1662125c45304950b46814832c859f05dc079811a8593013c2298c7701d10b1e136828485873c5c76742a78aa63a1214ecbdb17560434581429980720cf47fa807e852b06a437e869d1e4e13e2149c1a90dfa1a7480884f885230234296428d8a7e14f451742719eae281419b8a3284c317b449e425b82be05fa12cc1131519094e06b80db110d09461a4850e8497013c77a835e848701e41088b4c847f0cb41b7422b8a9e3a1210cc7bd0432036406e87d8843320a406b8928840f0fa4703412f818604ba042c0470109046e06b82ad02363d2c3b141ff9a822a3a0fec32d06e507ee5338ab2801b003451381fb0a8214ec55a41fb944e2afc2788a271ee107e601382030412093c75841f79bae142a0e7ca9715222a4a0e5c33b09ed071e60d8c0b05822f320e1c0250036038a0e0c1c101b2036c43541c1912a035c49541bf837a223c06b8924837b036406d8864835b22c406b8950833f10841ef4117833e2d945d7811715d9067e0cf8ae302222e3a0cfc10b02122c220cec4a51505066e53184ab151106665458f4f1541064e7438193174a044457e41938232043c57741918b7e171c151416785be0b4c096412388be03ee1fe84c281f309b40d482c703e6086409e828481e3037473f844c819f3744198409783e60b0a049c3b50add02362e285bd054102060d98fe080c71f1c17482f105ee1fc2003c3e501560f1c24881270cc633143688633074e001c03f405f816a3672006ca1b1c3e287c515400b8b2216641fd856e80130ec46de4003899e0012000c0010016000c1fe8b3502da0a42001c00b012e2ccc02f8b250006002456b839d163a05ac0b2816d02be2cb458f8b35164237f40398c61164e2ce42d3800d011a185c040400d80be2c94005839d163a05ac5968dfd164e00343108cc11fb62caa006c00d012e2ccc0048ad70006317c04c8063165e0de468b400d8016119458e816d20a9002e04b8b330126000c02f8b250462002456b8c5f000203c4593800d165e00cc1be80991a421884037800b19822cc40de83f7051637f40d68b2c801b03c45938075012e2ccc049800300be2c94118800915ae317c0298325001a18f40378b3107ee37f40518b2d049e2ce40678511054e19ec068c37918c9033e0378b3107ee017c5928d9f0f2e144c59b400d81e22c9c03a80971666000c068800d06e237f4051836f165a093c153400d81a233d4049800300be2c9462f83f7166201bc00683730a22033c1648b2c801b002456b80530006317c049805f164a08c41fb8b3100de18ec32d83fd166a38bc349809716660ffc59c85a704be0c3405080f1164e115c07c8b2d061233bc14582bf059e06f458f800d040e04a207cc00300be2c941188c5f00122b5c029809307ee2cc403786430dee0ff459a8e2f0d26025c59983ff1672169c12f830d0bf61c642598b21098e0622078c0971666024c001805f164a08c40048ad718be014c03681911d3a38e431e85110d1a1bd43128099165e0c9406883611cea0dc45988b39014215742d3809b03fa161c18682ed1ace2cb2068c00915ae025c599862501320e1c597409980660df47db40978126000c02f8b250462002456b8c5f00a60fc404b80d10e6e028c1278b2700da026431e8e9d0c4a14446df8c4f165d026604b83f101a21cdc0518255165a05bc0b38b351ac62c7a04bc3f100122b5c001805f164a317c1c580f1013237f459380f90a22313c5978033012e1b3c3128cf500b6023469f40978716) (q (ReplayFast.packedGroup 6 0x3ef2492c491162d207640e8af0920b0d8473a8dda9107220c42348439026201c205880c903b2eec1be8bb8880f101c4218409103915ae632856a91f718142fe88530566267a471c88b13391e5e3cb8970880f101c20688208d773cac244457198ca3cb42b8456b9c5215c2005c00b0ad51ae635c86ba843b087479b442987e210a23cbc5ff12d910863cb84210c26286246ec5ff0c162862462c01b06e522662ff8a428e3b1c7444c838106f62c1a44ccb0d06fa30823f2c7e5142d06763058a70833306740cc489794da1804541489390a6180442148918c162632445c5ff1341221e2ff8970910717fc42448398bfe20e2437c5ff12f920be2ff882e90cf17fc4cb486181b21fee19c8f03190906665368ab1095e06620cecf4f033a06623f2c60114591ece19c8ef11dc51c766138b0906fe307a38ccf030d19169e5da8baf0b4e2eb2197c409065d1af626f854d0a0d177e3e88fe084a71ecc12987fa8383177c0e0882a8d0b1c6438e88608ba309140e94249848a0922274c5d109d111662eb84588cff19fc5534439855a391a166c2cd0d090d1621c83448487095c121405f82c6017a003c169000d0d3e2a8834e8a3b176c35e43f98a9a1f921dec51d077a03b41fc433786720cdc40c485987ea10920f5cfb503d520b60d9826503e1164e2f682df1c29089611280868103020416d8e1281033b74130808108f61814040826108ea0a34299c5fd133e29745418fe910a513ce27985331581150e13589588a77164c0f7419b8336129c53544b9835201ec5a441b581ba3c1a040ce190a76150c2798e19036a020425c43578e4e3d020dace1305a606d217ec6ed08b506d616f82db036a150c130882d051a17b42fe8edb133e22cc4768a4100f6214c640811f06ae0bf44e7482d8a5e06d425c87e589be0aa225cc5430a82341a24fc6070bfa2ac21dfc90105721fb21abc4371d72127c25c83be836b1f8c1ab87e5036a14bc74b40e5809e0392414c0e7000120162ef8f068fcb386440281a706ae137c2f6852f0a863b6c2fe88290fca214a414c3330a0d201670c83570a8614bc7a08333051a17b476d85fd0bde267c1358f0701b6214a3f9c26d0f551fc619a8a388fab180c4f843578bfa0d5a3e7c33514750d5e1ab8a210a862b021abc53d0a8228b21a3c08d0d8d0aa61a88506851b1814146852f0552365c3ea834b0f9e0a3429782a90e6e365c3ea834709ca0d5c27942a98faa0aa42f6836b88f624f2154c7cf09e61f54146852f09be0dac154834709c51f562f687dd0c0a1f52154c52f039a1cdc1a782a88fcb0ae474f47d58faa1f8e2f68ef88fab3df43ea85ed0bfa2a0c70a82b91d020b4c4e747e183e604845e347dd9db61f5e16d8e148fab1814130828d06d613cc29d85fd08ea28b23e7c53b1c2d0dae26f836b1eb61f3a3e8c1b7036200a23e7c7370a5e3f8427281b700510aa626f85e90a5a0d94154452186020a7a154c5e91a521b1c154435789be0d5c29047c7863a13523e2c4e11eb50fe675c83f90a39068e0d1856c8a3b10dc151c51d0186127a0e8c5e905420a8c0e88e6a8f8310dc2e447bf80821152290cc3f1f4d0d9e1928f2c85772ebc0868b08851b1ef4299853d09e617b415d87bd0a820d9c14642bb8f7a14f429982bb09e717f456542bb9c260aec2f682db1db50aee3de853d057617f454142bb8f7a15042f6828d1c261ef413082bb08f613ca099c0c3026513ce15c876b0a7a17f452e8e81139d0aee3de853d1c261dac15d82610bde1fd47c084f308f620aa279c26d085e3eec27980f085771ef429e8e130a420aec16f82db10d5148616f889c8577384c3b587bd0a7a098416f85210f7e221413682bb08f6225215dc2b91c810a4614888030572244a148c2bb1ac109262f4824704920a423dec6051a0d1dae17f876a8f63119c7d547ab885e03743d347a3820e2efa3cdd00302811e5e21084a7095e282a146c5fd05191e0e70c8f66851b28841468a2c8b1f16342c780a2877f0efc7a1457f81ae15fa3bfcbb50b462eba3bdc1c31dfd1dc6088810b15c91d563aa8771078e0f145a84771983a0f2c5a9475596aa308c1e48c1e8e9b019c0f6472799a607b238ecf110e33037406c87d08e2b0cec403470d87ca1042381c1a901ba322c37386eb0dfe1a9414282870b6e3c3a37ec2b9055e1f9237bc60b13451bce61b8c3309222f4a36ec3570fae115236ac08b1cc6012414746cb876a024c2b684e71ad10ee622183b9005105e60bc880c8d8f3e8408046bd89ba32c235dcaf102322e9a35cc111021e2bfa1b4c33909b20da225bc4b71cc91ade29884d91c7913de26c84f71bd238b234ccf0309f91a5e19c871c8d230d2c24b468d89b214c427b40f98df61c0c35886910d4a03e2345c43718811a262b4856f049e404a342c24d0a451a06137826d11f5142e2de850a8cff17f455440b7816e1d3233ec3d71b7519ee4e6853f134d02de5a1813f02722cf204dc3e7013502a60548b55016e2d3a054c0a90156303a339c07b0001083e1078b488cbf19442ff86539caa1e8a328ce550f55193e5ef8b5702762f2a326c577148514562e885148c8730fc22a4641958617fc55f46398bfa1814520444388861104014456789c2159c17440eb9d7e03ac2864545816e0dec2a2463387462e4a30bca0114620ce451b4613894e) (ReplayFast.packedGroup 6 0xa5c0ce844b127a3cac23985e507723a142978fcf061a14dc2a084f10516061c0cd81e71fe6077c0f284210aba3f2403e81c30bf501f626084550666066403e82bd022a042c5d242bd96ce043c5bc407d88560af442186af182a2fcc5ae8b9f17ca18bc03e419b89e214dc1868fcf08e60b4c09885831e561794742842103360d8e0e18372833714dc2a0828b033613bc22a429788960b7c1b141fd852e07f21b1c93d1e5611cc7e7853704ff0d8c1b9419b89821c3c15e883112761ab4324874504fe066a277c1d90ab90c4e742831305be061a210c10109de1b1a189c31f03ba09e20cec44b05a61c020cdcbd917862c046548ba8833310840cd8199062617fc0ce47018e0224f4382844a8feb27042ff89c28fe71fd42ff87f68e0b1c147e785e508e60ee479587cf85ba1bea2c1c4c108563ffc16481010e1e210c4188be517aa2e7c68d8b188aff160c2bf47059d0a1c140ee8187063d1c1623982788e030b7c22546fb98fa0e3a364c5ff12590d8e0e18344869b15441b185e90772073429b834d187e00a40dc863903da0e6422a45ef8e1e402a2e1c9511ed20c3a13ccf9704f1160e2e18fc91fe2263207cc8ef15a622d44aa80f913a113b603385ee883b0ec420e8582834304040d080a2811b0b4c131831703ba023410141a186023c520cbc273038a065c0d084ec8b47204c41b882b109e1f3c425455d8bca0e0e2e185c70f610c4e74687010d921bec38285db0706168c189444b9c2a157470a85e50a6e209c4f684810bea08ac2978f8b0fe6112c2ff886b12360da4499486b856a036c4ea89df067210bc346cef30d19112e26c8edf056a036c4e989dd067210bc22547f39f161fcc2ff89f5056a251a413ce1513da11f44eb47f3909a252c15a89f68f9f176c29a8c851bd23c6a1a6c551039a17a400b8065069a3eac0f685c71e4518e613a80c10c711ebe4fc895081f306a407c476d92a214c44a4475d89b20c3a20cc8e114f2289420c894684e309c430589fe8e8f23240d4891a883306a43d943dd98ca10641ee474596de330c5b347278aa21d72381c4371319127e2fe849e8c73073478945ef839207a22c9c7b313521fcc44645418a6e1f0221fc5790bfe0702144c289087d14ce39381ed0f7e1d3224fc74505721db21a3c1cd0bd20d1a1dcc02304e607147d5412b82560ee20b4c169174205b45e5416982ca05a45d842b387fa3b12157c2df1c2614dc16e82af146a14f424f42af946a15043e78a350a7a17f445982af12a623b4550870314b90abe040853d055e37842998952855f14dc157863881f303e43a342af856617bc2f6893d055e164c159853d0972069c2f685fd133e3c6435186e91e0222e477c4593856614f42c942b38566384a2e9c04d1ad6038a2a1c26d0a850abe2fe82af0a7a22ca157c827055e209c25c81a70f5e09ac2e98f9305011ebe302887e855f0abc15c87ae904f1814435481f89ce3e9a25cc4b91c25203e26c8e2c89730b6c25c87c19dba0ae48044589903e209c19a880e866f0cdc2c444b989721f021a3c347067d12e616e82db01123b742fe86050c72325425c88b2917315043e747c186ae1ef2159c6050a6e0b7415945938a6e409a159c2b31efe409c79f82b30d3a0a4c45c43bf8a6e3b72159c3bf0566401c1df44e988ae13a20e8c27503a10da629f83688773396c1dc45678142159a118c1370461111e2d98e8d158d099e11a8f78837f18140e041bd889a111c0de81bf0f6d09160f6824504cd0d5e70982df04c20d5c23d8a2a8aff10dc51987c086af0b7c2c9857f0a9a07341ab457f8bda24f42bf8a2b8a6e28ac80485ed0c0a1f7477c81c1057228f2536c54d168d15fe29b8a2b08de117416986050bfa214c4598953139e0ae42bf4a6b9f2a09e2533c5ed0c0a3b6c77c81c11479298e16e8e128b27164c51b4a3d8b623bb42f843bd83860ef251bca2b146b14dc3028f7f0bda17f476d88b3133e0abc2f887250d3a10e48044a3395ce2632518c3f50b0522e645c885b117e3b843e44a2f8a3631446ed4a2b8a5e3744040441b82da106a513c08b002e04b250fc07b147d089602482249437235403d8a3494330ed46f24a178a5e365c04045a18b42085a508cfcf09090a8e1518f4301da126a505c5d70baa29ca504c1c50392080a4b9c973147d280e5a08b450001280623d800c9087101c42147cf88f638622b5c17502810ebe3e78a2085d30ebc1da82e88ad30d846268568871f0e3c2b5464d8c9a28f23ebca8510aa03cc4d047159baa20c22c4c8090e2a203a29bc5890a6d15d67b685ff0c1a275229bc5370fae11dc2ba82db05c606144d3496b88ee0dd22bac2db12d50c26050830889d706640cd85750bfe2ab21d9c4eb03f20eca4b5cf2b1c29066e0cd896a8fab17fc3ea45d183e217440f649f18eb607cc3bc45898a6e12043eb44f389e616224e4c60b10a5269e5e089a39bea13520bcc1790ff1263e1b88e7506c202840d1453785b627b2279c4f30a6e14f455c42038406002a2b7cfcf12790ece1d9856e931b3ce424d49738676296a4b8c99f0c02263a35cc6b9161a2f840868bb28337066c54c84a514f925ae0cd8aaa898b11fc49e41fb94ce07ec26284a515091fbe3f785ff0fd9253e239893c929b178c2fa47f18fe2294a37bc6f7134924d6795893c925b182c4e1492988a6))))) (q (q (q (ReplayFast.packedGroup 6 0x9e2046cb89170a2dac1608e7680fb27c43ce40218a6e0084046807d054e0ada010c021011a01f479887e7013e02742cb40218a6e023403982d300fa0b74153802103422bec16f87e7093e01d4039832e86630a9c49e4021811a027c010837680fb023403e87950f21023629b808c865f0bcc2c88c9b0b9a067456887e11ec90ba60df8564834b1804459408d834a023416e82a705230a442ff891485230a443d741a5834a0b74046c7c10119064618c8190851f04040c88454839713840e5828e835b37cc7f6837306561262046c08d035a0a9c70a42179fda2f047ba83d6835b02340d2c07d0faa085a046c1a1011a06b423a82df08ee0a14237856501ce0ba416985cd096e0cbc00086d5144e0bcc2c88f65034a2dc2197cc9b00f60c3e44c8a3e85d30b7c142846f01ce11dc2b282d3096e00a4179859102622dc47b285cd034b04840ce402985a60b7c27087c5083a28241d980290fa209cc0d28dfd18c506b60d0808d08ee06b214bc54b05d10a26071873100460a5a046c1a1011a0a2415ec47b057a0b7c17ecfcf0aca039c17482fd11de22d4521807b0112000217ec2e91f9e29ec17e82d30bfe2a0442889511592296c4e6830f159d0bf67e7856501ce1b540008c9b0bfe287c2e642e99fda0e32144c08d1f9e01f455f8fcf00fa17fc14441ad80fa1902046c08d054e122416f808d054e3b6c046827f01120a1415381ad11de215445a8a4301ae0ba20d6c27f01120a9c14285ff11d622c40d68a3f05d301ec1b1800084ff0a1413f408d80fa0234134c9410bfe2512046c2e900fa0234134807d1d0a3cac29788db065e0b7c3dd82fc865f288453b8ac114aa0cbc51d42fd941617fc50e8a75108e294c45687f1147210bc6f586e50dc2043c17e408d85be01f417481a104d201f479582d3011a0cc453b8a55115e271c4248ab9157a10bc4fd8e5c8663282c2ff8a75108e294c55a89c515760c3e6f5842f09ba27ba174c1a100fa11f44a18269957e17fc13442c5892e3f543e283430fa10af62f4834f039a137c3d8429794121484101429589c2002a144c2691289012602480828343068449e4029876600a43e88355051d0a1679883ff1a9a09c60e684df0bd215342338a6d0fa20c94283426990920ae45614217928a212415a89f283973cf410141a180fa0a9c55241979e0a13f208cc339062902de30089c880fb1504278853700fa005400e81190e861da415b82d30ef20b7c3a880e301ae0b74038801500ea007c03987930eb606e405b8b7b16d21654160831b1701046603e809f00423cac7e7837080fb112c16f844b05ba01f207cc121058901f608c844b0a6e150403e82d31db6065c76d8c9b03522b4407c819d058e07cc350869b0d1e1c4435882171e9a35d42d585f715a906760ce89d081f33b6c64d81a915a2136c07c830f033b17fc4e6407d823214dc2a08edb00fa065e0d685ff10aa035c45a407d8a6e112c03e81191db6150464d81a11df2065c2f481cd0ed6139c0ce85510a5a16341c98d4d0e4d06760d4878306723c1474885290cf5065e29b8541033a0b4c77c8edb193606a4278819709e617fc4e68ac9058e09b426c85d50d4a16ec21784751501067629b85410339068629b8edb193606a4278846f034217a40e684e7069a399c2e38269050a1a8437f81cb0a5e14cc1448f2e839717a40e684e71cce171c233846f077213c41a6876b0a6e13f4199845503860fb42fd81e91f6615c20d0c47b0a6e0676278800d05a6065e76d8c9b0352065c2ff89cd159213642e1419793a21d74566411988960b7c22582dd00fa112c23e8537022b10fc23e8e850a5e11dc7e78f2b0a6e065c1698119022a0cc43fd819b8336246a08ac119022a06740d08593141e1fec53f41a18bfe168c20c84d9061e22144e58861134906760d483310ff61d1c0cdc5ff1231045608a88c911d2394c46b41158bfe168c42d88c710c2239a046c5e508ee0ee47428f2b011a04520cbc5e508ee0ee47428f2b011a14dc79584771d0a14bc23e82d3023213c408a8197033606840ce833b0d31068614a8707034216d42db87a683430c3c0e589ab1362203c4d6419b9e563a1429781970a6e06a40ce81cb09ae066a0cec91d0bfe24820cbc1970396136447085ff11c9066e16985e507723cac5048203060209e20cbc8cb0bfe233208cc8d31db206a414a870702320c3c26c8a570bfe296208cc9b3136a203c4dc411588ee17941dc8fcf0a6e10740d08017014606e4276410b839a14dc31c8e051fde07b203ec44b05be112c03e810b05ba24d449e85371f9e3a14169852f087e24ec5578115089a1b9c37f84470b663a4430088d8822b066c19c84db09b2288a085c44b05be24f422582d309e2112c085819d1e5610f42f58197052e01f47e783591d0a14dc0738115087e10ac5cc8843030e2ddc138810f023222a45b18ae11b6a3fcc5014297887a0b4c7f58dd905d20b742928f911be21b2a0cec93d00fa042c2258fcf030e0b4c16e819d09e20d6429b80e7026204540448a03115209c4300857884e310ac5bb8b990992210c5cd810f08c22d8a0cec2d31f9e3cac1d9898e833724ec55783390dee0c3c3a381a91f1906661d88a31034504561388aae821701f4508848680fb112c278893d1e561794239819d05a601f421b870305be152203ec44b05be) (q (ReplayFast.packedGroup 6 0x6ee516826d0fca06ec23b896d141a0ab417b8e450d523a0c0e241ab8d3a1b8c0d541bb8376071623e8a04837706ec0dfc537123106ee409802104da11dc7208a0c8363154c2fa41ab850616e479041a183e615846364193802a019a0c8c0bb1d5505be6be85671c4505a606e8121058e1bc42494167835213ea099c1310dae3ad2098c3e3078a1c7a06ac6bf1d6902be50e85ff1441015e1fa8598809b27b400bc021002e0134169805706f21554198847b05ba0af414680d505be039c05740d58042300c14581ef03da2c347128c0b1a7e3304310846d16b2033e16f872e80cb3ebc0f54057802e0a9c244801700ca0d5c7108021009a0194146801700ae0a141ab80cf036e07bc16f80d506c610ea06ad003063a2f82067c45d051a0a9c01081a7036e141421d80d50be21c9434e82870fb9015e02b801680cb005c026809d054e122403280cf1c4214ca067c04d013a0d0c032c017009a0a9c16e80cf03de07b40db828505be020c2e6836300c9033e00b804d054e0b74169809d0a9a0b7c13f85cd019e06c40db85010a0a190c0768289038608240b440cf8a9a0b7c04482a7013a0b4c0f4826300ca033c7da8132819f138410186dd203901960108317063a0a7c7f88856809b005c0e281cd0262077c0eb816700ca0d5c026816f05be0b7417e404d84a20d5c6e882a7004211ec1a58c3f0c8607dc02680c3019d059e0ef81d71ba2076c0e68ce705ba31ec6e882dd05a60a9c01083570b220bcc60682fb19323e7a098c017026206440b38adc83230b7c0e68363026104ce1de8133065d05a6151832e8263005c01081310aaa20b40b48191051a2e4c16f8021054e1554146848703921eb414b835703aa0b4c7118f0d1cbd064615e816f854e121a0b4c0170262059e153836a8263005c1538489039a005c772837280af0a9c245401782ce2b6c00b839300ad02be0df863280af005c0b38057015e0c5c00b8057072207ba057cfcf061a0b7c14f8ff1015e04c4174802105162e0c5c48b6b0d062e12098c2dd05a63ecc011827318c502be16e8131053d015e0b38057002e2b740e480af03b6107c16f81d703be3f3c01082dd02d2338416985650002310c5c38b8f1726090c2d688ea815f072405782ff1f9e00840b7828d05be06fc1c88b9282df34dc0b7831b0bdd05be20f82df0aca2e3c2b28b8707222e4c2d6900b12a227345408e8114b502be0578169851a0b7c0108a66815f0b7416f81c91f9e00842b28adf015e07740ea8b9316fe00c42638379083e35345c783e1016212cc73c862b07861b7c04484170002167c1e38b9507f62e32057c05300422e2416e81c9098e0de4186831f170e107c05182d3099e02bc5c783e118862e445c2816f00da3fe462a8b7f03b22e4a0b3c05708f6005a08acc1117de1a1c605409d8b7e0e0a026c591098207ec02640578ade005a026c2f3185900ae010828b1836302c5c986611799005e02b81cd009a00ac0f38067002e006c0808fc909c500ae0268057039a00ac04e839d09120d0c7b9409d8202005c033404d822a015c04e802b062e01320b0d01b0b99013616e85e90772073401082df03d206e47668017009a04040b3870f10ae3ff204ec3190229015e08a82ff013a00ac010828b02d20b7402b8ce702c207840f3800d00ce2f845ac8019002e010463e810117262bac38b8bb282c305840c8405782c20bfc010828b032635342ac800d07c2300c0f68b0d17c2015c71280ad181601b469f823719ea18f40af815d17663fc45e641938ab207ba0b0c2dd05fe0c340108d371886064c67381db03be075c0068b5917c2302c0b08c1117662fbc117805502be1caa0c9c2ff1a6e131c0108193061a07740ea800d17c22c345d986b917de02b4018815f1a61064e17f82dd188634dc0e280210ab200340f886b91d9a397c3e54169822a00ac18d8169032315647b94169822a0a6c0fe413183d204040118017037104560158115068e0c7c169848905ba00842ac800d17c205840988e2103b627f429941318042306c131830d051604c414f81ed18063fc41108bcd0d06302a0b0c3e106e904c60b08bc1026104560158489013a133c2698169068e04520b4cceb00ce317400b828e822b0c7408a4131961a309c62181d518162fbc0368239006219dc7ba871c822b0b7416f802b061a008416980498ab2003460d8c111ee607c46158c27161a08cc0578c43009205bc1f280531816397c0368ca4813b122c015c2dd1e5600ac046c8c500cd00ae01582df02621794795842108fa039c04e831901190276387811511050236742809d05a6179409882dd00563cac16f847d1d0a29ac1dc82090b22039c1868021051606ec0ec81dd063e133c26984210322152404687bb03821eb42bc821902d2145c2d38c29161e2f3c0d580b1199d04c62f283b91e560b4c3e78130822b11f408a4169838215e42be8218826309e416e8f2b05a6310c1c7402b85be0b7415b85e506263cac1608421054a09d42c882d3090a15fc09884c11d0a0c34010833b0636079c0d08f2501c600ac0b4883109d60bb20b4c16916162f7c327819319e50cee15b855d090a3a1419d834380ce0e6c3df433b8bca3cac1dc81e9118a06e2160c2dd05a617941dc8f2b0df50ade18985e51e5607f20d0c4c10e1e20c45858bdf1796346c5c8409d83be) (ReplayFast.packedGroup 6 0xe2c01940619606001c03040e1816a001c69a86d88173370c1db404181820104101400587fa00145fe81fb097d019658180071a69010e5ff804301c201945fd8bdb016a00cc1bc80071f3618ac36f80b90186048c60084c90e19030e1e183cb010a2d2a05cc00700ca2fec09b80b8813305645a54065870e00ca021cbff0066010c1c38bfa808703840c38007026e054c04c40338066001c0218bfb19d62c0c0328bdb090a115c2148bff1f361884324846517560edc5e28147030d01960328007018603a416d81790f6903a6061803301cd030e6758b0300862fec003813708522ffc05cc1590133366c5a5406580862fec07f842917fd011e1e18d708087013c0198d19064a0d6c1e18043178a011c0728023017203140608bab00ca137c5f480c70bc2120a032c165064a001c1b0837306e23ea4626890517fa115c05083e118020edc248864b0cb61b3409483ab057e082c73040478066013c192835b1a3232dc019804f1a320c941728007008e33ac581809900a2140c60180c718d60fc41fb83ff080a2ffc16c806507023984408409999d600cc0278d19013213fc0f64099809e346419280c70a12147c2318372808f00cc02782e301d1010e019804f1a3201cc0618dd7064a0d6c021814d0bbe40aa021c04f1a3214dc075403380862ffc222845308a22fec04c8471008e0f0c07080ff000e02c40198f9b0c4618ac36086df067a0d04190832307222ff460180771fda00a427a8c0517ce1c8429383ec813304241e180988213010c5ff845317f603fc2228007101a33ac58180331f36188431186490d820cf4007832317fa319424a881708ae119460084ad01ee2eaa07fc37d01c336045814047808e010c5ff800708e2206c419840b106d011e0218bff0132115c23f837908a62fec2288445000e0e4c1c88b03180600cc7cd87370c42188c32c86c102120f2c1e28b4b17fa11a4023808518a20ca477e8fed17b604dc0a680e1091e207c5e280ff02ba049a084c00710460d0429e88208133010c5ff80071085010e1c58428800f001c5ff81d917b6004667184d305be0622003c00719b6001c0ec8bdb002231bc5c14037831a2cfa008cb0300222fec1be80b102122eac23281011fe200945e280370722300c0218da11fda166c6008bfd180a12441e28eb50dae00a2021cb0302122eac232810500222fec08080370722001c038836503a200f676981ee806f3fc45e28105013a0df46328d85141a2ff41fe8c010942124450a84ab0265004600381d917b60c946378b8302122eac23280cb070e3b240828ff1013a31947ba8ab718022f142508bfd18ce1244601828d070217d4509400780222fec0038bab03b22f6c10c8b0302122e0c0aa801117f6001c5d58219160604245c1845315b9001e232873117062d2c7f88bc5027a040405c801117f60e1c6bb8c651802001c5fe4011969602ac1e5801106f20df41bd8b031806079403381e717ce006c5fb8215006e3acc31a8c050c3608d412e401196960f2c01c83330806004401e8043013201dc5fe83d906460cf429b8445003a00543af80e901b62e0a04ccb03079600e405581af013239e431586df1d15010e0088b0316961b140fe403d80222c0c5fb8b4b03d60f2c31886cf0db21c4c01b84c3041a08445f38c0517ea06541d0824f040a2ff42ad830680232d2c65f80150036010c0208be7170608e41c98c0309ea0f2c01c8f73035e09c433c86c3007a00441a04271879602ac0ec8bdb0c621b646b98411026e131c0c3423987960e8c0f38bf7006e18dc36f84c31d663012118c655023906be1f383e5180a3cd460040118022036c0d741d983b22c0c1188bab020e36045c1423787960a62118c1d91606088634a8d3a84330e6c1cc80450e9a07847b941d982e201640ec42098a6e039a101c53701d107f6315846c8197032c69d41fb891e3ad2093c127017e2eaa0fbc3e317f900a61f3802883d7189423641e99da22f120eec27b1805076e09f8cbb1f85076614e81131a162e0a0ebcd5d19f9072e2f085e70911072634288091112035c48b41c784ee148a0dccacd0bfe2b220d1c0ad1ad906662ee85d5134104d63ed82ab1005045605384ca81c70c8c1e482071eb201fa054c45314dd01d640e807515d2144c579407587020dfc5db40498eda250a00cc019203900ae0368d928053167c209401f891e1302005c01f062e14dc0158017003e0c04169846f00921384162827105ba002c0148e230395012629b802b002e007c18080a306da00ac29b801705be11bc23b80e7004210fc23a804880570b74169801f0602027c03b80751b1a068a00fc01f0a6e005c00e81011f220cfc62c401f803e00ac232829f039239ba024c559001a2e4a00fc537003e0b743f380150372007423b82df004211bc39a80e31c962dfc25c8792805717ac16e82d30056171c2e28688805714dc16f846f01ce0b746d885eb08ee0b4c2ad830d0042377c1508135039a072462180a31afa12ec01581a3033211d402b80890092156400680a91c420452015c1cd08ee14dc01081dd08ea00345c981c7046200aa0eac0210dfa00844b782ad1029066e0cd81bb1f0a008415688868337075416d819a83ab06ec29b81d5004218344ae82ad0ff107563068908838b07cc0dfcc8d18d906ee3c18813037e06ec4d282d31ed9))) (q (ReplayFast.packedGroup 6 0x249c2478393178a0964581401180062f6c0088bff016a02e45fd80071802058c264807702fe060409b8dbb16060df4070871a80ef02e45fd80070cde19ac31280ab1f362c0c1c98c6480230e2c455400380062d2c00883ef07a203aa008c07707ee028c003807717fe02fc00883f71fda31941c88c0301222eac28880b917f62c0c7cd86290e16186c312837d0162014c116812317ee16b46ff4123835e091c69e8bf9072a2fd201ecbff160602c4029803d17f205ac0f781af1a7a410c5fa4091820a02440514115805a04545c140bf81722fec00380ab0c423e6c0088b028157192422f8109180100460018cdb1695000e001845f18020044055812317fd004600184651756117c60083f708ae00b45c18011026e04f46718bc517fe0f9407b4011801e000c0168b8301722fec01d84bd08be0f0c600807f1b860422001c02d1706000c5e2813d0022003a001d03f1fe22eac0018c0102da00b45c1805500d202e45fd803b17fe02ac1f283f718ca351c1bc8393045a327c03040b9817e02e45a54115817602f45d58ff1178902fe05f811482470fdc1c58c650212192c317812317b602b405380c516062d2c211803f1aa1048e1c583f71a4901166928bda806b029474a400f97fe02ac0168b83006a001c0228b03001e2ff47008e08801f003c05cc0b90229011610c800f97fe00b45c1803500f2001c5fd8d9b1ae62c0c3188647001e0de4022812318ca037c1ec84450066101a007cbff17f6001c6cd8b03005a2e0c0078445072601140198484824700b45c180bb017a07a45d5400f9ae618c432380ab006a08dc00780de808b02ac0168b83006a001c1c9845f08ca30045d581090176192c31786451ae601fc06f8bfb078611140228d6e822b0e1c6324109805a2e0c003845708ca40945d540e589a603945ed40bf80ee0f4c6e0804b070e0d8424a8c511dfa04ac10082ea81730e1c22b802d1706001c05c849508ca30045d5816d1f5a31a4313848d017d02e61bc849506f230040848cd3017104261bc83f718ca0424628848f022a0eb45ff411588ae00b45c1800707ca11945d5841b081e132407b8bdb169605246e0410986f2319422b83f7079e0f4c5ff8b4b01560f9407b80ff88ca2eaa07bc069005a2e0c00380bb02da33241168d4681732c0c07b837918ca115c0168b83005e001c5e280ff07860f3c1e98bff08ca2d2c0558bab027a02e403f40ff98ca379c62840f786f21252075c4d3084d03a60af802d170604fc05380071f86076c3258ccb098e18bc3378ea707860f245fd839707e6045460040e5800e131c266817f02c63002071c02d05f22e0a062c02d17060f0c1e88ea71695030e1fa8dfc80e312447394033806631740198325098e2ffc0168b83000e2c0c01780b1070e0dbc1f080c318060e044348070818700cc1c38f750a9e122204cc3c3078e0d6c0258b4a80e31cdc20b8f510b3e2fdc6ac8c0480672fec2638bff00e2133c60083e500662c0c1c984891e560232019c00706fa3e6c058804f0c562ff436f807718ca3fb438f841707220f0c60180331df901c65fd84c717fe00b45c1800717b602d40388b031f36013c3138bfd0ce201dc1fb8c651fda028c1c88091020a2eac12d8139178a00e426a4091849207ba038c39318ca01c41108baa80e32fec5ff8bfd078a0f8c03780b5098e00b45c1800700aa057c6c18b4b00e219f409b825b1ada19b433a822d0d9a1b7c05184b5082a0ffc2bd8c04810b0e4c6c2404f9f363474098403987fa0242019c59f0b1e3012018c2d501cd00b601c803101d200b45fd804f08a60c940728d191f7203141ee902b09be2fa2016c033007202645818031169600b40528007010a2ffc26984cd17b630040618bfd07d20c8c1e480e3178a03dc07586ce81ef2ff401c83a7091e04ba075c6251b29038e09d80e2818700cc074803918ca11bc104408581d200cc01c80991606030c1f283e3180212545fe4031806600e404c8b03000e3c9404280eb17ce00c407b8bff09a613341e88bdb18022ff41138223015a058c1f4806f17ee2fd41178d4a81ef00cc01c8085080603dc23d846f08a60d7207bc0391e4a0b8407340eb807208a479240e9806611ec01c8208818700e401984c7000e030c7cd8d1d0e3d0266675847b041100e601c809880830f5402040bf84322c0a021c3c307a607dc20840398072053c5e24041870a389a01cc04317b60104581802d014a00e45fd8033026e131c00383c10cde19b417186250c5e123403f837907860b22021c04100722fec02781370066051c0c18bc50086342c5d5404389a602fc0b28b03014a014c03484c7000e2ffc0218c0301d6192407480f707c6115c5fe838918c903ae5ff8b03005a0294003862d0c42382403f848d17fa0f0c1bc83271bde3192074c165000e192432c86f91986049411682f505160afc1818bf88087059401680a5000e0e04021848d07860f1c310862b17fa196436f9015091e0eec2c083e1180a167c20b4041807208645fd4039807202ac05280e917fd00e601980411756360401c8137098e001c5818d9b17fe134c5ed80eb04b5010601c8033026e131c00380c11a1230040208b031b362ffc2698bdb02c605fc075c66f0cda18943178d0d00fe300c1e18fc6808333ac23d804081d31c8c5814043891a02946cc40338086) (q (ReplayFast.packedGroup 6 0x2842e48835038e398201ec03b0026000c1ed800517b6012c0ab8563010500ee01d801317fe004413d8c05000e00fc506803d081220da01fc32508de11dc1b6805106b224141ab82f2807b001c40d403b80262ffc008827b180a0c940018bfd06de367c6d8846f08ee0264028835906ae28bc3268a3e80270fc421283c3002602e45d5401380822d2c1f8800317fa004413d8c0507d6004c3bb8c008027003c58180a5005a2e0c017800702da03dc7d68bc50c9604f47e04011801e2c0c0018bfd005a2e0c0098bff07e2403c05c8bab00822d2c052801118020fa40b6810901ee192c5e2865b00e1004e601800f16060e0450680ff000e003c5818c03070200b45c1802f0162017431086490c4a100c39b8fad02da30041fe803c801f004c5ff8003005a2e0c003839318ba339c5fd8b4b0eaa0f6429b800f100e1f4c09b813d06f603745e28c0310321a2c1a14013800a12c45ed4005802602445a5803f17f600141e18dc100960b940434005802602445a5803b000a014c0474005800a004c5ff84c9016a000c5fe83e902c601bc003804300be18743358ca0808700fc5fd803b00862eac0238c05046a01945fb4047864a11947964043802600145ff84c9016a058c003804317ee01540328c05008e332c3378ca0808f00b45c1803f17f600ec0234065845a004c0488b4b048208ec5fc8bf5043e363a02ac02d170602ec01f8bfb002600145ff84c9016a000c5fe83e902c6001c20a86d90db6332c3388fc301ea060422b828b061a0bbc6e2830917f1010e0168b83007e2fec01d800500262ffc26480b500062ff41f4816300de099c6028043082a1b6466580479f86115c1b34043807e2fec0098bff0b5a077201fc03b002602445a5800517fe13240018bfd000e013c047403b800a004c5ff84c900062ff4003803b17f6013c1c98b0280770de40098091169600145ff84c9016a058c003839900ca19bc36c804302fd004e1c5801300e62fec002816300062ff40168b83000e011c01d8b4b014e0f2475380c30c6218b42528ccb01a63f0c0298bab16060fc40848084807700ec009800317fa00141f4816300de0fc404a846502122eac63480550c7e02b4581803f1afd011e01d800317fa01cc5fd8323005a2e0c00283e901462d2c0018bfd07d200b45c18007012a115c23281091756192c20d86cd098e011c1d340a386460f247538f59074d0256688801b004a0544055403b8076000c5fe807317f60c8c002802d17062f14248846b0cc61b4410383c9066a2d2c12c808f99ce2c0a01dc02d170601cc5fd803b000a000c5fe8007012a2f1405e81390922023c06f409580e62fec002816300062ff40168b83000e10a426380c31696028c05680b316062fdc11380948147001c0168b8300062ff4002816300e62fec21484c701862d2c0518bab195e02fa061c3c91b0502fe263801300062ff400283e902c6128c03780071606014c0d181371dde36c424c84411a21028e21484c7002600b45c1807317f600ec0018bfd000a0fa40b1806f000e02ec3d180a3199204dc5a584571a22009400d80ab825a0b5c041409582a23382047c65d08d5004e0478b0300260e7c22b84351a21023e1c5801308ae01cc5fd8003011e0dfc60183f106ea146c28f8c051b7a08fc120823b17f20b345fa408f80e6004c22b808f005a2e0c5fd803b000e0174313867107e23444195809501ca115409b85370391025621183450909004e0098bab071608b41f8846520ba3442009c095045a000c5fe807317f60c8c0168b83007600141f4816300de001c05d8fc30026192c36680ab160603a45a580c3017e2fda061c03f0316000c5fe81e117ce063c5fa821f1c5608141e1855b075102fe119822f046a2fe45fa80c3180902ae634862701c501ce0168b8301722eac05f8fc318d2189c03982f9160501ce05c8bab005a2e0c05f8fc3199619bc0558007018a023c12d84c700e60de40018bfd01d22d2c1ea842a818b001405c8bab017e00b45c180bb00062ff41f4816300de001c66480a7015a2d2c581803f07aa38da05fc457201d02e6232900e80e702fc5e280730172000c5fe8005005a2e0c0038053005e02b402e86210a8e034a05fc00500062ff40168b830922096405ccc49160502ae0168b83026e04fc8108b4a808704dc0218dc081470f246bd4005800a3002048c02d170604fc00740778d9a007c75a400580062ff4037802d1706001c764845f17f600ec191801117fe02d41f183c500720de41c983911606300c0278f9b1d1e131c310862b09ea196435f86df17ce0ea400285450ab62f145fb821d017a05746af8d4b0c2a07d45fa4039805a004422f8ec907fa0dbc195903b08aa00ca008c3fd0191000e0168b8300062f6c0088b4b027e003c1c58039092a300201cc00317b6058c0088b4b005a2e0c09f800f07de029c003838b207e115c23281091756192c0ed862f098e0314211401180062f6c01c8c0102c600441e88bff007202e45fd800700ee04dc04880ab0c423e6c581856319c1024600883d117fe000c5ed8039180213241f280b507860344632841107260384581403980062f6c0168b83092a117c01c837907262f145818259091e3dda03bc00317b602d40038c0100ee13240bf403988be00e2008c01108be00440018bdb005a2e0c0688c5118ca) (ReplayFast.packedGroup 6 0xa41568ef7007a00a415687dd127611dc15885570aa6066c015803312262444486847d06d2242a019c029055a1f7401e855304d200a415687dd12760b4c23e802b0bba00f42ab819b08ee13640198907125624c41378696806700ac26c803d00520ab43ee8557127611dc16f847d033614bc01983690bfe24ba019c9230076218a015c03d00520ab43ee854f00ca251a014c0390066153c014802113322244014803300560ad4031803f007214bc010847708fa01042a9854f12fe264c3d981a905ba22f2031c0390042153c4b340418a9e25da01fc02900560ae401c803f037215440ea403f8072155c0cd403b86720c547f24029806600e42ab8033005200fc0cd847d08ee00e401085530076219c4ca403b807214bc01084d9007626044bc81191cb900ee010803b00420da4437403f807e010401082d900c5010601f802b056a008402082d910e1010601c80330aae066c2a9802108fa0b7c43d887f1102010443a403f806600ac01480390042154c01f89970072155c0cd808708ee008423e806f1309021e010899e807f00e42ab819b0aa611dc15a8021010e13642ff8543130211f44bc80db067200fa043c02112ca0b7c43d406380c62202019c02100560ae44ce802b057200ca015c0390042021c47f802b11e6155c3ee40879e561f72015c021007224ec3ee855308ee00ac47e847d11ee0da447a405f80be24ea042c2811d41020e237894e80ef0a0449d40758bb213a4542407398ca34441ec4071859e3d4c00740378f9a00dc43a80db10b901be1b4897c80cb17fc4a5404186720102031c60110f1018629b801680bf31b43fa405d8a7a06e2018cdaf028e00c2026c53708e6013202ac5ff037501462f18e56809f09b40d48cfd0d421a6c38886b10e7a17dc7d840499436227a023c25310bd011623d84c480870d2c50b40418a7e13da01fc5d7085e394201ec039007a0ab40138f48807b009c29b893a8073009c014c02900422642015c537120100a601086010c16267a013c021004e1fbc013802b0052405c3e14029807a17d42f0847d0902009c015802100820b7417082d7007200a4073830500c600fc15582530ff21ffc29a8b96808300f42fa85bd08fa11dc0138537007e09ac02087c9105620dc3d581a7035214244234041807a14dc013803f08fa17d42f0848108ee20e402085ff10990106417819b04d60da43d581a71eea17fc2878848807f009c3ef402980521f6201ec541004e402a01cc5f50b7a08f2013c02111f614dc013803908ee3b6a01cc02708ee0ab401c402d8aca20a2013c5370a82009c01682ad12a2009c2a0802d055a3baa01cc021133a00ce010888a805b00842a088e3004f00b40158021090211f472c82db01ce00cc01c887310fa21d442e80db004d00ee2ff89848073008472c8033007226642ff899a80730084240802d1cb20b6c015847d01ce00cc0cd8037004f00847ba808d17820dd41b98e290142009c08281d3022e01d4088877106f62b8201bc0d901ae23d2019c48103360ab401682db006624cc2ff8930806711f401682db055a3b6421780f3005611f40168e5909020b6c2fa85cb055a16f422d86ef0dc639740d68865037a322c77183330a0e1eea016c02b005a11f42fa85bf0b9614dc01b802100720ad442e88f511ee036472e86e10dd61bb43348fcb0ad6128c784803280730084478896112be21c44b48deb085e1b8437586ed0cd23f2c22c845b0946258c087849b023e0c4201bc2ad0562217c485890d085e3974079832c806723dc48184af11f100a60108028805700cc16f802b005900ce1f88037006617d42f084770902028404680210a7500de05083fd18ae1352019c2b3005b14dc148402b8bea120423e81cb12d500a63f582ab1001004e09a87ec802324fc024400f949e2942004c3891ee9001e2e78198800b38740dc400380120de40168b83001e2c0c017800517b6000c5fe806f000e0e2c1c8838717fe300c5fd80b11f36013c1e2873706463a3c310862b09ea1afc36f8be7096a3ad42a280290ab6123c5fb8c05043a31d41ff8d2718022fe425480368013003c581800517b600245fd801106fa2ffc1f88d24802300e46008011005a2e0c0078b03005e0424634862700c100460098bff00220014022401380062ff40048bfb001e2c0c003837d1f36013c3108623098e1afc03b8eb50c263002008c00917f6003c581800317fa001c1f883fd17fe30041be8f9b009e283431084a501a90026192800908ae0dbc1fe8c01201e2ffc7968f75001e2c0c0018bfd000e045400880cb1fe2041404e8bc518ce12842488c030702202a008c3fd1802003c5818457201e2ffc0588c0507c214440168b83005e000c5fe806f000e2eac0b6801300222fdc11a8d4a802705b40078b0301623014029800317fa01bc0168b83000e2fd4730802b04761894736863b1f4a1bd4366858b0b0a12bc20483aa80230ff46008bab02da003c58180b1180a0284029800517b6000c5fe806f005a2e0c00380110c42189432486591a5e06445fc828b0636372c18180fd178900460078b03016200b45c1802f000e016a004c02d1706003c581802f000e004c5ff80b100123b246008cb50211002600480111eea153c24540098026004413d83250006001c01d803d1eea00cc1b780090a3e14641a9844f013e)))) (q (q (ReplayFast.packedGroup 6 0x94a045c26d04d6022a00bc0170c81018e00b80628213005c47140ff802e161a01fc017007d03f600b85ee81ef005c8054075802e01d2024c017009100b600b802c81eb005c18740eb802e0672074c0171ed1039600b897281c7005c3eb40e1802e0bca06fc0171f3d037600b879e81b3005c54040d5802e260a069c0171375034600b88b08197005c4bd40c9802e2342062c01711d5030e00b88ee8177005c56a40af802e2a12050c017135d023e00b89cc8117005c4ad4087802e26da034c01711a9019600b8f5311c5010e2e08017802e384a01dc4370065005e1698261007614dc021846f1caa005a021c03b00ca11ec01d8065008611c401d40438a82145401d80650186010c2f887250d3a0d5c0d3853700d100ee53185fd007617b41698e1480771814050808f034e0efc2a08f7f133e3c2c3528729007602bc4e788ed0142023c0db81a70fc60efc0b783a51c260b7c45980dd02d200cc0438a4101162b7433940a1877e150405087250d3a18144e780bb18d902be05787bc818717b433f80af8bda385416e80af192902e624c8032815f384c157828d004202843928293077d028e75c8032813b0cd402a409983520a1a04acaf509222c42049c9dd0bfe277a031cad513a2255456188ef00c62b4a048c1a90585018e26d8c6d0d421a3c13681a900c61e62043c4e10fce024c50c82cb032a110c7f54065810e023c03282611c2606cc169816f08de3192040c1c31dc901962f6893d08de023c70982d30a6e23ec04081a70a2a0192047ce1305be28dc043c09d1c25021631780b88067383c16f803280ef14e402a405f9dea0dca019c05f006603243fe406f8672015202fc06f00aa017c24080331df501be019806f13d218240198e0c80df017c23b8085010e11f40378175111e01dc7a98877054e08ac45388a306d22292037c05f08ee0214043847d00ee14dc014803313ae3d4c03689630e0e3a14153822b0a5e279c03789e3101e2792043c033011e276a042c07700be11f4042853701ce00a4019818516e901de29b8033121d017e04880338066030c03b403380660b4c01080a300be0a9c7e78055012a26f44538a4b0a562a5202fc0330146021c742852f05a6008411582a7015e031402f874f0099017e037853701ae026402f8a89150e1a84384880e818b1e1c02640af813220ea051c5371276021e29b806f1ede00cc01082d308fa120402a806f054e021c115800b0b2214dc0738477010a2e5400b81cf01461d3c2958774810f14dc3ef883d0fe6209429587b6810b035c06d888e80ef2a7c01985ff00ed00ce04a803301862a7a019c537012a24dc04a803308ee299404a883f010a02547a98988810b0254019847d149500ce04280550a6e00cc23985e3013224ec4508987001e20ec1358029036a0ce40574033810e00cc03740af83622a1a043ca610c162992019c6010a6e24ec4508987107609ac01484390d361a9c0578032810b11fc2408479018a021403780cb0c02021c41d40c58a6e0312065c60114c1021e30080868193183441f40c5890224ea061c5fd00dd02fe00787b9127502ee42980db14b90176298805c80fb01f4302875881730f0c75340af8bae0bdc644405580aa1e0c7958a29037623743c180af054e1e0c23b8a0d1f0e11f429b81bb0bfe02e2057c5370aea0b7405787830376066c2ff88dd12361d1c23e82c31f0e036c50340b9940e3d8c3cb40b58dda03cc22d406b969a01ac1078b4e80cb17c4392869d0c0a17b403240b19b2e078c286406580ca3b72055c1e3063d029e1128e3b0a1d028e5248577149502862f6893d0c0a0a3401080a11f0217c2050c28d004217f430288530be214dc76e80a108de2972050c0db0b61026e4618605118100ae015809a813f00ac308409d855e1ef204cc60100dd02562ff806e812301bc30089e0811f05d444d40698c0e01a2043cf53130d02164128975111e01c4522406f8a6e24e403b898b1a9e2a8c0378a1508f211fc7aa8a6880ef14dc49c8d4f154601bc50a80211ebe27ac169847f08f226fc5268a691d022102037caa100de1814551406f8a6e2104014893906f201bc5348077149a10bc06d8f6113d63cac2428a991542021434e8c6d05a626fa042c5db0dde1c1c22d851d01e62a74005898a80ef11f40ff406f908211cc0378a970a6e24e4526833917463cac3738aa10d6e2a62037c5e3036101b606d81aa80d72d34121821317d501a649d895700ed01962a1808480c716840d0403f923e21b403d88ba807702042f8402b80763b1c015403b8c0a00ae01d802b0f021e9201dc60300561df401587808073036c007402b805600e416d847d00c61d8439d802905be1d2c06b803b007d018e16d876708ee0b6c031806505be1cca032c47705b6018c01480db00760b7c169874880c7018c332869f0cae019406e84490b7210bc14180290e7d01963ef8e5d0ec9018e03580691ba6050c020c0d90fbd00e601c87a0807f0b4c3b9403b9bba3b2a019c2d30fe900ae01982d30a6e1e2c364878b00560b7c49d806b00d23b2c35a86671ba617fc3a9402b805600ec49d878f001e1dbc3408ecb08e60bdc35987850e821aac0148e4480571794010806b00da00ec49d89d900560b743ab403b8c161e2a01cc5ff0f5100ce3d486010f1900ae0d481b10f11005600a85728053) (q (ReplayFast.packedGroup 6 0xb2011cad10a6e03dc0148c6d04da22dc0df869b023e01f40f986b1014600cc06481031c820184034401580c61a6c35880f901d5001601385371db60034013800715a20b7c035853705ba03dc01480d7002a04243b1826b0d361ac40028c9d05a6013c07583f90d7a3ec404383330369001606b87630d362b4400284dd0c3210b4350871101c2157c1d280b916e610c40248042802b009c0038ad105be01ac29b82dd001a03dc01480d7001603842c88b95002a039c23780608017073416980d7193a018c075869b03e61ac40df8dcf05ce047c09089fd0065001e29b80271db600ac00582d305be01ac29b82dd004e003407b802901ae00fc04586a10d361bfc35386ed0212008c03a8007000a139c0218e4101e6391404383f9002e04bc07582f7017601147f184f8800f001c021402381ae0b4c2378077022204d2003c0070d4e022c7208e45010e008c08881288057002c013802b0212009c16e82df01120044035853701ee00a406b87630d46199c07a8065028a14dc01380f700520b7c06b87630d421b4c201806b001a32040168001079a047c237847b1b16028c675849115b2043459d402b804e14dc76d800d00f2002c237802705be01ac26a8171021203dc08d80e301e600aa03cc2dd05be009c03580890a6e01940164077805200fc77c86a30dd21ce2035c02702c100ee006853701ae028c01d811f017205043cd817108aa1dec26a406981aa01a4057809701a501262378ef8805717fc06c400d801a0b7c0158ce9063d00fe0458282805714dc01382dd1db600ac01382df01ee14dc01480d7007e0b4c173830b0116095412682830d361ac40758c9d02c23ec407c8ad1022215b201fc2e701ae0b4c0058ad1193a0714075402b804e14dc76d82dd004e14dc07b8029001a00fc16f80d7061a022464e816101ea01ec0008b4f00920054059817318c22d6c16982350b4a018c12f80dd0d421a4c01586d31b8e0f32024c2df193a05841fe82df0112035c6fe806b034e0a1c351866700ca051201fc2df0a6e035c16e831f011205c426882d3007e01240b08065993a01ec07a405d80ba026a031c0d718da03aa024cb4f16aa16bc068808f18fe051201fcea1007e2d3c2d78b54801b14dc0138edb004e0124132800d04c6095c29b80f70052035c031826b0ec61a6c353828b0092009c29b80f7005201942ff86531a9a12ec20080d9020a03cc72285f71769019602482630a6e009c07b80290ca202ec69c8d4d0976100408280e30efd018e64e81090ed6002c0758ad119f6075c79881a9002d0126024846f004e3be4031802701ea035c01380f7009214dc23a80650dd61a9401480791db5019604e844c80930b4c03182650a6e009c03281830cbe018403b847b009101de013865f00c2019403b8537004e03dc014831b030605c406b8105012236bc0518edb02c23dec075409181ee00a45c88b8916c217e4071406580c6019471384d480ef009c2444065801a14dc01380f70052035c23d855100ca042c5c9873700c101960318265004e14dc16f8049811203dc0168ef9007e0194024406384c6009c32f8f5d0f8e009c32f83fd1a99013e00b80631db62b4464e804f01d5017603d80a0804710cc05a400d84ca14dc01380f700520034011805d0122327202ec52f000a017403b82510692033c0cf4091804e03d413280230a5e003405380270a6e03dc014809105be00b403d8160812314bc002847b00ee017613280c50a6e3a84002826301ae0b4c272808f1f660a5456880e109ba0682011c00d004e098c132853700ba024404c80e105be1a4400580b1052a0c7466982d308de008c7d9409984ca009c04c853701ee00a406b82d31f6a0b7c18e8317185e2e5460680ab1e4a037c5f885ff16b6084c06240998a6e009c07b802901ae0b7c34880b106a224a45ca409198a6015c3e3405d801a009c29b80f70052035c02e82df09c202c40738b930aaa15a202ec02701c22b4400284dd0022099429b802701ee00a406b8c9d0342017203cc0d718da017616980ea8023009c3ee400d804e001413282570a6e03dc0148017001a3b6c1328537004e03dc01480d70122004435080991939004637f8ded0bfe03a2006ca01002e001406b800d018603fc008805d0352026409680e50d420ccc347821b00f2067a061c0d71db6005c64e81a91e520262048c0c3012202ea006c017001a04ec0378ef88277005c76d8e9b1939009e29b813b00521f7c23e80270aa614bc24080d7027e220c7c7806f032d04fe29b813b00521f7c013855305ba220c0d487ca8197032c2c4413d827a2e4a09dc2df08ee120423e8f2b0a6e035c073813f171604ec0a3c055011a2b7a09fcf2b090211dc7ba413d827a3dd45c5413d824a04ee5e08b8e81af035c09cc53705be10fa09ac1030171035e23e82df01ad04ce58d892515f1035e07b813301ae11f40b041338a6e3e0a083cbaf020e2f72098cc2509222f22097c1a9193904b604c8e4902cd04ae24481cb0be904a601d80b880ab0df402a412787020152092c37b00a9048e1bf80548233103402a4033893600ca08ac49d006504461da8032820710f401940138042004a058c4e1016103f61f88da4802700a400940cb89e20cda022c04500aa14bc29f82a9002d008e0118019020603f2043ca5f01960bdc043410f8c1e) (ReplayFast.packedGroup 6 0x762f9800a803700140494019800a200200bc5f50015001e0028537000e004c3068005000e14dc009801d1f11005600280210fd21ffa003c00b000e120423c8557002a17d42df85e11fda02e40058007090211e407d4007800a00640c2800b004a006c2a9800b003a005c0128c1f0196006c00c854f06c237d400383d88037002c60f8017003a309c0918b0919ce3884033801b0076032c4a68072804b006400b8027171e3174584802f001631745848137003a00942a983590786055c01a8b54804b31745848137003a09f4192802516aa378c003c149000d009600280a51b2a3414311820d0c5e01fc1e18d89048a07c200cc017004a268c0058477003100960128005004e2e3c29b8017017e007408787de804b0094669800b004a2f7400b8027171e0074584802b16aa3d1400580ad005e154c02d8359010a188a015c00b004a005c7a28bdd161202b400b853700562fb4172800b0aa6012c0138b8f005e014c00b801d06b20d7c16c832103f2302402d8151031e18845e480bd013d00ae28282e511be3b32012c137002e121422b8bdd004e2e3c00e8c1f004a2c240568465175e057c7e18ccb0cde05f2012c00b003a339c1ef8f450aa6032a00bc0250055005600e80170029009e00580270062396401540318016009c29b8ef51cb2002c013894d06e500ae005808318ca11f400e8df50e2a3092013c00b0a6e009c60f801d0aa6153c6fa8361184a00ac041847d0e2900ae1eb80ca804f02a4013824a803b00ac0248c650039009e00585f309fe031a00ec00b0a6e00a40228bdd003a009c08b803308fa133c0188007800e0452019c00500650126002800b08ee00ce29b8029008a06245ee401d88ca002c7f88101020a0074066803308fa0132019c537005201145ee802b090a133c0198c65000d011629b8029004e2c2408982bb1a162e3a015c00b0902012400585370052009c5848bdd1f9e0112013c00b000a009c24089ec804f14dc014804f004e041c6758b8e804f002c29b8029009e2f740288b8f00aa020c2f1847708f2009c673817702f62d542fa81df03ca079c015800280ab002c0028537005201445c7804f17ba015402b8481004e05ec4eb80db1dad015e02a8537005201445c78ff1009e339c0ad843e80ab002c23e847f03260134082405181823fbc0418730809f002c02484770902019c00d847d00320dca024c0050311011602c8113057632e45c74043800a27b201cc0051dbd00b623e800a8047120400540198a9e04aa008c4770015003e4eb8005801600e4016800501b600642ab82df0a6e004407380291726003c01285ab0b3a16a45c38b95171e098c02b4005801e00147a3860b001f002c00c80510046001416f80390022010c007882b148e25e416788948087010c00288928087008c00289710016010c00c8011007201440028071112d010e00582df0a6e0064014803901b60144011887f1c86227200cc00505be010c00c800b000a00447a28553154a00440028aaf001614dc00882df000a010c0e08f450a5e00e4037844d0dce1bfc748804505ba1f22022c0110a6e0b7c02181c1089a1bac3528039004600a421c80f1117e0b5c4ac40438bfe002c016800500223d142a982df0a6e15e402280431549011600280250c162aaa016c011000a2aba011c00b1f9e0b4c024802100220b7c29b80e7009e2e3c02e8119004618044e74023801614dc16f82d30022039c7e780490042013c5c7805d023200142428457054e0114742852f007231b4351861f0dd2008c016844d1d360b74467402d823200440378055005a20aa011c11900720044529884701e205dc02a802280bb002c01082df00220a9c7e782d3000a00e400788a90fea03c40378aa4809f004409c4009801203f45c58055171d01260028428808b002c01c8537002222144568895113a09b4028806f1009010e0378718807f154c005403b8016142c2fa40398a6e001449d402d82ee0472015cbed0e5a303a013c03912750046005802700210096795800a803306944544011801611fc04180110a9e023400580110056153c16f847f08fa020c1b98187004a040438780188057002c23f80830022153c16d82df06c5006605b8f488023002c795847f0106023400582dd0bea16f42df8f2b1d0a0b7c16d84550a0e00642e985d0801b0044015802d0076048c0068af6807730c42488bd0805b049c0928094805700ac0938125162500ae58c81231869004609986f300aa0042013c083004e11fc72c8f74804f002c041854f0011008e06d806d0461007e7ba8bc1182e015460c4017802e3e644224017895e129c4194015803e3092008cbd71876124461c400d962a124458c400b927a001470a40078262308a002c2d3004e03dc00682dd05be01ac003800500220054005801715a214dc01480d7007e1a6c35186b10cce1ba401d80871bd601a40818033023e01940a1400b95a214dc0148089001603842c8806516b5005e00680d7004e0b7416f853700d6001407b8029000e2b44008801505a600fc3518667004605c426a86e90d361ac4352808b0e72021c237847b00ea01a421985bb09b6005c0408d108047324402e8144802b0b4c008802705be01ac29b80f7005200540088005000e0b7c035853705ba009c00680d7004601740158a2701da0002015c0a30112))) (q (ReplayFast.packedGroup 3 0x2456f400199ce00040f281e703be2dfc5c380ef0005004e263803d007e004a002c579006e0bc401580050082003a006c011004600c47ba80310022003401189a6802700b400880230a6e004a006c035002e0032009c0290026006c3ef800f002a10bc037868d0fd60aac00c4017806200440118537003a0dcc16c82d0801b134c26780310022008c00b85bf18ca00cc0a5800c806b00c40088023011900c6016801100461aea00dc01b006217fc4c282ab126500c600d8031130100ce6328df3017100c61558930800b00140234013800a004a017c005061100ae002825280170a9c00540278456002a012c0051f15) (q (ReplayFast.packedGroup 2 0x2c016800506b2000c013801100422e2c037809d0c2e00240a38a390afa001c42c8b94801301bc1d740058002010c00880270046085a001c043005a003a000ccd7008600c4006802d0a6e000421f8012800300040088023011a0dd4017801f1609000629b802d001a039c0088023000a004c09e8b610002) (ReplayFast.packedGroup 1 0x4021802d0022008c29b80270006017c0024003800614dc01280db0071001602180230002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22217 : (runProg 6 (evenMask 217) (s22217,get4 s22217 0) p22217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h64 h72 h76 h79 h84 h92 h94 h99 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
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
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s22217 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4833 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1062,Z5658,Z1062,Z1062⟩,⟨(R u71 Z2023 71),(R Z7594 u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z270,(R Z4965 u127 127),Z270,Z270⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5814 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u108 Z2285 108),Z3503⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5324 u120 120),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1584,Z6803,Z1584,Z1584⟩,Z2590,Z3782⟩,⟨⟨Z783,(R Z5478 u120 120),Z783,Z783⟩,⟨Z1837,Z7086,Z1837,Z1837⟩,Z2836,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4856 u76 76) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1107 94),(R Z5697 u127 127),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2067,(R Z7746 u92 92),Z2067,Z2067⟩,Z3351⟩,⟨⟨(R u71 Z332 71),Z5029,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1389 u92 92),(R (R Z5836 u120 120) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2347 u125 125),Z3568⟩,⟨⟨Z609,(R Z5372 u127 127),Z609,Z609⟩,⟨Z1659,Z6886,Z1659,Z1659⟩,(R u99 Z2649 99),Z3841⟩,⟨⟨(R u65 Z854 65),(R Z5508 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1863,(R Z7178 u92 92),Z1863,Z1863⟩,Z2885,(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4882 u76 76) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1149 7),(R (R Z5751 u120 120) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2126 121),Z3388⟩,⟨⟨(R u65 Z415 65),(R Z5232 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R (R Z5861 u120 120) u127 127),Z1461,Z1461⟩,(R (R Z2450 u79 79) u127 127),Z3633⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5405 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1738,Z6924,Z1738,Z1738⟩,Z2680,(R Z4023 u76 76)⟩,⟨⟨(R Z942 u20 20),(R Z5569 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1923,Z7299,Z1923,Z1923⟩,(R u121 Z2957 121),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4940,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1208 u20 20),Z5789,(R Z1208 u20 20),(R Z1208 u20 20)⟩,(R u108 Z2222 108),Z3447⟩,⟨⟨Z473,(R Z5304 u120 120),Z473,Z473⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6740,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u121 Z2538 121),Z3707⟩,⟨⟨(R u7 Z713 7),Z5434,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1764,(R Z7043 u92 92),Z1764,Z1764⟩,(R (R Z2741 u54 54) u61 61),Z4275⟩,⟨⟨(R u84 Z1008 84),Z5625,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,(R Z7451 u92 92),Z1977,Z1977⟩,(R u121 Z3046 121),(R Z4799 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4839 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1074,Z5672,Z1074,Z1074⟩,⟨Z2042,(R Z7647 u92 92),Z2042,Z2042⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R Z297 u72 72),Z4992,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1322,Z5818,Z1322,Z1322⟩,(R u108 (R Z2292 u76 76) 108),Z3519⟩,⟨⟨Z548,Z5340,Z548,Z548⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z6843 u92 92),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R (R Z2608 u118 118) u122 122),Z3789⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z5485 u120 120),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u99 Z1847 99),(R Z7128 u92 92),(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2850,Z4651⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4863 u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u94 Z1119 94),(R Z5701 u127 127),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z7762 u92 92),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,Z3357⟩,⟨⟨(R u7 Z337 7),(R Z5039 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,(R Z5842 u127 127),Z1393,Z1393⟩,Z2405,Z3574⟩,⟨⟨Z625,Z5377,Z625,Z625⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6890,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u99 Z2658 99),Z3864⟩,⟨⟨Z882,(R Z5531 u127 127),Z882,Z882⟩,⟨Z1894,Z7212,Z1894,Z1894⟩,(R u64 Z2895 64),(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4893 u76 76) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),Z5764,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3422⟩,⟨⟨(R u65 Z424 65),(R Z5257 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1475 94),(R Z5866 u120 120),(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2463,Z3658⟩,⟨⟨Z680,Z5410,Z680,Z680⟩,⟨Z1750,(R Z6949 u92 92),Z1750,Z1750⟩,(R Z2691 u20 20),Z4067⟩,⟨⟨(R u84 Z948 84),(R Z5580 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1931,(R Z7357 u92 92),Z1931,Z1931⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4781 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4947,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R Z5795 u127 127),Z1235,Z1235⟩,(R u99 Z2230 99),Z3458⟩,⟨⟨(R Z490 u76 76),(R Z5309 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1554,Z6751,Z1554,Z1554⟩,(R u121 Z2548 121),Z3713⟩,⟨⟨(R u7 Z720 7),(R Z5442 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 Z1803 99),Z7054,(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R (R Z2766 u118 118) u125 125),Z4308⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z5630,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1992 7),(R Z7502 u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3059 121),(R Z4807 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4845 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,Z5680,Z1079,Z1079⟩,⟨Z2052,(R Z7695 u92 92),Z2052,Z2052⟩,Z3317⟩,⟨⟨(R u7 Z306 7),Z5015,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1349,Z5823,Z1349,Z1349⟩,Z2310,Z3534⟩,⟨⟨Z554,Z5346,Z554,Z554⟩,⟨Z1612,Z6857,Z1612,Z1612⟩,Z2613,Z3806⟩,⟨⟨(R u1 Z823 1),(R Z5493 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z7134 u92 92),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,(R (R Z2872 u120 120) u127 127),(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4868 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),Z5712,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z7803,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375⟩,⟨⟨(R u7 Z341 7),(R Z5054 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1400,(R (R Z5851 u120 120) u127 127),Z1400,Z1400⟩,Z2423,Z3589⟩,⟨⟨(R Z649 u79 79),(R Z5387 u120 120),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u65 Z1704 65),Z6895,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2667,Z3881⟩,⟨⟨(R u84 Z894 84),(R Z5541 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1900,(R Z7254 u92 92),Z1900,Z1900⟩,(R u57 Z2940 57),(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4901 u76 76) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),(R Z5773 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 Z2166 108),Z3428⟩,⟨⟨(R u65 Z431 65),Z5275,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1499 u125 125),(R (R Z5870 u120 120) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2489,Z3670⟩,⟨⟨(R u94 Z686 94),(R Z5415 u120 120),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1755,(R Z6993 u92 92),Z1755,Z1755⟩,(R u84 Z2702 84),Z4116⟩,⟨⟨Z961,(R Z5586 u127 127),Z961,Z961⟩,⟨Z1954,Z7372,Z1954,Z1954⟩,(R u57 Z3021 57),(R Z4787 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4953,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5801 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 Z2270 108),Z3472⟩,⟨⟨Z499,Z5314,Z499,Z499⟩,⟨Z1560,Z6762,Z1560,Z1560⟩,Z2560,Z3737⟩,⟨⟨Z758,(R Z5453 u127 127),Z758,Z758⟩,⟨(R u99 (R Z1814 u67 67) 99),Z7067,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R Z2771 u125 125),(R Z4359 u120 120)⟩,⟨⟨(R (R u84 Z1022 84) u92 92),(R Z5640 u120 120),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z7530 u92 92),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R (R Z3095 u44 44) u58 58),(R Z4813 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4849 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5692 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2056,(R Z7736 u92 92),Z2056,Z2056⟩,Z3323⟩,⟨⟨(R u7 Z315 7),(R Z5020 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1384,(R Z5831 u127 127),Z1384,Z1384⟩,(R (R Z2342 u110 110) u125 125),Z3550⟩,⟨⟨Z563,(R Z5360 u120 120),Z563,Z563⟩,⟨(R u94 Z1635 94),Z6875,(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R u99 Z2642 99),Z3825⟩,⟨⟨(R u65 Z847 65),(R Z5500 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1859 108),Z7147,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z2876 u120 120) u127 127),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4875 u76 76) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),(R Z5740 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z7835,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382⟩,⟨⟨Z387,(R Z5205 u120 120),Z387,Z387⟩,⟨Z1410,(R Z5856 u127 127),Z1410,Z1410⟩,Z2429,Z3610⟩,⟨⟨Z653,(R Z5396 u127 127),Z653,Z653⟩,⟨Z1726,Z6900,Z1726,Z1726⟩,Z2672,(R Z4000 u76 76)⟩,⟨⟨Z915,(R Z5550 u127 127),Z915,Z915⟩,⟨Z1914,Z7270,Z1914,Z1914⟩,(R u57 Z2947 57),(R Z4744 u76 76)⟩⟩,⟨⟨⟨Z141,Z4927,Z141,Z141⟩,⟨(R Z1203 u20 20),(R Z5782 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2210 u35 35) u44 44),Z3441⟩,⟨⟨Z453,Z5294,Z453,Z453⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6728,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u57 Z2509 57),Z3691⟩,⟨⟨(R u94 Z695 94),(R Z5428 u120 120),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1759,(R Z6999 u92 92),Z1759,Z1759⟩,(R Z2713 u120 120),(R Z4244 u120 120)⟩,⟨⟨(R u84 Z1000 84),(R Z5616 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1973 u118 118),Z7408,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3031 57),(R Z4794 u76 76)⟩⟩,⟨⟨⟨Z247,Z4959,Z247,Z247⟩,⟨(R u121 Z1280 121),(R Z5808 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 Z2276 108),Z3491⟩,⟨⟨Z518,Z5319,Z518,Z518⟩,⟨Z1574,Z6777,Z1574,Z1574⟩,(R (R Z2582 u54 54) u58 58),Z3763⟩,⟨⟨Z774,(R Z5470 u120 120),Z774,Z774⟩,⟨Z1818,Z7079,Z1818,Z1818⟩,Z2828,Z4416⟩,⟨⟨Z1044,(R Z5650 u120 120),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z7588 u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u64 Z3221 64),(R Z4826 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4835 u76 76) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1070,(R Z5660 u120 120),Z1070,Z1070⟩,⟨Z2030,(R Z7595 u92 92),Z2030,Z2030⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R Z294 u72 72),Z4969,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5815 u120 120) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u108 Z2289 108),Z3505⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5326 u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1600 u79 79),(R Z6808 u92 92),(R Z1600 u79 79),(R Z1600 u79 79)⟩,Z2596,Z3783⟩,⟨⟨Z800,Z5479,Z800,Z800⟩,⟨(R (R Z1839 u35 35) u44 44),(R Z7097 u92 92),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,Z2837,(R Z4541 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4857 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1110 94),Z5698,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2078 u72 72),(R Z7754 u92 92),(R Z2078 u72 72),(R Z2078 u72 72)⟩,Z3352⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79),Z5030,(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79),(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79)⟩,⟨(R Z1390 u92 92),(R Z5837 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2401,Z3569⟩,⟨⟨Z615,Z5373,Z615,Z615⟩,⟨(R u1 Z1666 1),Z6887,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u99 Z2651 99),Z3854⟩,⟨⟨(R u65 Z856 65),Z5525,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1864 108),(R Z7192 u92 92),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u64 Z2886 64),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4886 u76 76) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1158 71),(R Z5752 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2128 121),Z3390⟩,⟨⟨(R u65 Z418 65),Z5233,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5862 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2452 u79 79) u127 127),Z3635⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5406,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1741,Z6932,Z1741,Z1741⟩,Z2683,(R Z4044 u76 76)⟩,⟨⟨Z943,(R Z5571 u127 127),Z943,Z943⟩,⟨Z1924,Z7317,Z1924,Z1924⟩,(R u121 Z2961 121),(R (R Z4750 u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4943,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1213 84),Z5791,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u108 (R u99 Z2223 99) 108),Z3449⟩,⟨⟨(R Z487 u76 76),Z5305,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6743,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u121 Z2541 121),Z3708⟩,⟨⟨(R u7 Z714 7),Z5435,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 Z1794 99),Z7045,(R u99 Z1794 99),(R u99 Z1794 99)⟩,Z2757,Z4276⟩,⟨⟨(R u84 Z1009 84),Z5626,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1981 7),(R Z7452 u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3047 121),(R Z4800 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4841 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1075,Z5673,Z1075,Z1075⟩,⟨Z2044,(R Z7650 u92 92),Z2044,Z2044⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z298,(R Z4999 u120 120),Z298,Z298⟩,⟨Z1341,(R Z5820 u120 120),Z1341,Z1341⟩,(R u108 (R Z2293 u76 76) 108),Z3522⟩,⟨⟨Z549,Z5342,Z549,Z549⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z6845 u92 92),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R Z2610 u122 122),Z3799⟩,⟨⟨Z811,(R Z5487 u127 127),Z811,Z811⟩,⟨(R u108 (R u99 Z1849 99) 108),(R Z7129 u92 92),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,Z2851,(R Z4663 u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z4865 u76 76) u120 120),Z35,Z35⟩,⟨(R Z1125 u118 118),(R Z5705 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7766 u92 92),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3359⟩,⟨⟨(R u7 Z338 7),(R Z5041 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1395,(R Z5846 u127 127),Z1395,Z1395⟩,Z2407,Z3575⟩,⟨⟨Z632,(R Z5379 u120 120),Z632,Z632⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6891 u92 92),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u99 Z2659 99),Z3866⟩,⟨⟨Z883,Z5537,Z883,Z883⟩,⟨Z1895,(R Z7217 u92 92),Z1895,Z1895⟩,(R u64 Z2896 64),(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4895 u76 76) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),(R Z5765 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2161 u46 46) u58 58),Z3424⟩,⟨⟨(R u65 Z427 65),(R Z5265 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u94 Z1481 94),(R (R Z5867 u120 120) u127 127),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u64 Z2464 64),Z3661⟩,⟨⟨(R u94 Z681 94),(R Z5411 u127 127),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1752,(R Z6961 u92 92),Z1752,Z1752⟩,Z2695,Z4083⟩,⟨⟨(R u84 Z950 84),(R Z5581 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1937,(R Z7359 u92 92),Z1937,Z1937⟩,Z3018,(R (R Z4783 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4949 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),Z5797,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u99 Z2233 99),Z3469⟩,⟨⟨Z491,(R Z5310 u120 120),Z491,Z491⟩,⟨Z1556,(R Z6754 u92 92),Z1556,Z1556⟩,(R u121 Z2550 121),Z3715⟩,⟨⟨(R u7 Z722 7),Z5448,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 Z1805 99),(R Z7058 u92 92),(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R (R Z2767 u118 118) u125 125),(R Z4311 u127 127)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R Z5631 u127 127),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1993 7),(R Z7512 u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3060 121),(R Z4808 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4846 u76 76) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,Z5685,Z1082,Z1082⟩,⟨Z2053,(R Z7696 u92 92),Z2053,Z2053⟩,Z3318⟩,⟨⟨(R u7 Z310 7),Z5016,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1358,Z5824,Z1358,Z1358⟩,(R (R Z2320 u46 46) u61 61),Z3545⟩,⟨⟨Z557,(R Z5349 u120 120),Z557,Z557⟩,⟨Z1614,Z6860,Z1614,Z1614⟩,Z2620,Z3818⟩,⟨⟨(R u65 Z840 65),Z5494,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z7135 u92 92),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R (R Z2873 u120 120) u127 127),Z4688⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4869 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R Z5714 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z7806,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3376⟩,⟨⟨(R u7 Z342 7),(R (R Z5055 u120 120) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1404,(R Z5852 u127 127),Z1404,Z1404⟩,Z2426,Z3593⟩,⟨⟨Z650,(R Z5389 u127 127),Z650,Z650⟩,⟨Z1712,Z6896,Z1712,Z1712⟩,Z2668,(R Z3975 u76 76)⟩,⟨⟨(R u84 Z903 84),Z5546,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1903,(R Z7255 u92 92),Z1903,Z1903⟩,(R u57 Z2941 57),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4902 u76 76) u120 120) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5776 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 Z2177 108),Z3430⟩,⟨⟨Z436,(R Z5276 u127 127),Z436,Z436⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5871 u127 127),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R u108 Z2498 108),Z3675⟩,⟨⟨Z689,(R (R Z5416 u120 120) u127 127),Z689,Z689⟩,⟨Z1756,(R Z6995 u92 92),Z1756,Z1756⟩,(R u84 Z2707 84),(R Z4119 u127 127)⟩,⟨⟨(R Z969 u67 67),(R Z5595 u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1957,Z7375,Z1957,Z1957⟩,(R u57 Z3022 57),(R Z4788 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4954,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),Z5802,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 Z2271 108),Z3473⟩,⟨⟨Z503,Z5315,Z503,Z503⟩,⟨Z1563,Z6763,Z1563,Z1563⟩,Z2563,Z3754⟩,⟨⟨Z759,Z5458,Z759,Z759⟩,⟨(R u99 (R Z1815 u67 67) 99),Z7068,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,Z2825,Z4383⟩,⟨⟨Z1032,(R Z5642 u127 127),Z1032,Z1032⟩,⟨(R u71 Z2012 71),Z7558,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u108 Z3105 108),(R Z4816 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4850 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5693,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2057,(R Z7739 u92 92),Z2057,Z2057⟩,Z3326⟩,⟨⟨(R u7 Z317 7),Z5021,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1385,Z5833,Z1385,Z1385⟩,(R (R Z2344 u110 110) u125 125),Z3563⟩,⟨⟨(R Z569 u44 44),(R Z5362 u127 127),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1640,Z6881,Z1640,Z1640⟩,(R u99 Z2645 99),Z3830⟩,⟨⟨(R u65 Z849 65),(R Z5502 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1860,Z7149,Z1860,Z1860⟩,(R Z2877 u127 127),(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4876 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),(R Z5742 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z7846,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384⟩,⟨⟨(R u1 Z389 1),Z5206,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1413,(R Z5857 u120 120),Z1413,Z1413⟩,Z2432,Z3611⟩,⟨⟨Z654,(R Z5400 u120 120),Z654,Z654⟩,⟨Z1729,Z6914,Z1729,Z1729⟩,Z2674,(R Z4011 u76 76)⟩,⟨⟨Z917,Z5557,Z917,Z917⟩,⟨Z1919,Z7285,Z1919,Z1919⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4934 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1204 u20 20),(R Z5786 u120 120),(R Z1204 u20 20),(R Z1204 u20 20)⟩,(R (R Z2213 u35 35) u44 44),Z3443⟩,⟨⟨Z456,(R Z5300 u120 120),Z456,Z456⟩,⟨(R u126 (R u94 Z1539 94) 126),Z6731,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,(R u57 Z2512 57),Z3692⟩,⟨⟨(R Z700 u110 110),Z5429,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1760,(R Z7000 u92 92),Z1760,Z1760⟩,Z2719,Z4248⟩,⟨⟨(R u84 Z1002 84),Z5617,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7413 u92 92),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3032 57),(R (R Z4796 u76 76) u120 120)⟩⟩,⟨⟨⟨Z267,Z4960,Z267,Z267⟩,⟨Z1282,Z5809,Z1282,Z1282⟩,(R u108 Z2279 108),Z3498⟩,⟨⟨Z519,Z5320,Z519,Z519⟩,⟨Z1578,(R Z6783 u92 92),Z1578,Z1578⟩,(R (R Z2585 u54 54) u58 58),Z3775⟩,⟨⟨Z777,Z5471,Z777,Z777⟩,⟨Z1830,Z7083,Z1830,Z1830⟩,Z2829,(R Z4457 u120 120)⟩,⟨⟨Z1046,(R (R Z5651 u120 120) u127 127),Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R Z7589 u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3231,(R Z4828 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4837 u76 76) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1072,(R Z5669 u120 120),Z1072,Z1072⟩,⟨Z2038,(R Z7596 u92 92),Z2038,Z2038⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R Z295 u72 72),(R Z4976 u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5816 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u108 (R Z2290 u76 76) 108),Z3506⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5330,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z6839 u92 92),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,Z2602,Z3784⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z5480 u127 127),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u99 Z1845 99),(R Z7108 u92 92),(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2848,Z4595⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4860 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R Z5699 u120 120),Z1114,Z1114⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z7760 u92 92),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,Z3353⟩,⟨⟨(R u7 Z335 7),Z5031,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1391 u92 92),(R Z5840 u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2402,Z3570⟩,⟨⟨Z620,Z5374,Z620,Z620⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6888,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u99 Z2655 99),Z3859⟩,⟨⟨Z859,(R Z5529 u120 120),Z859,Z859⟩,⟨Z1871,Z7199,Z1871,Z1871⟩,(R u64 Z2887 64),(R (R Z4727 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4888 u76 76) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1161 71),Z5753,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2136,Z3413⟩,⟨⟨(R u65 Z421 65),Z5242,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5864,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2453 u79 79) u127 127),Z3641⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5407 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1743,(R Z6936 u92 92),Z1743,Z1743⟩,(R Z2688 u20 20),(R (R Z4048 u76 76) u127 127)⟩,⟨⟨(R u84 Z945 84),(R Z5574 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1925,(R Z7322 u92 92),Z1925,Z1925⟩,(R u121 Z2962 121),(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4944,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1219 84),(R Z5793 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u108 (R u99 Z2224 99) 108),Z3454⟩,⟨⟨(R Z488 u76 76),(R Z5306 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6746,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u121 Z2542 121),Z3710⟩,⟨⟨(R u7 Z716 7),Z5437,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 Z1797 99),Z7048,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2758,Z4279⟩,⟨⟨(R u84 Z1012 84),Z5627,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1986 7),Z7480,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121),(R Z4801 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4842 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z5677 u120 120),Z1076,Z1076⟩,⟨Z2047,(R Z7651 u92 92),Z2047,Z2047⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u7 Z304 7),(R Z5001 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1346,Z5821,Z1346,Z1346⟩,(R u108 (R Z2294 u76 76) 108),Z3524⟩,⟨⟨Z551,Z5343,Z551,Z551⟩,⟨Z1606,(R Z6846 u92 92),Z1606,Z1606⟩,(R (R Z2611 u118 118) u122 122),Z3800⟩,⟨⟨(R u1 Z814 1),Z5489,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1850 99),(R Z7131 u92 92),(R u99 Z1850 99),(R u99 Z1850 99)⟩,Z2863,Z4667⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4866 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R (R Z5706 u120 120) u127 127),Z1129,Z1129⟩,⟨Z2083,(R Z7767 u92 92),Z2083,Z2083⟩,Z3372⟩,⟨⟨(R u7 Z339 7),(R Z5044 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1397,(R Z5849 u127 127),Z1397,Z1397⟩,Z2411,Z3581⟩,⟨⟨(R Z646 u79 79),Z5380,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6892,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2661,Z3868⟩,⟨⟨(R Z887 u20 20),(R Z5539 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1897,(R Z7238 u92 92),Z1897,Z1897⟩,Z2897,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4897 u76 76) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),(R Z5767 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3425⟩,⟨⟨(R u65 Z428 65),(R Z5267 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,(R Z5868 u127 127),Z1484,Z1484⟩,(R u108 Z2485 108),Z3663⟩,⟨⟨Z683,(R Z5412 u120 120),Z683,Z683⟩,⟨Z1753,(R Z6972 u92 92),Z1753,Z1753⟩,(R u84 Z2696 84),Z4084⟩,⟨⟨(R u84 Z952 84),(R Z5584 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7360 u92 92),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z3019 57),(R Z4784 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4950,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5799 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u99 Z2235 99),Z3470⟩,⟨⟨(R Z492 u76 76),(R (R Z5311 u120 120) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1557,Z6759,Z1557,Z1557⟩,(R u121 Z2551 121),Z3716⟩,⟨⟨(R u7 Z723 7),(R Z5451 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1808 99),Z7060,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R (R Z2769 u118 118) u125 125),(R Z4312 u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R Z5635 u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u7 Z1997 7),(R Z7526 u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3071,(R (R Z4810 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4847 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R Z5686 u127 127),Z1088,Z1088⟩,⟨Z2054,Z7724,Z2054,Z2054⟩,Z3319⟩,⟨⟨(R u7 Z312 7),(R Z5018 u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1364,(R Z5825 u120 120),Z1364,Z1364⟩,Z2332,Z3546⟩,⟨⟨Z558,(R Z5351 u127 127),Z558,Z558⟩,⟨Z1623,Z6869,Z1623,Z1623⟩,(R Z2634 u35 35),Z3823⟩,⟨⟨(R u65 Z843 65),(R Z5496 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1854 99),(R Z7136 u92 92),(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R Z2874 u120 120),(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4872 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),Z5723,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z7809,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3378⟩,⟨⟨(R u7 Z343 7),(R Z5056 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1406,(R Z5854 u120 120),Z1406,Z1406⟩,Z2427,Z3595⟩,⟨⟨(R Z651 u79 79),Z5393,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1723,Z6898,Z1723,Z1723⟩,Z2669,(R Z3976 u76 76)⟩,⟨⟨(R u84 Z905 84),(R Z5548 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1905,(R Z7256 u92 92),Z1905,Z1905⟩,(R u57 Z2945 57),(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4903 u76 76) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5778 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2187 u110 110) u122 122),Z3433⟩,⟨⟨Z440,Z5283,Z440,Z440⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5872 u120 120) u127 127),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R Z2504 u110 110) u128 128),Z3689⟩,⟨⟨(R u94 Z690 94),(R Z5417 u127 127),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1757,(R Z6996 u92 92),Z1757,Z1757⟩,(R u84 Z2708 84),Z4201⟩,⟨⟨(R u84 Z997 84),(R Z5597 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1963,Z7389,Z1963,Z1963⟩,(R u57 Z3029 57),(R Z4791 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4956,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5804 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 Z2273 108),Z3475⟩,⟨⟨Z514,Z5317,Z514,Z514⟩,⟨Z1564,Z6771,Z1564,Z1564⟩,Z2576,Z3756⟩,⟨⟨Z770,Z5465,Z770,Z770⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z7072 u92 92),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,Z2826,Z4392⟩,⟨⟨Z1034,(R Z5644 u120 120),Z1034,Z1034⟩,⟨(R u71 Z2013 71),(R Z7568 u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z4823 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4852 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R Z5695 u120 120),Z1103,Z1103⟩,⟨Z2058,(R Z7742 u92 92),Z2058,Z2058⟩,Z3328⟩,⟨⟨(R u71 Z325 71),(R Z5026 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1387,(R Z5834 u127 127),Z1387,Z1387⟩,(R (R Z2345 u110 110) u125 125),Z3564⟩,⟨⟨(R Z572 u44 44),(R Z5370 u120 120),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R u94 Z1646 94),Z6884,(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2646,Z3833⟩,⟨⟨(R u65 Z851 65),(R Z5506 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1861 108),Z7158,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u64 Z2883 64),Z4716⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4877 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),Z5748,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2121 121),Z3385⟩,⟨⟨(R u1 Z392 1),Z5217,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1419 u20 20),(R Z5859 u127 127),(R Z1419 u20 20),(R Z1419 u20 20)⟩,Z2438,Z3613⟩,⟨⟨Z657,(R Z5402 u127 127),Z657,Z657⟩,⟨Z1734,Z6918,Z1734,Z1734⟩,Z2677,(R Z4012 u76 76)⟩,⟨⟨(R Z938 u20 20),(R Z5563 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1920,Z7293,Z1920,Z1920⟩,(R u121 Z2955 121),(R Z4746 u76 76)⟩⟩,⟨⟨⟨Z163,Z4937,Z163,Z163⟩,⟨(R Z1205 u20 20),(R (R Z5787 u120 120) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u108 (R u99 Z2217 99) 108),Z3445⟩,⟨⟨Z459,Z5301,Z459,Z459⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6733,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R u57 Z2518 57),Z3694⟩,⟨⟨(R u7 Z707 7),Z5431,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,Z7028,Z1761,Z1761⟩,Z2735,Z4264⟩,⟨⟨(R u84 Z1003 84),(R Z5622 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7448 u92 92),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z3033 57),(R Z4797 u76 76)⟩⟩,⟨⟨⟨Z268,Z4961,Z268,Z268⟩,⟨Z1288,(R Z5810 u127 127),Z1288,Z1288⟩,(R u108 Z2280 108),Z3500⟩,⟨⟨Z535,Z5321,Z535,Z535⟩,⟨Z1579,Z6790,Z1579,Z1579⟩,(R (R Z2586 u54 54) u58 58),Z3776⟩,⟨⟨Z779,(R Z5472 u127 127),Z779,Z779⟩,⟨Z1831,Z7084,Z1831,Z1831⟩,Z2830,(R Z4459 u120 120)⟩,⟨⟨Z1049,(R Z5652 u127 127),Z1049,Z1049⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7591 u92 92),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u64 (R u62 Z3265 62) 64),(R Z4830 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4838 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1073,(R Z5671 u127 127),Z1073,Z1073⟩,⟨Z2041,(R Z7633 u92 92),Z2041,Z2041⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R Z296 u72 72),Z4981,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5817,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u108 (R Z2291 u76 76) 108),Z3517⟩,⟨⟨Z547,(R Z5337 u120 120),Z547,Z547⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z6840 u92 92),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,(R (R Z2607 u118 118) u122 122),Z3786⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z5481,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z7118 u92 92),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,Z2849,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4862 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1116 94),Z5700,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z7761 u92 92),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,Z3355⟩,⟨⟨(R u7 Z336 7),(R Z5033 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1392 u92 92),Z5841,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2404,Z3572⟩,⟨⟨Z621,Z5376,Z621,Z621⟩,⟨(R u65 Z1692 65),Z6889,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u99 Z2656 99),Z3861⟩,⟨⟨Z864,Z5530,Z864,Z864⟩,⟨Z1893,Z7200,Z1893,Z1893⟩,Z2888,(R (R Z4728 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4891 u76 76) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),(R Z5758 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3415⟩,⟨⟨(R u65 Z422 65),(R Z5255 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5865 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2454,Z3656⟩,⟨⟨Z679,(R Z5409 u120 120),Z679,Z679⟩,⟨Z1746,Z6938,Z1746,Z1746⟩,(R Z2689 u20 20),Z4060⟩,⟨⟨(R u84 Z947 84),(R Z5576 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,Z7342,Z1928,Z1928⟩,(R u121 Z2963 121),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z4946,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R Z1232 u72 72) u120 120),Z5794,(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,(R u99 Z2226 99),Z3456⟩,⟨⟨(R Z489 u76 76),(R Z5307 u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1553,Z6749,Z1553,Z1553⟩,(R u121 Z2544 121),Z3712⟩,⟨⟨(R u7 Z719 7),Z5438,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 Z1799 99),Z7050,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2761,(R Z4303 u120 120)⟩,⟨⟨(R u84 Z1015 84),(R Z5629 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1987 7),(R Z7491 u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3058 121),(R Z4803 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4843 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R Z5679 u127 127),Z1077,Z1077⟩,⟨Z2048,(R Z7692 u92 92),Z2048,Z2048⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u7 Z305 7),Z5013,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1347,(R Z5822 u127 127),Z1347,Z1347⟩,Z2295,Z3531⟩,⟨⟨Z552,Z5344,Z552,Z552⟩,⟨Z1611,(R Z6847 u92 92),Z1611,Z1611⟩,(R (R Z2612 u118 118) u122 122),Z3801⟩,⟨⟨(R u1 Z817 1),(R Z5491 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1851 99),(R Z7132 u92 92),(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2864,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4867 u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),(R Z5707 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z7768 u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373⟩,⟨⟨(R u7 Z340 7),(R Z5046 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1398,(R Z5850 u120 120),Z1398,Z1398⟩,Z2413,Z3582⟩,⟨⟨(R Z647 u79 79),(R Z5381 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1703 65),Z6893,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2666,Z3875⟩,⟨⟨(R Z888 u20 20),Z5540,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1899,(R Z7252 u92 92),Z1899,Z1899⟩,(R u64 Z2898 64),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4898 u76 76) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R Z5771 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u108 Z2164 108),Z3427⟩,⟨⟨(R u65 Z430 65),(R Z5274 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R Z5869 u120 120),Z1487,Z1487⟩,(R u108 Z2487 108),Z3665⟩,⟨⟨(R u94 Z684 94),(R Z5414 u127 127),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1754,(R Z6982 u92 92),Z1754,Z1754⟩,(R u84 Z2701 84),Z4092⟩,⟨⟨Z958,(R (R Z5585 u120 120) u127 127),Z958,Z958⟩,⟨Z1951,(R Z7361 u92 92),Z1951,Z1951⟩,(R u57 Z3020 57),(R Z4785 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4951 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),Z5800,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u108 Z2269 108),Z3471⟩,⟨⟨Z493,(R Z5312 u127 127),Z493,Z493⟩,⟨Z1558,Z6761,Z1558,Z1558⟩,Z2556,Z3718⟩,⟨⟨(R u7 Z725 7),Z5452,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z7065,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R (R Z2770 u118 118) u125 125),Z4343⟩,⟨⟨(R (R u84 Z1021 84) u92 92),(R Z5637 u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u71 Z2007 71),(R Z7529 u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u64 Z3089 64),(R (R Z4812 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4848 u76 76) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5690 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2055,(R Z7733 u92 92),Z2055,Z2055⟩,Z3322⟩,⟨⟨(R u7 Z314 7),Z5019,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1378,(R Z5827 u127 127),Z1378,Z1378⟩,Z2336,Z3547⟩,⟨⟨Z560,Z5353,Z560,Z560⟩,⟨(R u94 Z1634 94),Z6872,(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2635,Z3824⟩,⟨⟨(R u65 Z845 65),(R Z5498 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,Z7143,Z1857,Z1857⟩,(R (R Z2875 u120 120) u127 127),(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4873 u76 76) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),Z5738,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z7815,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3380⟩,⟨⟨(R u7 Z344 7),Z5198,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1407,Z5855,Z1407,Z1407⟩,Z2428,Z3609⟩,⟨⟨Z652,(R Z5394 u120 120),Z652,Z652⟩,⟨Z1724,Z6899,Z1724,Z1724⟩,Z2671,(R Z3988 u76 76)⟩,⟨⟨(R u84 Z906 84),Z5549,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1911,Z7267,Z1911,Z1911⟩,(R u57 Z2946 57),(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R Z5780 u120 120),Z1182,Z1182⟩,Z2189,Z3437⟩,⟨⟨Z452,(R Z5284 u127 127),Z452,Z452⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6713,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2507,Z3690⟩,⟨⟨(R u94 Z692 94),Z5424,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1758,(R Z6998 u92 92),Z1758,Z1758⟩,(R u84 Z2712 84),Z4227⟩,⟨⟨(R u84 Z999 84),(R Z5614 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7390,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3030 57),(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4958,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5806 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u108 Z2274 108),Z3489⟩,⟨⟨Z515,Z5318,Z515,Z515⟩,⟨Z1566,Z6774,Z1566,Z1566⟩,(R (R Z2581 u54 54) u58 58),Z3757⟩,⟨⟨Z771,Z5468,Z771,Z771⟩,⟨(R u99 (R Z1817 u67 67) 99),Z7074,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,Z2827,(R Z4412 u120 120)⟩,⟨⟨Z1038,(R Z5646 u127 127),Z1038,Z1038⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7578 u92 92),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u64 Z3220 64),(R (R Z4825 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4853 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z5696,Z1105,Z1105⟩,⟨Z2061,(R Z7743 u92 92),Z2061,Z2061⟩,Z3337⟩,⟨⟨(R u71 Z326 71),Z5027,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1388 u92 92),(R Z5835 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2346 u110 110) u125 125),Z3566⟩,⟨⟨Z599,Z5371,Z599,Z599⟩,⟨(R (R Z1657 u92 92) u128 128),Z6885,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,(R u99 Z2647 99),Z3840⟩,⟨⟨(R u65 Z853 65),(R (R Z5507 u120 120) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1862 108),Z7164,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2884,(R Z4721 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4880 u76 76) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1148 7),(R Z5750 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2125 121),Z3386⟩,⟨⟨(R u1 Z398 1),(R Z5219 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z5860 u120 120),Z1447,Z1447⟩,(R Z2449 u79 79),Z3620⟩,⟨⟨Z663,Z5403,Z663,Z663⟩,⟨Z1735,(R Z6922 u92 92),Z1735,Z1735⟩,Z2678,(R Z4015 u76 76)⟩,⟨⟨(R Z940 u20 20),(R Z5565 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1921,(R Z7297 u92 92),Z1921,Z1921⟩,(R u121 Z2956 121),(R (R Z4748 u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4939,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1207 u20 20),(R Z5788 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u108 (R u99 Z2220 99) 108),Z3446⟩,⟨⟨Z462,(R Z5302 u127 127),Z462,Z462⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z6738 u92 92),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,(R u121 Z2535 121),Z3696⟩,⟨⟨(R u7 Z710 7),Z5433,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,Z7038,Z1762,Z1762⟩,(R (R Z2740 u54 54) u61 61),Z4272⟩,⟨⟨(R u84 Z1006 84),(R Z5624 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7450 u92 92),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z3034 57),(R (R Z4798 u76 76) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z4963 u120 120),Z269,Z269⟩,⟨Z1302,(R Z5813 u127 127),Z1302,Z1302⟩,(R u108 Z2282 108),Z3501⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5322,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1580,Z6791,Z1580,Z1580⟩,Z2589,Z3780⟩,⟨⟨Z780,Z5476,Z780,Z780⟩,⟨Z1834,(R Z7085 u92 92),Z1834,Z1834⟩,Z2833,Z4464⟩,⟨⟨Z1058,Z5656,Z1058,Z1058⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7592 u92 92),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u64 (R u62 Z3266 62) 64),(R Z4832 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22217 ok22217)
