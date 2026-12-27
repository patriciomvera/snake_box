import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s10596 : Store4 := (node (node (node (node (node (lf 548869) (lf 135255904018630) (lf 126452293746778) (lf 548869)) (node (lf 117657878806662) (lf 3252619) (lf 16844619808) (lf 117657878806662)) (node (lf 169328347856932) (lf 9329115160) (lf 765693306419363860) (lf 169328347856932)) (node (lf 15101190345) (lf 125352379449388) (lf 15101190345) (lf 15101190345))) (node (node (lf 10000375941) (lf 1957999) (lf 126451891175526) (lf 10000375941)) (node (lf 85232590957989897410068490) (lf 3178785) (lf 138002265882662) (lf 85232590957989897410068490)) (node (lf 125907840344261) (lf 954865384912748602) (lf 125907840344261) (lf 125907840344261)) (node (lf 1761367) (lf 125351842578484) (lf 1761367) (lf 1761367))) (node (node (lf 1400971) (lf 2056439) (lf 138003608223752) (lf 1400971)) (node (lf 6375596059) (lf 3195211) (lf 1130512371275055172) (lf 6375596059)) (node (lf 58829979623499) (lf 126452897923174) (lf 58829979623499) (lf 58829979623499)) (node (lf 15101304989) (lf 8053932086) (lf 15101304989) (lf 15101304989))) (node (node (lf 10403094675) (lf 2056379) (lf 137998775926806) (lf 10403094675)) (node (lf 12483649674) (lf 3539301) (lf 5682263784414951669772) (lf 12483649674)) (node (lf 5302214727) (lf 85769960456220) (lf 5302214727) (lf 5302214727)) (node (lf 15369789603) (lf 1026930674659786824) (lf 15369789603) (lf 15369789603)))) (node (node (node (lf 1138821) (lf 57731273498697) (lf 8456699994) (lf 1138821)) (node (lf 48929945346069) (lf 3227913) (lf 138001997414432) (lf 48929945346069)) (node (lf 34638576050203) (lf 85771236081692) (lf 84664811520026) (lf 34638576050203)) (node (lf 6107603027) (lf 8456585260) (lf 6107603027) (lf 6107603027))) (node (node (lf 188423) (lf 69826438324327) (lf 8456634474) (lf 188423)) (node (lf 18143888236557) (lf 3195179) (lf 138000118300714) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 1035930177937129530) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 999917328870719638) (lf 8053932084) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 81000833945388945089052676) (lf 2056403) (lf 1130496974353940492) (lf 81000833945388945089052676)) (node (lf 10625756950164884619280) (lf 3424597) (lf 1130514570432561222) (lf 10625756950164884619280)) (node (lf 927853687049044106) (lf 9060728952) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1826911) (lf 8456699958) (lf 1826911) (lf 1826911))) (node (node (lf 46731190542357) (lf 137455329968348) (lf 137998776336406) (lf 46731190542357)) (node (lf 164929764360204) (lf 3482023) (lf 693631310576697356) (lf 164929764360204)) (node (lf 7449731143) (lf 837755301054070812) (lf 7449731143) (lf 7449731143)) (node (lf 1603338648727093284) (lf 109959619412040) (lf 1603338648727093284) (lf 1603338648727093284)))) (node (node (node (lf 1204363) (lf 66528037642341) (lf 1035953266137808996) (lf 1204363)) (node (lf 18143619751945) (lf 3244303) (lf 138004682096672) (lf 18143619751945)) (node (lf 1597507) (lf 116557561364524) (lf 1597507) (lf 1597507)) (node (lf 14295916691) (lf 7113982004) (lf 14295916691) (lf 14295916691))) (node (node (lf 9739988966106397196292) (lf 16040902862) (lf 137999044263944) (lf 9739988966106397196292)) (node (lf 86321998758028) (lf 3424565) (lf 1130525563669954602) (lf 86321998758028)) (node (lf 127008023060679) (lf 102263642112058) (lf 127008023060679) (lf 127008023060679)) (node (lf 66526426865737) (lf 8456699956) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 1695883) (lf 2007269) (lf 1130534357749841932) (lf 1695883)) (node (lf 55528894341157) (lf 3424599) (lf 138002265997386) (lf 55528894341157)) (node (lf 1679437) (lf 8053489688) (lf 1679437) (lf 1679437)) (node (lf 15034212558) (lf 1035930175990972474) (lf 15034212558) (lf 15034212558))) (node (node (lf 117108525670533) (lf 1040505) (lf 137999044362266) (lf 117108525670533)) (node (lf 4228243495) (lf 3187075) (lf 76971719819276) (lf 4228243495)) (node (lf 1827023) (lf 1035913683316555804) (lf 1827023) (lf 1827023)) (node (lf 134156258156740) (lf 112158642733132) (lf 134156258156740) (lf 134156258156740)))) (node (node (node (lf 7158066364012550996100) (lf 61030076604459) (lf 125352379547748) (lf 7158066364012550996100)) (node (lf 50029725442067) (lf 3227927) (lf 138004682096676) (lf 50029725442067)) (node (lf 1613893) (lf 9329115180) (lf 1613893) (lf 1613893)) (node (lf 1098999269653364932) (lf 116556688949300) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 352267) (lf 2023669) (lf 16844832776) (lf 352267)) (node (lf 2214846491) (lf 3391803) (lf 16845045822) (lf 2214846491)) (node (lf 48933166964745) (lf 9329000538) (lf 48933166964745) (lf 48933166964745)) (node (lf 1558297154224275530) (lf 7114276918) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 2214731785) (lf 7986667575) (lf 1130534358286712852) (lf 2214731785)) (node (lf 32438747504683) (lf 3277151) (lf 138004682096728) (lf 32438747504683)) (node (lf 13758980237) (lf 8456585240) (lf 13758980237) (lf 13758980237)) (node (lf 6913040483) (lf 102263038017594) (lf 6913040483) (lf 6913040483))) (node (node (lf 84022336846697872777953286) (lf 991329) (lf 1130512368456482842) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 85771235328024) (lf 693635708891643924) (lf 3959857203)) (node (lf 16040714443) (lf 7516618796) (lf 16040714443) (lf 16040714443)) (node (lf 61029808136231) (lf 117655798153302) (lf 61029808136231) (lf 61029808136231))))) (node (node (node (node (lf 548883) (lf 1108016365720846534) (lf 8456585306) (lf 548883)) (node (lf 14362534022) (lf 3318163) (lf 16844636192) (lf 14362534022)) (node (lf 169328347856916) (lf 85771235459100) (lf 765694402843901974) (lf 169328347856916)) (node (lf 15101173961) (lf 126451891093548) (lf 15101173961) (lf 15101173961))) (node (node (lf 13221601413) (lf 62129856929895) (lf 126452293828710) (lf 13221601413)) (node (lf 102264984453258) (lf 3244321) (lf 16845045798) (lf 102264984453258)) (node (lf 125908377215173) (lf 963872584167505978) (lf 125908377215173) (lf 125908377215173)) (node (lf 52232775721031) (lf 125352379449396) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 1663115) (lf 2023651) (lf 138004682096648) (lf 1663115)) (node (lf 4228112407) (lf 3391821) (lf 1130525565414785092) (lf 4228112407)) (node (lf 58829979639883) (lf 126452293746699) (lf 58829979639883) (lf 58829979639883)) (node (lf 14832804045) (lf 8456585270) (lf 14832804045) (lf 14832804045))) (node (node (lf 10403111059) (lf 2056429) (lf 1130496975025029142) (lf 10403111059)) (node (lf 102266058326154) (lf 3391851) (lf 6272559594774731063308) (lf 102266058326154)) (node (lf 6375989323) (lf 85770363109404) (lf 6375989323) (lf 6375989323)) (node (lf 1876069) (lf 1035937872975020104) (lf 1876069) (lf 1876069)))) (node (node (node (lf 1204359) (lf 66528037642343) (lf 123153356292192) (lf 1204359)) (node (lf 18143619768329) (lf 3178765) (lf 138002265882656) (lf 18143619768329)) (node (lf 1414164371814629418) (lf 9328558124) (lf 765696601867157530) (lf 1414164371814629418)) (node (lf 6107619411) (lf 8053981228) (lf 6107619411) (lf 6107619411))) (node (node (lf 319495) (lf 69826438324303) (lf 8456700010) (lf 319495)) (node (lf 15944730714125) (lf 3457325) (lf 1130512369530224682) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 102263641948218) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108003719927611542) (lf 8456585268) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 112159649513604) (lf 2056371) (lf 1130512367516958732) (lf 112159649513604)) (node (lf 1335331) (lf 3490133) (lf 138001997561926) (lf 1335331)) (node (lf 113263389532298) (lf 85769960259608) (lf 113263389532298) (lf 113263389532298)) (node (lf 69825364451415) (lf 1035930175722438714) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 46732801155093) (lf 8523735103) (lf 1130525562327777302) (lf 46732801155093)) (node (lf 3154468903) (lf 3252619) (lf 6272586616372495335436) (lf 3154468903)) (node (lf 7449862223) (lf 900805693421453340) (lf 7449862223) (lf 7449862223)) (node (lf 134156258156770) (lf 109959619477576) (lf 134156258156770) (lf 134156258156770)))) (node (node (node (lf 1335443) (lf 62129454227529) (lf 1035953266674679908) (lf 1335443)) (node (lf 48930482233365) (lf 3260687) (lf 16844832804) (lf 48930482233365)) (node (lf 5033746499) (lf 117657073008684) (lf 5033746499) (lf 5033746499)) (node (lf 14430134419) (lf 102262098051124) (lf 14430134419) (lf 14430134419))) (node (node (lf 9740205138888510980100) (lf 974931) (lf 16844587016) (lf 9740205138888510980100)) (node (lf 120956816408724) (lf 3473717) (lf 1130534359763107882) (lf 120956816408724)) (node (lf 8486430125394151096454) (lf 102263910547514) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66526426865689) (lf 1035930175722176566) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 1695879) (lf 2007253) (lf 137998641692692) (lf 1695879)) (node (lf 10846928735012479320070) (lf 3359067) (lf 1130525565817438282) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 8456142872) (lf 42336231399437) (lf 42336231399437)) (node (lf 14967029966) (lf 1035930177333149754) (lf 14967029966) (lf 14967029966))) (node (node (lf 85771907383428) (lf 1040497) (lf 1130496975293464602) (lf 85771907383428)) (node (lf 7449468967) (lf 3219847) (lf 5682272796012252938260) (lf 7449468967)) (node (lf 1958095) (lf 85769960947740) (lf 1958095) (lf 1958095)) (node (lf 1892455) (lf 116556286525524) (lf 1892455) (lf 1892455)))) (node (node (node (lf 872488965) (lf 1630363545429098570) (lf 125352782200932) (lf 872488965)) (node (lf 50031738724379) (lf 3293463) (lf 138000118136870) (lf 50031738724379)) (node (lf 55531042054213) (lf 102263909990452) (lf 55531042054213) (lf 55531042054213)) (node (lf 1098999269653364884) (lf 117655261069364) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 614411) (lf 2056437) (lf 138001997414408) (lf 614411)) (node (lf 2214846487) (lf 3547567) (lf 138003608223806) (lf 2214846487)) (node (lf 57729259986953) (lf 9329115226) (lf 57729259986953) (lf 57729259986953)) (node (lf 1558295504352788506) (lf 8456454198) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1204243) (lf 16577781975) (lf 1130488178931875862) (lf 1204243)) (node (lf 58827831877675) (lf 3318163) (lf 1130534363252768862) (lf 58827831877675)) (node (lf 112713566560397) (lf 8053981208) (lf 112713566560397) (lf 112713566560397)) (node (lf 7181475939) (lf 8486529204579442917448) (lf 7181475939) (lf 7181475939))) (node (node (lf 84023517438318590189256710) (lf 925793) (lf 1130514567479771162) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 9328492568) (lf 6272586620770541846548) (lf 3959873587)) (node (lf 14966972615) (lf 7113981996) (lf 14966972615) (lf 14966972615)) (node (lf 135255904018658) (lf 117656200806486) (lf 135255904018658) (lf 135255904018658))))) (node (node (node (node (lf 548899) (lf 62129454243941) (lf 8053981274) (lf 548899)) (node (lf 18143619768341) (lf 3449251) (lf 138000118136864) (lf 18143619768341)) (node (lf 169328347742228) (lf 837755301926486044) (lf 909809593067241494) (lf 169328347742228)) (node (lf 13826097352) (lf 7517061164) (lf 13826097352) (lf 13826097352))) (node (node (lf 13221666949) (lf 69826572574827) (lf 126452293894246) (lf 13221666949)) (node (lf 1286173) (lf 3227943) (lf 138003608223782) (lf 1286173)) (node (lf 125908377247941) (lf 102263910252602) (lf 125908377247941) (lf 125908377247941)) (node (lf 103367511432038939215151126) (lf 126451354222644) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 1155085) (lf 2023635) (lf 1130488178260787212) (lf 1155085)) (node (lf 6375858207) (lf 3457357) (lf 138001863475268) (lf 6375858207)) (node (lf 58829979607107) (lf 9060679792) (lf 58829979607107) (lf 58829979607107)) (node (lf 14832803997) (lf 8053981238) (lf 14832803997) (lf 14832803997))) (node (node (lf 1220629) (lf 2056413) (lf 137998776123414) (lf 1220629)) (node (lf 102266058326154) (lf 3457387) (lf 666609714825691148) (lf 102266058326154)) (node (lf 7449731147) (lf 7379535384781250838556) (lf 7449731147) (lf 7449731147)) (node (lf 1603338648727339044) (lf 1035937873511891016) (lf 1603338648727339044) (lf 1603338648727339044)))) (node (node (node (lf 1335431) (lf 62129454243913) (lf 123153758945376) (lf 1335431)) (node (lf 48930482233367) (lf 3162383) (lf 16845045792) (lf 48930482233367)) (node (lf 137451504222362) (lf 9328574508) (lf 93464394285088) (lf 137451504222362)) (node (lf 14430150867) (lf 8456634412) (lf 14430150867) (lf 14430150867))) (node (node (lf 1237127) (lf 1958118) (lf 8456700016) (lf 1237127)) (node (lf 18143888187405) (lf 3375413) (lf 1130514568553513002) (lf 18143888187405)) (node (lf 98531217821735768226848774) (lf 102263910383674) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108007568553853078) (lf 8053981236) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 112160656171146) (lf 1859795) (lf 1130514566540247052) (lf 112160656171146)) (node (lf 2617548835) (lf 3539285) (lf 1130525565549002822) (lf 2617548835)) (node (lf 112163810721930) (lf 85770362912792) (lf 112163810721930) (lf 112163810721930)) (node (lf 105785658223678075989245982) (lf 102261695660090) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 46732801187861) (lf 8523604031) (lf 1130534358420930582) (lf 46732801187861)) (node (lf 4228243499) (lf 3408249) (lf 765688905285763084) (lf 4228243499)) (node (lf 1695947) (lf 954848890963263516) (lf 1695947) (lf 1695947)) (node (lf 134155788370116) (lf 112158240014412) (lf 134155788370116) (lf 134155788370116)))) (node (node (node (lf 1597587) (lf 66527500738633) (lf 1035953267077333092) (lf 1597587)) (node (lf 48930482233353) (lf 3293455) (lf 138001997414436) (lf 48930482233353)) (node (lf 13624713411) (lf 9328869420) (lf 13624713411) (lf 13624713411)) (node (lf 1531272257522515988) (lf 112157702848564) (lf 1531272257522515988) (lf 1531272257522515988))) (node (node (lf 9740205143287027277830) (lf 974899) (lf 16844636168) (lf 9740205143287027277830)) (node (lf 120956816408716) (lf 3506485) (lf 138001997414462) (lf 120956816408716)) (node (lf 1646665) (lf 126452897726554) (lf 1646665) (lf 1646665)) (node (lf 66526426767385) (lf 102261695397942) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 13825556614) (lf 8523817079) (lf 1130496974890811412) (lf 13825556614)) (node (lf 10847144907794593103878) (lf 3391835) (lf 138002266128458) (lf 10847144907794593103878)) (node (lf 182524098199564) (lf 116556286296088) (lf 182524098199564) (lf 182524098199564)) (node (lf 1843297) (lf 102262635315258) (lf 1843297) (lf 1843297))) (node (node (lf 116558232961156) (lf 1040481) (lf 137999044558874) (lf 116558232961156)) (node (lf 7449600047) (lf 3416479) (lf 6272568606372032331796) (lf 7449600047)) (node (lf 13893198023) (lf 85770363600924) (lf 13893198023) (lf 13893198023)) (node (lf 61029942616135) (lf 116556689178708) (lf 61029942616135) (lf 61029942616135)))) (node (node (node (lf 2483101701) (lf 15906676941) (lf 125352782266468) (lf 2483101701)) (node (lf 50031738740763) (lf 3195163) (lf 16844832806) (lf 50031738740763)) (node (lf 55531042086981) (lf 9329115188) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003002017000365523092) (lf 7516930100) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 1155211) (lf 2007267) (lf 138002265882632) (lf 1155211)) (node (lf 2080595991) (lf 3227975) (lf 16845176894) (lf 2080595991)) (node (lf 48933166948361) (lf 9060728922) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101305045) (lf 125351439925302) (lf 15101305045) (lf 15101305045))) (node (node (lf 1812127763) (lf 8121032793) (lf 137998775877654) (lf 1812127763)) (node (lf 90067113590792198824411146) (lf 3514795) (lf 138004682096744) (lf 90067113590792198824411146)) (node (lf 13758931085) (lf 8456634392) (lf 13758931085) (lf 13758931085)) (node (lf 7181492323) (lf 1026930673720262728) (lf 7181492323) (lf 7181492323))) (node (node (lf 84023517546408279781031942) (lf 3187075) (lf 1130525562596212762) (lf 84023517546408279781031942)) (node (lf 12550824099) (lf 102263909990424) (lf 765693303332274196) (lf 12550824099)) (node (lf 16040714439) (lf 102261695397932) (lf 16040714439) (lf 16040714439)) (node (lf 130857387704518) (lf 126450951569498) (lf 130857387704518) (lf 130857387704518))))) (node (node (node (node (lf 77978150488493595035746308) (lf 66527500755045) (lf 8456634458) (lf 77978150488493595035746308)) (node (lf 13745439023113) (lf 3178761) (lf 16844832800) (lf 13745439023113)) (node (lf 34638307581975) (lf 85771235967004) (lf 765694405930991638) (lf 34638307581975)) (node (lf 1728595) (lf 8053932076) (lf 1728595) (lf 1728595))) (node (node (lf 73735) (lf 69826572574823) (lf 8053981290) (lf 73735)) (node (lf 18143888236565) (lf 3309863) (lf 138004682096678) (lf 18143888236565)) (node (lf 1630279) (lf 1008908580441292858) (lf 1630279) (lf 1630279)) (node (lf 122609976533143) (lf 126451891093556) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 42334217805837) (lf 2056419) (lf 137998104789004) (lf 42334217805837)) (node (lf 10625473221738958618640) (lf 3391829) (lf 1130534361507938372) (lf 10625473221738958618640)) (node (lf 99739700883462732043010058) (lf 9060728944) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 14832738461) (lf 8456634422) (lf 14832738461) (lf 14832738461))) (node (node (lf 29139004497941) (lf 1941725) (lf 1130514567211335702) (lf 29139004497941)) (node (lf 24741897609229) (lf 3285391) (lf 5682272791614206427148) (lf 24741897609229)) (node (lf 6375989319) (lf 837755300114546716) (lf 6375989319) (lf 6375989319)) (node (lf 1603336999258325028) (lf 109959216758856) (lf 1603336999258325028) (lf 1603336999258325028)))) (node (node (node (lf 1597575) (lf 66527500755017) (lf 123153759010912) (lf 1597575)) (node (lf 48929945346057) (lf 3211535) (lf 138003608223776) (lf 48929945346057)) (node (lf 69823216705591) (lf 102263909990444) (lf 69823216705591) (lf 69823216705591)) (node (lf 14295916739) (lf 8456699948) (lf 14295916739) (lf 14295916739))) (node (node (lf 1630343) (lf 1958094) (lf 137998775795720) (lf 1630343)) (node (lf 1279038238836817932) (lf 3391797) (lf 138000118513706) (lf 1279038238836817932)) (node (lf 98531217821735768159698950) (lf 102263910498362) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66526426882073) (lf 8456634420) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 81605370723245044590002182) (lf 9224480056518695862450) (lf 1130525561656688652) (lf 81605370723245044590002182)) (node (lf 2886000675) (lf 3359063) (lf 1130534361642156102) (lf 2886000675)) (node (lf 113263322349706) (lf 7516618776) (lf 113263322349706) (lf 113263322349706)) (node (lf 123710025162959) (lf 102263037837370) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 117108525670547) (lf 69826438225983) (lf 137999044345882) (lf 117108525670547)) (node (lf 7449468971) (lf 3449251) (lf 76969974956044) (lf 7449468971)) (node (lf 1695943) (lf 954848891365916700) (lf 1695943) (lf 1695943)) (node (lf 1099008066820260036) (lf 112158642667596) (lf 1099008066820260036) (lf 1099008066820260036)))) (node (node (node (lf 1597603) (lf 66528037642313) (lf 125352782151780) (lf 1597603)) (node (lf 1269787) (lf 3162391) (lf 138002265882660) (lf 1269787)) (node (lf 13624729795) (lf 123154631229484) (lf 13624729795) (lf 13624729795)) (node (lf 1531272257522401300) (lf 116556286296116) (lf 1531272257522401300) (lf 1531272257522401300))) (node (node (lf 221195) (lf 679987) (lf 138000118136840) (lf 221195)) (node (lf 120956816359564) (lf 3522869) (lf 138002265882686) (lf 120956816359564)) (node (lf 40136939708425) (lf 126453166162010) (lf 40136939708425) (lf 40136939708425)) (node (lf 52232909840411) (lf 102263037575222) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1140957193) (lf 8121147447) (lf 1130514567077117972) (lf 1140957193)) (node (lf 88859811120685952352403462) (lf 3440987) (lf 1130534361910591562) (lf 88859811120685952352403462)) (node (lf 13758980293) (lf 116556688949272) (lf 13758980293) (lf 13758980293)) (node (lf 15101313244) (lf 102263037968442) (lf 15101313244) (lf 15101313244))) (node (node (lf 47832447000599) (lf 991345) (lf 1130511268944838682) (lf 47832447000599)) (node (lf 3691421747) (lf 3383707) (lf 7453160227091591118868) (lf 3691421747)) (node (lf 14966972619) (lf 85770363666460) (lf 14966972619) (lf 14966972619)) (node (lf 57731273252903) (lf 116556689244244) (lf 57731273252903) (lf 57731273252903)))) (node (node (node (lf 4630585349) (lf 15906668748) (lf 126451891126374) (lf 4630585349)) (node (lf 85232590957989897477251082) (lf 3440925) (lf 138001997414438) (lf 85232590957989897477251082)) (node (lf 125908377182403) (lf 102263909990454) (lf 125908377182403) (lf 125908377182403)) (node (lf 1098999269653250196) (lf 1035953265466703924) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 1269899) (lf 2007251) (lf 16845045768) (lf 1269899)) (node (lf 4228112411) (lf 3293511) (lf 138004682096702) (lf 4228112411)) (node (lf 1663051) (lf 9329164378) (lf 1663051) (lf 1663051)) (node (lf 15101305037) (lf 126452293746742) (lf 15101305037) (lf 15101305037))) (node (node (lf 10134659219) (lf 1693419988264484952) (lf 137998775910422) (lf 10134659219)) (node (lf 90068884532267569981440010) (lf 3457381) (lf 909809593067159560) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 8456699928) (lf 1695823) (lf 1695823)) (node (lf 15504023779) (lf 1026930674257133640) (lf 15504023779) (lf 15504023779))) (node (node (lf 10134634630) (lf 3195139) (lf 1130534358689366042) (lf 10134634630)) (node (lf 12550824083) (lf 9329000472) (lf 81368021467156) (lf 12550824083)) (node (lf 16040845519) (lf 125351439925292) (lf 16040845519) (lf 16040845519)) (node (lf 135255434215622) (lf 126451354222682) (lf 135255434215622) (lf 135255434215622))))))
set_option maxRecDepth 524288 in
private def p10596 : Prog := (q (q (ReplayFast.packedGroup 6 0x13c14882eb057a000401480050092074c0d0851f03ea04b2024c171000100a60938001048e090401484d702fe117a014c01d01da00dc05f8027009e0a4417582bd051e0bcc154829d0002000c013817103a60684094812f027207cc11884d8803b02fc000803704c200740218177029e005c01480e5027e01240b48179096500a60bb8043029e005c13080e502ee010c0a78111027e009c02480d5057a0bac148804f02f2051200ec00101060074014816904fa09ac017804100fd035601381d3034212bc0944029803a0004151802881a7009c24f81a702f611840e9805d034201ec04784a280ff05ec02a4079804e0352014c0f5006e02fc013804f05220bac15e84ad093601e425581a702f600a42314079804e044c0fc812f034205c40e9401d8002020c13084d7094e007413e8143034e11b402e810709220ed404d8078803b129c14180bf006e009c027828d05e20a1c00e84cf034e05ec236802983a6017408381a10051007600e80338272136200ec0270066007424c400d85220bac15284b30082129c141802704c2126406680e501a60034009810700fe11b2041c17f045d014e02e8107005100061de805301be000404184ba81ab07e406a408381de00dc05f8109010503be02b83888107045c1c284db099a05a40778027009e0a4417582bd054a136c07784cd02d2009c123824104c2129410180cf03f2035c194812d020e0684041846a80030ef402984db01be045c2668169006e129407981f9026612ec05f8000826704cc06f4001870a045c00084cc870b045c26681370292130a06fc05301be0164247437d894a136c123824104c21334101837183f20f4206fc05309a612ec1de805309b6059401b80bf004e03d4027828f05e60aa425282a30962086408480cf01bd0a8e02082a280a7014c199c04302da0f540a741f783ee1372198c225044e110404d83708267010c1308057070a039400b82e280a70ef40db84d700a604cc25b84ad04c20424137833306620152099c3bd036e014c25684b709ae0424137816f026507d60fa84d48267135c123824104c20df2029c3bd036e135c0b180c1006e0f4c029813287a7015c15c844c86fb080c28e83d28267009c130804101ca12840068017019603cc24b804f003a0a3406a82f103e604cc28e405380a601441de81b709ae058c0608037004e098407284a10026032c079804f05220bac15280d300fe0df408384b682f305e41174417827604dc26243d5801e0152070c04101c10f0e11881f301a90ef60b9822e8723091c120845e87130a042274387850211421c2c4b1089206dc14084ac86ff122413e80a908950b1e13782c6800b0424130800486fb11ac0db846686cb11b40b2846684d701240b284b28117009c045807a82d70364218847e828b03b40b540a181520d92002c21904d60f5a001c0ed0212000c00280a1028a037a000c02700010dee08b84d280f3022c03c427d84fa133c0b084d686b3045c25a4283850603cc07a849c8507129c07884be82670a1c09940d58506035216ac2db054e035209ac219095104ce0998135006500c6013801d00610b1e10c84d282d703d4259416382d6058a15cc03d05470984070423b858e08ea0bec2710835031e123824102f902ee17a82b880f3009c02c80bb018e01e428982a2858f0b1c22e8095085d0b1e047808d086508ee234848d011610fa0fdc2f505a906b617a82c681f303e408140d981b206b40fd8389021e0dea0fdc4bd048e08ec13181eb070a0dfc1088386835b09841be417d83f607fc0be822e81b3036413083d50359059e13b842881b30d641c883bd095203641de84a90072124c21c838f08ca00fc13080a30016121c05d816702be01521e0c4b702ca12fa1dec03f04c2038a1d4c27107510e461ac847481c7038c00982d286b30d641e0846f0476091c13181eb077a03441c843c186b2043c11d824704c611bc1d580d103d6105a1acc3c1021e0d641d5838f007e08ec123826304c2028c03081eb082e0344229848087830f0c13883c0886311cc10c847a82af055c218445f83fe08c2229c453010a117a292c02d00fd012625681170955006e0a5844b02a2006c024445588c6115421b8087810e01e2144c2a305d60a22291c16502d2128408b849e805300a4027851100f9148604784d08a3f04e4268444b8086045c0a581590895147625081f90991146e238847b03f2045c23c43d584e20f520d3c17b034d12be09c84ae888309841e9822507a10a060b6844084fb05940b484c88003013c146829104fa0a0414382bd000200ca28cc0cb01c9145e06780d4888300f42204515802603920d3c1a703a50e3e01f838e8a270bac14c451185320bac1484001800204aa0b3c029003a01640458031009e059c143444182b2052a171c16d029d0a5617a82e285070a9c027828305290e3e13080630145059e178828c82c7059c0b182f7899e045c26b42ef871e09cc1c542d384c20b4601f80a2855f0bd415742cf83120652164c2ef05910ac617b82d2850b0b440dc828505ad0a7e17b82ce848b040c14f82ef056108f603b81a482eb091c11e850e822f010c0ba8117029d06b613083d6835306b412281a882af10f40db84408293010c08a815702da052211fc249047e143e0e38268837f06fc13441bb828206ea0c0c18100a9) (q (ReplayFast.packedGroup 6 0x4dc0b4826f02560d0c15e82eb0522013c02b8281088900761de800f0016090412381270406000423f847108fa004c13781f900820d0402a400b84c2002a009c00102d5003e000817100a203641308033003a00d4051801301ca003c10c833302de132201ac16f08f100ce199800100060ef4141805101b2098401c838f0146004c02d806101ca00cc02c803b006a124201dc241048e049c10184b10092011201cc15f00a2000406c826108fe11c423d843100760ae407284450196015c03c403382be000406c8027006600e4027829105d60a6403d82190942119c029845680f7009c236845900a6129a019c15f00a2009c019849b08c600ec083804f0a221152029c107010d012625981f909350116259849b08c609bc08383be806f03c424d400b807e028c0058054806300041308475095200fc01840338002098423d84ad00631454051400381860314235838f08f9000600180590002121a003c49d097e091c1208203096a07e41fe4001800e0004001805904c204241e68031022e00cc01ac219091500ce0018059077a1242018c2610002001c08483bd079e0f34123824104060f2c11484a703ee133a014c1f7094d001e001805700b2001a00fc261021209bc1e7401d82e605bc267400f82de12aa006c1ab03a5001605f80c10975000e0008003000a057c11783c1001a0d62002c003000200dc01380050976121c0b880b9045e074c141800d0342013c25a8291034e0bac2328299003d001600180010182001411784bf001a12d40178117096e015402081350671003625f849d048e090409381f904060cd419b8054800b000c24e8037004e05b40b78173096e12d414184bf022607e4027829105d60af4095813b0979000e00080bf0006057c00281d101060754006800f022e069c1b2801d0a46041c1dd822b0771007606f80d4801f057c0e88001012e099413e804302960a040a48183016a13041bf84cb027a0daa006c127066609f2002c00502c6136c0b4816506f600a2002c15f045d000e05f8037004e000c0b880830506013c14882eb057a0a64002800f01a6000c0b880bf006e009c0418283009e0a4417582bd05320014007828d05e20a8414381d103aa074c0d08053001a069c22e823b0191003624484cb012a00c424a400583a6068401380d500660072001c001000a08bc00184a5094e09bc19e800c800702fc01b8027000a08bc141804f0002098401a8127022e000c0228109079a0b1c1e74045805e011402484b0808b00bc000826f001b0cfc02a4003817e00dc013804f051e0bcc16082a9053a0004130800d05ee04240678003028e0c9404f80dd02a2011c052804d08a100d600082470482080c014807b03f20ff4200822507fd00160b98283000a05bc01a4005817e00dc013804f05260b9c16c8001048e0904093820300fe12942538005008901fe05f8037004e013c14882eb054a0144000826100fe07e41e584010212043c13784b10a32035a03fc0bf006e009c027807b8002098426d800d021209b41e7404980820152022c26f039900d60008029848e090426684cf040609bc20184010446101a00ec127025204b40888113003a147426b40058346128a000c00500020164243401f80ba022a000c0290442007c00284b50002045c1e04029800a12fc024822e80030a0c00f80010092074c0d08005006e009c25a81a708ca12e402e80bd011e013c288807a803f049c0248005000200dc0138391097e05a4141800f057a0bac148804f0172121a007c169024e074c0d08027001e0444089801d0a3a147c096401d8086053a007c16903a606840138129025e04e40fc84a2800b0004130800500b2015c0038109088e00f400781710896122c2448483005e069c01a845d0922006e08382190769003e002805900ae111c003810900920a040938247048209841c8820309161244241821906e1001e24282b9088d001600e8109000a001c00d8043000205dc0a7800f006a05dc08b813f012e0994123824104c20bdc101844b008a0dfc05a836706620da200dc0070002001400e810902d2006c0218177029e003c01a401b808600040bb814f022a07440a5809704ca09842638159070e04dc0c18491016a0282003c001000a05dc0e981a10086053c08a8111003a03b405f8037004e013c14882eb057a0a6401480d3000a010c0008177029e045408b811103a6068400e80ed006e02fc013804f051a0bc414882eb057a00a4260801f051e0bcc13f828b019e001c04c801a8053009c20b8128800b02fc0008027000a057c0e981d103420754014807f0992069c23384d100ba023c03d829705e20a84064848a80ff000400e8005005204240b2814300fd037e14b82f1092208ec15080c880ff0984196832b02be00d407784a7020e0ed201ac247048208c403f81fe8053057c0e881d5017e009c0b0851f0916134404a803505120322002c01d01da02fc0008037004e013c14882eb053200a406f80050992069c0bd846703a601740d0852100f5037e01480de81ab03540e981a1004e03bc02e807b011e136206fc001003a03b401b80bf004e013c14882eb0532042406980cf01bd03be26781a708d9014e05f803700a5037e06a826101be133c01781a700fe11b4083831e81bf009c1e140d582f605fc2674029803a03b401b80bf004e) (ReplayFast.packedGroup 6 0x21c04f8215041e104204fc0870832078c04380c881070dcc03383ac80f7036c06f405184a6014203cc07900f6020c1f3409586ae016604f80ab06c501060c48059037100fe0ee8094801706340584009808200fc005800881cf09c41ae40cd819a0e7c10583a081cb09cc20e402d839e00b2071c36d00d60d8205bc1c3016d009604281bd004a003a06fc10f01f6042a06ec21d0035036613b835c81af0d7c139835a81ab01b4008405b843a016a024c05f0039003608f818f0019008e0118048818f09640c5814103960a1406340d38a4a06aa067c25504ae0f1a066c20704220e92065c1c103ad03261048420818f072c063404381ee010a063c18b047903161f5827307cd030e20482730809024604884de812f025c059404381a2010a060c1df002d02fe0c481ba803303f407f8018817b094413080fd03c2093a05cc097037502b6128821d015901d60198074816f049400740af81ee019c12280ae8163096c12740ad84c2143a055c06906a500ee01d819681530774114821a814f0abc00840a5814a09cc13883f2814b0fd413b83f68147028c052827304e2102a052c0a3081a09dc20740a384ea09ec13c842c81430bb415781ad020608dc0ca409f80da01ac1a6409d803203fc0c9824e813308e41344093812609cc13884268127059c215408f811e09cc13b8348811f0d1c1388344811b09c413b83ae8113022413982770761022e1d483aa81130ebc13883ac80f7081c03d4027837a009a043c213041a085c2094083840a084c10883e480f30f7c03c83da81030344082803303d101fe0ef802a80fb080412181fc805b00b40c0407384c209a2030c233046a022a010c267016a02cc01080308087076c0f2806105c1002603f8087008601cc186830b05f603ec0048311010206cc047400980fa0c5418582fb007e0c0c0048067013613cc03b831304f2021418b408183120c5203ec03d010100ce01982b280e7010c187404f81ee019c081401181ee040a004c011001201ca021c08700fe01f4021831e807b00f401f80988087095c02180110012010417e831b01ee013c039830500ce040c15682b5053e00e413c832701060c841928085064606bc03b818b034a13d427b81b7013902160de805c810706cc0ca8189064901f6027807f00fa020c06d830681070be4008800900e6010404184fd09ea0234280408385f20104041850301121432041c0850126141a03ec011001201cc03f803d007e020c06d807d013a027c27384e9010a0bfa03ec011001201cc041803d021201f204fc0e7015a142204ec03d007e138407384f881070104041809d015202ac27e409d810600f402084e3014e13b204cc1c1016902560a0821a810f0cbc043804f0612026c19d408f80d6022e0ca803b820600ec166404f807a0044004803f009d021e01e8011001200fc0438309009f013c05840878632029401e80110012010401f830100e60c7403384e109f2039c27d4083807a010401f84eb0a1602b427d408184f20c5a03ec07d09fe02ac277407f8022149203ec0a70152139203dc21504220f8a03cc20b041e081c1ee402f84ee09c41f4402d805a00bc0d4407583b20792031c1bd001d018601d810080bb0634013405b824a005202cc2d70592065202bc1c1016d014e031852480a30714134404f80ea071405a404d83b2079a025c121043a05d400a404982ba00c2002c02f0009011617a82c280770aec15b403985ba0b2a01bc2e905c900d617482c480670ba416f4031807a012a015c25103d500a6021814c804f094c0cd401f807a013200ec02d0101006e12881f0802f09440f6401584a207ba009c253033d003e1298198801b094c0ce400b84c20432003c2e90555000e10e82688003000c04b80d9007e0004130843d077a110c10c80e3086d00160b7805480070a8c123824104c2002c001816b017e02f400284b7093a12a425f8465034e086410184b5000e07e404e83d08007003c23a80c30006003422d400f817e02f40028465001b069c006400b8002003c1de816b002a002c21c801304c2042400b84a108ce135c01580cf00ba041c1db83b504de08a426980d702f6074c15381a105b60a6c03e40178212005a005c001087209041de8247040600540b5800f04c2042400584a108ce135c28e81070765002e00a83bd02d6003c005801c802f00041308435085e006c221400f802a003c00b816a803b0424130801d04320f5c137837c803b09041238203099e136c0db82610212007c01483ca802f0004123824104c210d421c843d0886042410c83cd02ae069c10183710875005600084368027004c07680eb0939004e01b84a8801f031c116400d82fe0e42005c241049205c400640018002036413083bd001611d425f803f01460054007821905c612da007c0310017003c0008261002e002c0218117029e11e400a80a280170ef4007800b04c203840094017877a0a0c0078001004e098400e81d3034200cc09f8043029e005c00a811105a611fc238851b02d204bc15f82db054e039400080270a2e11ca019c00f003a074c0d08127077a0a0c120824900660e3c0d54033824e09f4000802708fe11c423d81f9022604bc23782bf019a0b5200ec241077a091c09382030506003c00080270006007409f8043029e0054088811505a611dc23f847d0a36))) (q (ReplayFast.packedGroup 5 0x32420380bf012e0b3a01ac06d00c2028412f401f803e002c13b80cf011a029401a81b301cd00d6138825f06ea0f1c176806d014d007e13b801f001e09c404e81b506b9007e0058277019e09c400f80930192101c1ba80470282097c176804502a900c613880d9036609dc1fa402f805e0fb200dc0b70036082c1088414805f04741f9402983ae05c40c24027803e0bba002c00502e601f200fc27704e20e3200ec17103ad003613983f0801709dc05180af0016009c014801f038a09c400e800d00350076138801d06ba09c41fd800b04ba060c03b8469043e0142014c00b001e009e05180a501ce02bc0058027036609c4044841b00d603dc01d8183023a0fba013c0a3003e002c138825d0112024c052835d0096032c03583ef03920104203401d803a01240c88026804b0fec0c58406803f007c012800f0015009613b827104ba022405283c706ea035403682b500720b3c203401f84ee007c010800a803f007c138825d01120e3420d837507de034402384f08043060c051401b817a081c20d400d84b604c40c6805f00b9002e017820f042e02f4017825d042e02bc004801b0146008402d8253037a01cc10f80190062085c138809306ba0fbc1fd8077080e0504005800d016600a40298505012213da00cc1df04b6063401280b1023e023a005c1df04c206f400480710182047c0eb801902e2002c0e9403180b6085c05782710112024c1ba835d07de0e340278047056600d406984068043006c10b80a300b6026c10a817d018a00c4138809307b20d741c683fb01b601dc070807f0042014c2834031837a0214012806f0061031610b80af84e20f1a04dc21700b609c404483c706ea0e341f7804706ba02bc04d83d880b7006c06281df00b501ee0458379072601ec1d740d38282055200dc0a504ba006a011c02300ad006e017801b042e030408c808904e20f1c07b803b00d60d72062c215042e05f200dc27100360f8410b841a8037084410a83e8801f048c0074017872a022c0a0839c801f005c00d824d001d02f61388422816b09dc0be400f84ce003a04ec02f018900c601882d10169023e047809c8033023c00c4055811e015204ec25104c202f404e404182820102064c27104ee0fba05bc425085a081420e40ab87060e2c1028380813f02ac04f4095816e093402d405980b202541b78067073102c60c6806280d302c4071806900ce0e5a058c355069601b41a8408381060d6a005c253001500960c68024802706f4009409780ca025a04dc40701360dd2055c0ab084208a421340ab844a089c20f409f884a10b4111842a80bf06ac02f80d2810f048406e407980f2) (q (ReplayFast.packedGroup 4 0x2e001803300810006000800a809b0004055404b8002035a021c00100850036000800c805f000401740398002020a01ac001013d00a600083f8804b00041f6401980020f2200bc0010761005600083c4801f0ddc000c02500720002005c0e50831000e0688104800300940078095004a005c04e800f038e0874005827104ee022405180a5015a000c0148175047e033c0d883d90496005412f800105d9005e01280350016027400c8016808f011c061404982360272023c271008d01161028044804b009405a4001855e03e4032803b00ae056c0004047880e09dc20440458422010a018c0cd0061010e210827308490056128801504c6093a018c03107450106068804c8077094410e81be8073021c0074035812a003a001c2510005007e00f8068805b00b402a400d801a0fb2001c1c7000500c61d68205074d00a61208098804b002c044809304e209dc1e380430719007e1388058803306c4052401784e209dc04480a5006a0dd2007c00f04ee02ba007c0a3003e005c0e08031001e00a200bc277003e00e401e800b04ae097c17682950176005c13881fb055e0704214840707de004403280850166009405c4017802e0e741ca83af011601ec1a780a9018e0e9400c839a8073007c005825704be0bb40fd81ad038209dc05282710126) (ReplayFast.packedGroup 3 0xa3000200240028054800300040018263048e00aa001c0010112010c0498035001e00ec006800300220acc01b803f008d000e00a82730031000602180010006022400780168007004c0008043001e00240268031003601e402280d10006002c010802d05660ab408c802500c600a400382b1030e011c07481cb02a606e2009c0010086003c009801d009a00c4022800b030600ba00ec00f0112000400bc02701a201d40014013800201e400980490149004e00080890102009a007c013001e007a009c1c1003a00f402a400f80ca004c0118039009609cc00b8067001d))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10596 : (runProg 5 (evenMask 217) (s10596,get4 s10596 0) p10596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  intro h64 h79 h84 h88 h92 h96 h104 h108 h109 h116 h117 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u92 (R u88 Z1637 88) 92) 96)
  have u94 := (R u96 (R u92 (R u88 Z1643 88) 92) 96)
  have u80 := (R u96 (R u92 (R u88 Z1649 88) 92) 96)
  have u128 := (R u96 (R u92 (R u88 Z1650 88) 92) 96)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have good : Claims4 f s10596 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z2664 u83 83) u116 116),(R (R Z5831 u109 109) u127 127),(R u1 Z7 1)⟩,⟨(R (R Z541 u76 76) u79 79),Z3322,(R (R Z6296 u80 80) u82 82),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4044 u76 76) u124 124),(R Z7114 u108 108),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u104 Z2061 104),(R (R Z5301 u86 86) u124 124),(R u104 Z2061 104),(R u104 Z2061 104)⟩⟩,⟨⟨(R u65 Z66 65),Z2825,(R (R Z5866 u120 120) u124 124),(R u65 Z66 65)⟩,⟨Z625,Z3469,(R Z6428 u83 83),Z625⟩,⟨Z1750,Z4384,Z1750,Z1750⟩,⟨Z2189,(R (R Z5405 u90 90) u120 120),Z2189,Z2189⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u121 Z2954 121),(R Z6020 u68 68),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z720 7),Z3663,Z6604,(R u7 Z720 7)⟩,⟨Z1879,(R Z4706 u127 127),Z1879,Z1879⟩,⟨(R u126 Z2390 126),(R (R (R Z5504 u91 91) u117 117) u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u65 Z418 65),(R u126 (R u121 Z3157 121) 126),(R Z6184 u83 83),(R u65 Z418 65)⟩,⟨(R (R (R Z1073 u86 86) u87 87) u117 117),Z3783,Z6885,(R (R (R Z1073 u86 86) u87 87) u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z4950 u90 90) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2542 121),(R Z5697 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z2669,(R (R (R Z5837 u109 109) u124 124) u127 127),(R u65 Z20 65)⟩,⟨Z550,Z3353,(R Z6324 u80 80),Z550⟩,⟨Z1461,(R Z4116 u124 124),(R (R Z7293 u80 80) u82 82),Z1461⟩,⟨(R u57 Z2089 57),(R (R (R Z5309 u86 86) u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z2836,(R (R (R Z5870 u117 117) u120 120) u127 127),(R u7 (R u1 Z99 1) 7)⟩,⟨Z654,Z3519,(R Z6460 u95 95),Z654⟩,⟨Z1787,Z4402,Z1787,Z1787⟩,⟨(R Z2237 u108 108),(R (R (R Z5413 u90 90) u117 117) u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z269,(R u121 Z2959 121),Z6056,Z269⟩,⟨(R Z783 u32 32),Z3710,Z6632,(R Z783 u32 32)⟩,⟨(R Z1919 u109 109),(R (R Z4730 u124 124) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2401,(R (R (R Z5508 u91 91) u124 124) u127 127),Z2401,Z2401⟩⟩,⟨⟨Z453,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6220 u108 108),Z453⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z3830,(R Z6917 u80 80),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z4978 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5706 u120 120) u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2677,(R Z5854 u120 120),(R u65 Z28 65)⟩,⟨Z557,Z3385,(R Z6348 u80 80),Z557⟩,⟨Z1659,(R Z4216 u86 86),Z1659,Z1659⟩,⟨(R u121 Z2119 121),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩,⟨⟨(R Z162 u20 20),(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z5968 u68 68),(R Z162 u20 20)⟩,⟨(R (R Z699 u80 80) u94 94),Z3566,Z6484,(R (R Z699 u80 80) u94 94)⟩,⟨Z1799,(R Z4418 u127 127),Z1799,Z1799⟩,⟨Z2256,(R (R (R Z5417 u90 90) u124 124) u127 127),Z2256,Z2256⟩⟩,⟨⟨(R u71 Z326 71),(R u126 (R u121 Z2996 121) 126),Z6100,(R u71 Z326 71)⟩,⟨Z882,Z3719,(R Z6660 u108 108),Z882⟩,⟨Z1924,(R (R (R Z4797 u76 76) u90 90) u124 124),Z1924,Z1924⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5577 u117 117),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩⟩,⟨⟨Z484,(R u64 (R u62 Z3265 62) 64),(R Z6244 u83 83),Z484⟩,⟨(R u7 Z1146 7),Z3866,(R (R Z6955 u82 82) u108 108),(R u7 Z1146 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5047 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z2612 u82 82) u116 116),(R (R Z5752 u124 124) u127 127),(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2735,(R (R Z5860 u120 120) u124 124),(R u65 Z34 65)⟩,⟨Z606,Z3425,(R Z6400 u82 82),Z606⟩,⟨Z1712,(R (R Z4248 u86 86) u124 124),Z1712,Z1712⟩,⟨(R Z2183 u108 108),(R (R Z5381 u90 90) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u121 Z2949 121),(R (R Z5996 u68 68) u95 95),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z707 7),Z3591,(R (R Z6588 u95 95) u108 108),(R u7 Z707 7)⟩,⟨Z1827,(R (R Z4636 u109 109) u117 117),Z1827,Z1827⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z5484 u91 91) u109 109) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z3034 57),Z6168,(R u7 Z339 7)⟩,⟨Z1025,Z3754,(R Z6700 u108 108),Z1025⟩,⟨(R u104 Z1954 104),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2509 57),(R (R Z5585 u120 120) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z514,(R u64 (R u62 Z3276 62) 64),Z6268,Z514⟩,⟨(R u57 Z1242 57),(R Z3976 u76 76),(R Z7054 u82 82),(R u57 Z1242 57)⟩,⟨(R u71 Z2019 71),(R (R (R Z5205 u86 86) u90 90) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2632,(R (R Z5814 u120 120) u124 124),Z2632,Z2632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2665 u83 83),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u1 Z16 1)⟩,⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z3326,(R (R Z6300 u80 80) u83 83),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4056 u86 86),(R Z7190 u80 80),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u104 Z2067 104),(R (R Z5305 u86 86) u124 124),(R u104 Z2067 104),(R u104 Z2067 104)⟩⟩,⟨⟨(R u65 Z68 65),Z2826,(R (R Z5867 u120 120) u127 127),(R u65 Z68 65)⟩,⟨(R (R Z651 u79 79) u109 109),Z3471,(R (R Z6436 u83 83) u108 108),(R (R Z651 u79 79) u109 109)⟩,⟨Z1752,Z4388,Z1752,Z1752⟩,⟨Z2194,(R (R Z5406 u90 90) u124 124),Z2194,Z2194⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u121 Z2955 121),(R Z6028 u68 68),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z722 7),Z3672,Z6620,(R u7 Z722 7)⟩,⟨Z1885,(R Z4707 u127 127),Z1885,Z1885⟩,⟨(R u126 Z2391 126),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u65 Z424 65),(R u126 Z3197 126),Z6188,(R u65 Z424 65)⟩,⟨(R (R Z1074 u86 86) u117 117),Z3803,Z6889,(R (R Z1074 u86 86) u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z4951 u90 90) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2560,(R Z5699 u120 120),Z2560,Z2560⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2671,(R (R Z5850 u120 120) u124 124),(R u65 Z25 65)⟩,⟨Z551,Z3372,(R Z6328 u80 80),Z551⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z4192 u86 86) u90 90),(R Z7295 u80 80),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2095 57),(R (R (R Z5310 u86 86) u120 120) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z2839,(R (R (R Z5871 u117 117) u124 124) u127 127),(R u7 (R u1 Z100 1) 7)⟩,⟨Z657,Z3531,Z6468,Z657⟩,⟨Z1788,(R Z4406 u117 117),Z1788,Z1788⟩,⟨(R Z2239 u108 108),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R u121 Z2960 121),Z6076,(R (R Z296 u72 72) u86 86)⟩,⟨Z811,Z3713,(R Z6640 u108 108),Z811⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z4749 u76 76) u124 124),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2413,(R Z5561 u109 109),Z2413,Z2413⟩⟩,⟨⟨Z456,(R u64 Z3220 64),Z6224,Z456⟩,⟨(R u7 Z1141 7),Z3854,Z6920,(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z4994 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2608 u82 82) u116 116),(R (R Z5707 u124 124) u127 127),(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2678,(R Z5855 u124 124),(R u65 Z31 65)⟩,⟨Z559,Z3386,(R (R Z6368 u82 82) u95 95),Z559⟩,⟨(R u1 Z1672 1),(R Z4220 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2125 121),(R (R Z5337 u90 90) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩⟩,⟨⟨(R Z164 u20 20),(R u57 Z2940 57),(R (R Z5972 u68 68) u80 80),(R Z164 u20 20)⟩,⟨(R (R Z701 u80 80) u94 94),Z3568,Z6492,(R (R Z701 u80 80) u94 94)⟩,⟨Z1814,(R Z4420 u127 127),Z1814,Z1814⟩,⟨Z2258,(R Z5426 u91 91),Z2258,Z2258⟩⟩,⟨⟨(R u71 Z329 71),(R u126 (R u121 Z2997 121) 126),(R Z6116 u82 82),(R u71 Z329 71)⟩,⟨(R Z938 u20 20),Z3733,Z6664,(R Z938 u20 20)⟩,⟨Z1931,(R (R (R Z4798 u76 76) u90 90) u127 127),Z1931,Z1931⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5580 u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R u64 (R u62 Z3266 62) 64),Z6248,(R (R Z487 u76 76) u90 90)⟩,⟨(R u7 Z1148 7),Z3868,Z7037,(R u7 Z1148 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5054 u120 120) u124 124),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2613,(R (R Z5786 u120 120) u124 124),Z2613,Z2613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z2740 u54 54) u61 61),(R (R Z5861 u120 120) u127 127),(R u1 Z36 1)⟩,⟨Z609,Z3428,(R Z6404 u83 83),Z609⟩,⟨Z1726,(R Z4260 u90 90),Z1726,Z1726⟩,⟨(R Z2185 u108 108),(R (R Z5387 u90 90) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u121 Z2950 121),(R Z6004 u68 68),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z710 7),Z3620,(R Z6592 u95 95),(R u7 Z710 7)⟩,⟨Z1828,(R (R Z4644 u109 109) u124 124),Z1828,Z1828⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z5487 u91 91) u109 109) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z387,(R u121 Z3058 121),Z6172,Z387⟩,⟨Z1032,Z3756,Z6708,Z1032⟩,⟨Z1957,(R (R (R Z4901 u76 76) u120 120) u124 124),Z1957,Z1957⟩,⟨(R u57 Z2512 57),Z5693,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z515,(R u64 (R u62 Z3278 62) 64),Z6272,Z515⟩,⟨(R u57 Z1248 57),(R (R Z3984 u76 76) u86 86),Z7056,(R u57 Z1248 57)⟩,⟨(R u71 Z2021 71),(R (R (R Z5218 u86 86) u91 91) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2661 u83 83) u116 116),(R (R Z5815 u120 120) u127 127),(R (R Z2661 u83 83) u116 116),(R (R Z2661 u83 83) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2667,(R (R (R Z5835 u109 109) u120 120) u124 124),(R u1 Z17 1)⟩,⟨Z547,Z3333,(R Z6304 u80 80),Z547⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4068,(R Z7196 u80 80),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R (R Z5307 u86 86) u117 117) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩⟩,⟨⟨(R u65 Z70 65),Z2827,(R (R Z5868 u124 124) u127 127),(R u65 Z70 65)⟩,⟨Z652,Z3501,(R Z6440 u83 83),Z652⟩,⟨Z1755,(R Z4392 u109 109),Z1755,Z1755⟩,⟨Z2212,(R (R Z5409 u90 90) u120 120),Z2212,Z2212⟩⟩,⟨⟨Z247,(R u121 Z2956 121),Z6040,Z247⟩,⟨(R u7 Z725 7),Z3675,(R Z6624 u116 116),(R u7 Z725 7)⟩,⟨Z1888,(R (R Z4722 u120 120) u124 124),Z1888,Z1888⟩,⟨(R u126 Z2393 126),(R (R (R Z5506 u91 91) u120 120) u124 124),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z440,(R u126 Z3198 126),(R Z6200 u95 95),Z440⟩,⟨(R (R Z1075 u87 87) u117 117),Z3806,(R Z6892 u95 95),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1993 7),Z4967,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5700 u124 124),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2672,(R (R Z5851 u120 120) u127 127),(R u65 Z26 65)⟩,⟨Z553,Z3382,(R (R Z6336 u80 80) u108 108),Z553⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z4196 u86 86) u91 91),(R (R Z7430 u80 80) u108 108),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u121 Z2112 121),(R (R (R Z5311 u86 86) u120 120) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u71 (R u65 Z125 65) 71)⟩,⟨Z663,Z3563,Z6472,Z663⟩,⟨Z1790,(R Z4408 u117 117),Z1790,Z1790⟩,⟨(R Z2240 u108 108),(R (R (R Z5415 u90 90) u120 120) u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R u121 Z2961 121),Z6080,(R (R Z297 u72 72) u86 86)⟩,⟨(R u1 Z814 1),Z3715,Z6644,(R u1 Z814 1)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z4750 u76 76) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2427,(R (R Z5562 u109 109) u117 117),Z2427,Z2427⟩⟩,⟨⟨Z459,(R u64 Z3221 64),Z6232,Z459⟩,⟨(R u7 Z1143 7),Z3859,(R Z6934 u80 80),(R u7 Z1143 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5019 u124 124),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z2610 u82 82) u116 116),(R (R Z5750 u120 120) u124 124),(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2680,(R Z5856 u127 127),(R u65 Z32 65)⟩,⟨Z564,Z3388,(R Z6376 u82 82),Z564⟩,⟨(R u65 Z1692 65),(R (R Z4224 u86 86) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5370 u90 90) u120 120),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩⟩,⟨⟨(R Z166 u20 20),(R u57 Z2941 57),(R (R Z5980 u68 68) u83 83),(R Z166 u20 20)⟩,⟨(R (R Z702 u80 80) u94 94),Z3569,(R Z6576 u95 95),(R (R Z702 u80 80) u94 94)⟩,⟨Z1818,(R Z4630 u109 109),Z1818,Z1818⟩,⟨Z2262,(R (R Z5427 u91 91) u117 117),Z2262,Z2262⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R u57 Z3019 57),Z6124,(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87)⟩,⟨(R Z940 u20 20),Z3735,(R Z6668 u116 116),(R Z940 u20 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z4866 u76 76) u124 124),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2454,(R (R Z5582 u117 117) u124 124),Z2454,Z2454⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R u64 (R u62 Z3267 62) 64),(R Z6260 u95 95),(R (R Z490 u76 76) u90 90)⟩,⟨(R u7 Z1149 7),Z3875,Z7041,(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R (R Z5055 u120 120) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2619,(R (R Z5787 u120 120) u127 127),Z2619,Z2619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 Z2815 126),(R (R Z5862 u124 124) u127 127),(R u1 Z38 1)⟩,⟨Z615,Z3443,(R (R Z6416 u83 83) u95 95),Z615⟩,⟨Z1729,(R (R Z4308 u90 90) u124 124),Z1729,Z1729⟩,⟨Z2187,(R (R (R Z5394 u90 90) u109 109) u120 120),Z2187,Z2187⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u121 Z2951 121),(R Z6008 u68 68),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z716 7),Z3645,(R (R Z6596 u95 95) u116 116),(R u7 Z716 7)⟩,⟨Z1833,(R (R Z4646 u109 109) u127 127),Z1833,Z1833⟩,⟨(R u126 Z2386 126),(R (R Z5495 u91 91) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u1 Z398 1),(R u64 Z3088 64),(R Z6176 u80 80),(R u1 Z398 1)⟩,⟨Z1044,Z3763,(R Z6712 u116 116),Z1044⟩,⟨(R u104 Z1963 104),(R (R (R Z4902 u76 76) u120 120) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2518 57),(R Z5695 u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z519,Z3318,Z6284,Z519⟩,⟨(R u121 Z1279 121),(R Z3996 u76 76),(R Z7070 u80 80),(R u121 Z1279 121)⟩,⟨(R u71 Z2022 71),(R (R Z5231 u86 86) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2662 u83 83) u116 116),(R (R Z5828 u109 109) u117 117),(R (R Z2662 u83 83) u116 116),(R (R Z2662 u83 83) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2668,(R (R (R Z5836 u109 109) u120 120) u127 127),(R u1 Z18 1)⟩,⟨Z548,Z3351,(R (R Z6316 u80 80) u95 95),Z548⟩,⟨Z1358,(R Z4108 u117 117),(R Z7234 u108 108),Z1358⟩,⟨Z2083,(R (R (R Z5308 u86 86) u117 117) u124 124),Z2083,Z2083⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z2830,(R (R (R Z5869 u117 117) u120 120) u124 124),(R u7 (R u1 Z89 1) 7)⟩,⟨Z653,Z3505,(R Z6448 u83 83),Z653⟩,⟨Z1765,Z4396,Z1765,Z1765⟩,⟨Z2233,(R (R Z5410 u90 90) u124 124),Z2233,Z2233⟩⟩,⟨⟨Z267,(R u121 Z2958 121),(R Z6044 u80 80),Z267⟩,⟨(R Z779 u32 32),Z3708,Z6628,(R Z779 u32 32)⟩,⟨Z1893,(R (R Z4726 u120 120) u127 127),Z1893,Z1893⟩,⟨(R u126 Z2394 126),(R (R (R Z5507 u91 91) u120 120) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z452,(R u126 Z3207 126),Z6212,Z452⟩,⟨Z1082,Z3823,Z6901,Z1082⟩,⟨(R u7 Z1995 7),(R Z4976 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5705 u120 120) u124 124),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2674,(R (R Z5852 u124 124) u127 127),(R u65 Z27 65)⟩,⟨Z555,Z3384,(R Z6340 u80 80),Z555⟩,⟨Z1566,(R Z4200 u86 86),Z1566,Z1566⟩,⟨(R u121 Z2117 121),(R (R (R Z5312 u86 86) u124 124) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z5964 u68 68),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z677 u30 30) u46 46),Z3564,(R Z6480 u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨Z1791,(R Z4416 u124 124),Z1791,Z1791⟩,⟨Z2252,(R (R (R Z5416 u90 90) u120 120) u127 127),Z2252,Z2252⟩⟩,⟨⟨(R u7 Z317 7),(R u121 Z2964 121),Z6092,(R u7 Z317 7)⟩,⟨(R u1 Z823 1),Z3716,Z6652,(R u1 Z823 1)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z4796 u76 76) u90 90) u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2432,(R (R Z5565 u109 109) u127 127),Z2432,Z2432⟩⟩,⟨⟨Z473,Z3231,(R Z6240 u82 82),Z473⟩,⟨(R u7 Z1145 7),Z3861,(R (R Z6937 u80 80) u95 95),(R u7 Z1145 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5020 u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R Z2611 u82 82),(R (R Z5751 u120 120) u127 127),(R Z2611 u82 82),(R Z2611 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2683,(R (R Z5859 u117 117) u127 127),(R u65 Z33 65)⟩,⟨Z599,Z3422,(R Z6380 u82 82),Z599⟩,⟨(R u65 Z1698 65),(R Z4228 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5380 u90 90) u124 124),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u57 Z2947 57),(R Z5984 u68 68),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z704 u80 80) u94 94),Z3570,(R Z6580 u95 95),(R (R Z704 u80 80) u94 94)⟩,⟨Z1822,(R Z4632 u109 109),Z1822,Z1822⟩,⟨Z2310,(R (R Z5430 u91 91) u127 127),Z2310,Z2310⟩⟩,⟨⟨(R u7 Z335 7),(R u57 Z3022 57),Z6148,(R u7 Z335 7)⟩,⟨Z943,Z3737,Z6672,Z943⟩,⟨(R u104 Z1951 104),(R (R Z4867 u76 76) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R Z5583 u117 117) u127 127),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z503,(R u64 (R u62 Z3275 62) 64),Z6264,Z503⟩,⟨(R u57 Z1239 57),Z3881,Z7047,(R u57 Z1239 57)⟩,⟨(R u71 Z2018 71),(R (R Z5056 u124 124) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2623,(R (R Z5788 u124 124) u127 127),Z2623,Z2623⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z2821 u86 86) u117 117) u120 120),(R (R Z5864 u117 117) u124 124),(R u1 Z39 1)⟩,⟨Z623,Z3454,(R Z6424 u83 83),Z623⟩,⟨Z1746,(R Z4316 u91 91),Z1746,Z1746⟩,⟨(R Z2188 u108 108),(R Z5403 u90 90),(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u121 Z2952 121),(R (R Z6016 u68 68) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z719 7),Z3649,(R Z6600 u95 95),(R u7 Z719 7)⟩,⟨Z1871,(R (R Z4648 u109 109) u127 127),Z1871,Z1871⟩,⟨(R u126 Z2388 126),(R (R Z5502 u91 91) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3095 u28 28) u58 58),(R Z6180 u82 82),(R u65 Z415 65)⟩,⟨Z1049,Z3780,(R Z6758 u68 68),Z1049⟩,⟨Z1977,(R (R (R Z4903 u76 76) u124 124) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2535 121),(R Z5696 u124 124),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z3319,Z6292,(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u121 Z1280 121),(R (R Z4036 u76 76) u117 117),(R (R Z7073 u80 80) u95 95),(R u121 Z1280 121)⟩,⟨(R u71 Z2023 71),(R (R Z5299 u86 86) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2663 u83 83) u116 116),(R (R Z5829 u109 109) u120 120),(R (R Z2663 u83 83) u116 116),(R (R Z2663 u83 83) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10596 ok10596)
