import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s38355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 1080981570393391156) (lf 11208532131) (lf 11208532131)) (node (lf 15369609413) (lf 138003608223776) (lf 15369609413) (lf 15369609413)) (node (lf 2040049) (lf 855768595756744730) (lf 2040049) (lf 2040049))) (node (node (lf 1187977) (lf 954863185889493046) (lf 1187977) (lf 1187977)) (node (lf 26941055131661) (lf 1117018064396517434) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 1130534360165761072) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859763) (lf 6789194542823244169252) (lf 1859763) (lf 1859763))) (node (node (lf 96766755176584) (lf 131957099675659) (lf 96766755176584) (lf 96766755176584)) (node (lf 12550824099) (lf 136355147153514) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 909801896485928968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211535) (lf 999907975236288582) (lf 3211535) (lf 3211535))) (node (node (lf 118759605059720) (lf 131955623100456) (lf 118759605059720) (lf 118759605059720)) (node (lf 1414164371814629402) (lf 137998641741844) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926440472734) (lf 891789697402585100) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277119))) (node (node (node (lf 1204357) (lf 819740903416971292) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 7527109351664846848054) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777987) (lf 134701180911652) (lf 15503777987) (lf 15503777987)) (node (lf 15906726093) (lf 909811792090578970) (lf 15906726093) (lf 15906726093))) (node (node (lf 95118293049477) (lf 1053944576446644282) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 1080990368097157196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893198023) (lf 138001460625470) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 7969822193439333613606) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 1080963976596471836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 1130485978969063432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 666609716033650700) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195163)) (node (node (lf 711654513434574986) (lf 1053967664244621352) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12685058221) (lf 1103472078725873686) (lf 12685058221) (lf 12685058221)) (node (lf 15369789603) (lf 828743699054985236) (lf 15369789603) (lf 15369789603)) (lf 3195211))) (node (node (node (lf 1409359877) (lf 128652189450280) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 131953609883702) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118760544960648) (lf 1103490771497566246) (lf 118760544960648) (lf 118760544960648)) (node (lf 132507192090831) (lf 8191246166121964421146) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647199) (lf 136353670062164) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 123159664345174) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 138001997496390) (lf 5704933395) (lf 5704933395)) (node (lf 1810621) (lf 909828284765110314) (lf 1810621) (lf 1810621))) (node (node (lf 117108525670533) (lf 131956428996636) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 1130514566271811592) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930389) (lf 7231817308207136849932) (lf 136904298930389) (lf 136904298930389)) (lf 3326247)) (node (node (lf 846763051944411276) (lf 1116994973712465964) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685090993) (lf 1130522263792844822) (lf 12685090993) (lf 12685090993)) (node (lf 61029808365639) (lf 8781559987581718446100) (lf 61029808365639) (lf 61029808365639)) (lf 3473749))) (node (node (node (lf 13221798021) (lf 123156846174252) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174537) (lf 1117004870256787514) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053954476615417994) (lf 138003205521450) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 811059) (lf 909834881834975264) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 125359358771211) (lf 1695919) (lf 1695919)) (node (lf 16174686353) (lf 16107962458) (lf 16174686353) (lf 16174686353)) (node (lf 121510599237829) (lf 1130534363252768862) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 8781505964177399201848) (lf 3318163) (lf 3318163))) (node (node (lf 118209782145171) (lf 963869282075574312) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813353) (lf 1103483073171226636) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101304989) (lf 1071933684510359564) (lf 15101304989) (lf 15101304989)) (lf 3424565)) (node (node (lf 6375858207) (lf 1080990365949673516) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1130522264061280282) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 8191147084731138834454) (lf 131407143526599) (lf 131407143526599)) (lf 3375461)))) (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 1026943872423198772) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 134701180600356) (lf 125908377247941) (lf 125908377247941)) (node (lf 58830516477995) (lf 972862187813208090) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 614411) (lf 123157517262902) (lf 614411) (lf 614411)) (node (lf 1351106279510458404) (lf 1080992565912485946) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062970472097415308) (lf 1130512370469748792) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007269) (lf 7231952429390097743908) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 16644964363) (lf 1812127763) (lf 1812127763)) (node (lf 1387139475112869924) (lf 1117019166726733924) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311441649815) (lf 5534689831825006821388) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326223) (lf 1071967769371213898) (lf 3326223) (lf 3326223))) (node (node (lf 32437539397651) (lf 131955757334568) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126004373065261234) (lf 1103490770289606676) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709958095064) (lf 1071933684510752780) (lf 123709958095064) (lf 123709958095064)) (lf 3178821))) (node (node (node (lf 1204359) (lf 136349911056395) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049378) (lf 1080966177364590646) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044291) (lf 1130525563267301412) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177901) (lf 1071941381091835930) (lf 16175177901) (lf 16175177901))) (node (node (lf 7526974222789667537028) (lf 112159514902604) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 136355549642828) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1103490773510832196) (lf 16040714439) (lf 16040714439)) (node (lf 16711884985) (lf 8781505954281794551846) (lf 16711884985) (lf 16711884985))) (node (node (lf 10182836931262867980292) (lf 1116994972638724124) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772698647) (lf 1130493675550572552) (lf 31339772698647) (lf 31339772698647)) (node (lf 23086178390) (lf 5682272791614206427148) (lf 23086178390) (lf 23086178390)) (lf 3490077)) (node (node (lf 1286173) (lf 131957099675688) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 1130500273559961622) (lf 4228341815) (lf 4228341815)) (node (lf 15772442819) (lf 972858889278324756) (lf 15772442819) (lf 15772442819)) (lf 3440973))) (node (node (node (lf 4630618117) (lf 16644137000) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 1053965470321688630) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 1130522264866586662) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317913796814) (lf 999883785980477466) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1187975) (lf 1053959969877868630) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 1035951073959657558) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1130534361642156102) (lf 14295916691) (lf 14295916691)) (node (lf 909375) (lf 972886377069330474) (lf 909375) (lf 909375))) (node (node (lf 1237015) (lf 1117019161894895644) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1130525561388253192) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843417) (lf 7969687071156861091852) (lf 1843417) (lf 1843417)) (lf 3260715)) (node (node (lf 8117414155484147122316) (lf 1008923975818592300) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12752191664) (lf 137999044313114) (lf 12752191664) (lf 12752191664)) (node (lf 13208400242012121219142) (lf 7010456384819777716246) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3178841))) (node (node (node (lf 319495) (lf 1053936880133685292) (lf 319495) (lf 319495)) (node (lf 31339370061833) (lf 1008923976758116410) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388921869) (lf 1130507971886301232) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 1071965570347876384) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 16644833415) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 131956831207514) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 5682263782215928414216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178761) (lf 909828285167910968) (lf 3178761) (lf 3178761))) (node (node (lf 14563860629) (lf 123157516566568) (lf 14563860629) (lf 14563860629)) (node (lf 1515703) (lf 1130514566540247052) (lf 1515703) (lf 1515703)) (node (lf 1008927826794610844) (lf 6789149493632830849036) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3359031)) (node (node (lf 12819095703) (lf 8633895980591412068404) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 137999715434528) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 7305793441184017317910) (lf 131407143297191) (lf 131407143297191)) (lf 3506533)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 29140078370853) (lf 1080989266974900276) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 1103483074781839396) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 6789140494130157486106) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 136351656099851) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 1117009269511323724) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376005711) (lf 1103500668310323256) (lf 6376005711) (lf 6376005711)) (node (lf 974951) (lf 828753594659717158) (lf 974951) (lf 974951))) (node (node (lf 10403094675) (lf 131951864643612) (lf 10403094675) (lf 10403094675)) (node (lf 1387139475112755220) (lf 1080992568865276006) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804653068487) (lf 6124985642184786214924) (lf 135804653068487) (lf 135804653068487)) (lf 3277077)) (node (node (lf 50031738707987) (lf 128649974726696) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998078618) (lf 137998642053140) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1859683) (lf 6789095454835348815892) (lf 1859683) (lf 1859683)) (lf 3342661))) (node (node (node (lf 1335435) (lf 94560953106443) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1080980471015964726) (lf 1368103) (lf 1368103)) (node (lf 13356277897) (lf 1103478676869480486) (lf 13356277897) (lf 13356277897)) (node (lf 1957999) (lf 7305739400187512029210) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 131955086680140) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 1026943874570682452) (lf 7449485359) (lf 7449485359)) (node (lf 1513254010252525584) (lf 138001863278660) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2056429) (lf 8781559997477323096102) (lf 2056429) (lf 2056429))) (node (node (lf 99516339626131) (lf 8633995046589074866204) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 1103478674856214536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043093) (lf 7453160222693544607756) (lf 136903762043093) (lf 136903762043093)) (lf 3244321)) (node (node (lf 18143888187405) (lf 7896017206044386557996) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 1103489670912180246) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 195719848542276) (lf 6789140490831622602772) (lf 195719848542276) (lf 195719848542276)) (lf 3178833))) (node (node (node (lf 10000343173) (lf 810742500255236140) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 1117018064128081974) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 138000520839210) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317645164718) (lf 828752495148040224) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302667) (lf 15033524314) (lf 1302667) (lf 1302667)) (node (lf 11215841098488869093392) (lf 1117018066275565654) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 1130534361910591562) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 891809488611885104) (lf 3162371) (lf 3162371))) (node (node (lf 10256777044238822162438) (lf 837764092583575592) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968320663) (lf 1130485979237498892) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 747674506507845644) (lf 50033349713947) (lf 50033349713947)) (lf 3457325)) (node (node (lf 2214846487) (lf 1035922479141044268) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1130500273828397082) (lf 5033730115) (lf 5033730115)) (node (lf 15504007367) (lf 855766396733489174) (lf 15504007367) (lf 15504007367)) (lf 3359067))) (node (node (node (lf 1368199) (lf 1026919677798285323) (lf 1368199) (lf 1368199)) (node (lf 58827831894059) (lf 1035930175722438714) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495237412451287052) (lf 1130512369932877872) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056439) (lf 130849266335776) (lf 2056439) (lf 2056439))) (node (node (lf 3288473609) (lf 131956696973323) (lf 3288473609) (lf 3288473609)) (node (lf 3959840787) (lf 16644964442) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 6493920521460625080328) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293449) (lf 8781541999571487998020) (lf 3293449) (lf 3293449))) (node (node (lf 12416360585) (lf 963872580610506792) (lf 12416360585) (lf 12416360585)) (node (lf 16711622837) (lf 1130485979774369812) (lf 16711622837) (lf 16711622837)) (node (lf 6376054863) (lf 909804095509184524) (lf 6376054863) (lf 6376054863)) (lf 3359035)) (node (node (lf 1297054836638056464) (lf 1116994974249336884) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 55531042021381) (lf 134702522892320) (lf 55531042021381) (lf 55531042021381)) (node (lf 16711999717) (lf 891795194960723990) (lf 16711999717) (lf 16711999717)) (lf 3359083)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 1117019163505508404) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504854511622) (lf 1103489671851704356) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1126029664987136202) (lf 8191102050933888303130) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 81000833945388945089052676) (lf 123157785034759) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 1053965471798083660) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 1130534360702631992) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 7231952430489609371686) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 1080962877084827676) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 1130480481410842632) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 7010429357724455305228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277079)) (node (node (lf 85232590957989897410068490) (lf 126458870415400) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107357) (lf 1130534358286712852) (lf 12685107357) (lf 12685107357)) (node (lf 6913024035) (lf 7969687075554907602964) (lf 6913024035) (lf 6913024035)) (lf 3260743))) (node (node (node (lf 1597603) (lf 117656804573224) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 8634040096878999814198) (lf 56628540153895) (lf 56628540153895)) (node (lf 1777861) (lf 1103486373450989606) (lf 1777861) (lf 1777861)) (node (lf 7449960495) (lf 882790194729222170) (lf 7449960495) (lf 7449960495))) (node (node (lf 253963) (lf 123159530528852) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 1080990368634028116) (lf 4228243495) (lf 4228243495)) (node (lf 184723389906960) (lf 1103512763743715396) (lf 184723389906960) (lf 184723389906960)) (node (lf 2007261) (lf 891809487940616234) (lf 2007261) (lf 2007261))) (node (node (lf 14295474325) (lf 1035913683048022044) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957911) (lf 1103489669972656136) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272279) (lf 6125012663782550487052) (lf 15101272279) (lf 15101272279)) (lf 3211559)) (node (node (lf 121506572230805) (lf 8633895976193365557292) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819292335) (lf 1130514567211335702) (lf 12819292335) (lf 12819292335)) (node (lf 195719848296484) (lf 738671708118220820) (lf 195719848296484) (lf 195719848296484)) (lf 3293521))) (node (node (node (lf 11074117765) (lf 918828887084204043) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 1080992565644050486) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206375243971) (lf 138001863180330) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175194289) (lf 891809487940616224) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433735) (lf 128652189450330) (lf 1433735) (lf 1433735)) (node (lf 132503030849709) (lf 136355549724758) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522515988) (lf 138003608223824) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227907) (lf 1071953475720052784) (lf 3227907) (lf 3227907))) (node (node (lf 14429642899) (lf 123156845396008) (lf 14429642899) (lf 14429642899)) (node (lf 9076626847213796245654) (lf 1130493675819008012) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 891789696731185164) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244337)) (node (node (lf 4228112411) (lf 131956429127724) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 1130511268944838682) (lf 14161584323) (lf 14161584323)) (node (lf 16040911015) (lf 6789149499130388987926) (lf 16040911015) (lf 16040911015)) (lf 3539291))) (node (node (node (lf 1188959098322862084) (lf 136351522578484) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267570048622602) (lf 1053965470590124090) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871693) (lf 1103500667773452336) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056419) (lf 792723697592254500) (lf 2056419) (lf 2056419))) (node (node (lf 5436219409) (lf 131956831207435) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 136354744500324) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 6493992579054663139336) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 1071964470836330564) (lf 3244301) (lf 3244301))) (node (node (lf 101165137297544) (lf 131953878057000) (lf 101165137297544) (lf 101165137297544)) (node (lf 34638576115755) (lf 1103472078591655956) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160269340878) (lf 7453313345080875483148) (lf 123160269340878) (lf 123160269340878)) (lf 3506491)) (node (node (lf 1335331) (lf 1117009267900710964) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 138001863180320) (lf 14295802051) (lf 14295802051)) (node (lf 2040039) (lf 738675003700281370) (lf 2040039) (lf 2040039)) (lf 3539307))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 1117010367412355124) (lf 12013838499) (lf 12013838499)) (node (lf 15369674949) (lf 138004682096672) (lf 15369674949) (lf 15369674949)) (node (lf 136355549855972) (lf 882790193923620890) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 106507) (lf 963870384875814966) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 8634112156672061128762) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 1130507972423172152) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 7010555471708161441828) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 136355146186763) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 16644964576) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 6789194527430081380360) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244303) (lf 1071965570347958342) (lf 3244303) (lf 3244303))) (node (node (lf 118759605043336) (lf 136353669611560) (lf 118759605043336) (lf 118759605043336)) (node (lf 1414164371814563866) (lf 1103478675661520916) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122609909481630) (lf 8781541968785162420236) (lf 122609909481630) (lf 122609909481630)) (lf 3309887))) (node (node (node (lf 1335429) (lf 837755301926486044) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 837769592289312822) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430101703) (lf 137999715794980) (lf 14430101703) (lf 14430101703)) (node (lf 15906726061) (lf 84667764391962) (lf 15906726061) (lf 15906726061))) (node (node (lf 112710479093893) (lf 1053944576715079738) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062952877965025420) (lf 1117019165116121164) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972619) (lf 1130522266477199422) (lf 14966972619) (lf 14966972619)) (node (lf 16577781975) (lf 8191183122324250886182) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 1116992773615435804) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1130488177992351752) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 7969660049559096819724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244315)) (node (node (lf 837756402579759242) (lf 136354743484456) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12685058205) (lf 1130493676490096662) (lf 12685058205) (lf 12685058205)) (node (lf 15772475619) (lf 855765297221861396) (lf 15772475619) (lf 15772475619)) (lf 3244363))) (node (node (node (lf 2483101701) (lf 16106455051) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 136351656394806) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1130512369261789222) (lf 1663051) (lf 1663051)) (node (lf 132507192090799) (lf 8781541976481743814682) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 647215) (lf 123159664312331) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1053959967663145046) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 1103500669249847366) (lf 6107619411) (lf 6107619411)) (node (lf 1126034063100707004) (lf 101160438923306) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 117110136348821) (lf 136354475507740) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669463) (lf 137997836746760) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272277) (lf 7305604284502109274124) (lf 15101272277) (lf 15101272277)) (lf 3162411)) (node (node (lf 990878240020267148) (lf 1117004869317263404) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 104466222612656) (lf 1103503964563554326) (lf 104466222612656) (lf 104466222612656)) (node (lf 56631493189671) (lf 693636808134836246) (lf 56631493189671) (lf 56631493189671)) (lf 3490133))) (node (node (node (lf 7231862348606289805445) (lf 1026915279751708683) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061861) (lf 8634031091878768312378) (lf 31339370061861) (lf 31339370061861)) (node (lf 1053955576127045770) (lf 138003608223786) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 679987) (lf 107757508788256) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 128657893703691) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080961229026328720) (lf 16644833370) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510330671253) (lf 5460866824533992112136) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 7453367412465659838520) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551422750854) (lf 1053941275965161512) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 171527639580724) (lf 1130504670935449612) (lf 171527639580724) (lf 171527639580724)) (node (lf 14832804045) (lf 738667307521572876) (lf 14832804045) (lf 14832804045)) (lf 3473717)) (node (node (lf 10671579287) (lf 1117019162968637484) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1130525562596212762) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 8191183113528157863958) (lf 127008828350631) (lf 127008828350631)) (lf 3391845)))) (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (node (lf 1017911383462019235) (lf 1053965470187470900) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 125907840311429) (lf 137999715483684) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098570) (lf 999883785980084250) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155211) (lf 1026920779927552054) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 1117021362931449914) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 1130514569493037112) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 828752496758816804) (lf 2007253) (lf 2007253))) (node (node (lf 3422773267) (lf 16644964491) (lf 3422773267) (lf 3422773267)) (node (lf 1387139475112869908) (lf 1080992568731058276) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122609976631495) (lf 5682263784414951669772) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178773) (lf 8781623067663315697738) (lf 3178773) (lf 3178773))) (node (node (lf 50029725442067) (lf 136353803845672) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227824150620029082) (lf 1130512368053829652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101313244) (lf 8781623033578455236620) (lf 15101313244) (lf 15101313244)) (lf 3195205))) (node (node (node (lf 1335431) (lf 136349911965724) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 1116994974383554614) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466157489704943750) (lf 1130534359360454692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676941) (lf 7305703371390492999706) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 1026932871938015243) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 1008923978502946900) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1130512371275055172) (lf 16040845519) (lf 16040845519)) (node (lf 1121531563521802424) (lf 8191237165519779430438) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10182981046450943836164) (lf 918820091930968092) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307680295) (lf 1103473177297993736) (lf 34638307680295) (lf 34638307680295)) (node (lf 23086178388) (lf 675616912067182604) (lf 23086178388) (lf 23086178388)) (lf 3522845)) (node (node (lf 18143888236565) (lf 136355146186792) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341807) (lf 1103483073842315286) (lf 4228341807) (lf 4228341807)) (node (lf 15772442787) (lf 1071938082556870676) (lf 15772442787) (lf 15772442787)) (lf 3457357))) (node (node (node (lf 4630683653) (lf 810742494416699399) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 131956429209654) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 1103503965637296166) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317913796782) (lf 1071941381092147226) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1302673) (lf 131955757334539) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 1053965472469172310) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 138002265931850) (lf 14430134467) (lf 14430134467)) (node (lf 778303) (lf 1071965570347876394) (lf 778303) (lf 778303))) (node (node (lf 47830836371475) (lf 1117021360918183964) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015642742935) (lf 1130534357481406472) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 8191048000041778364428) (lf 16711950553) (lf 16711950553)) (lf 3309867)) (node (node (lf 990895282651824268) (lf 8412679162496524402732) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12617973936) (lf 1130493676758532122) (lf 12617973936) (lf 12617973936)) (node (lf 13208400242012121219110) (lf 693636811356061718) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3211609))) (node (node (node (lf 581639) (lf 131952938418187) (lf 581639) (lf 581639)) (node (lf 32438747504683) (lf 8634040099078023069754) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 1103489672657010736) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 111056043720736) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 16644833291) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 136354877718618) (lf 3557187619) (lf 3557187619)) (node (lf 9003002017000365523092) (lf 666607513789169672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 8191327247407931654200) (lf 3211529) (lf 3211529))) (node (node (lf 12416376969) (lf 1053942375476805672) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 137998105182220) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 8191102043237306908684) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 14966579351) (lf 1080963978207084596) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021443) (lf 137999849668640) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805189808295) (lf 7453367393773962166294) (lf 135805189808295) (lf 135805189808295)) (lf 3539301)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 1117018063993864244) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027664488512300269574) (lf 1130504672546062372) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234498250) (lf 7231862351899992031258) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 24740152582149) (lf 136351656796214) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390243469) (lf 1117010369022967884) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 1103503966845255736) (lf 7449747535) (lf 7449747535)) (node (lf 974935) (lf 855775192826593318) (lf 974935) (lf 974935))) (node (node (lf 12013707411) (lf 136349911154716) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 1117021365884239974) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 666609713483513868) (lf 122609976533143) (lf 122609976533143)) (lf 3162391)) (node (node (lf 85231410240267290920763402) (lf 16106864680) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1548475) (lf 1103500665894404116) (lf 1548475) (lf 1548475)) (node (lf 6913040483) (lf 7010456383720266088468) (lf 6913040483) (lf 6913040483)) (lf 3162439))) (node (node (node (lf 1597579) (lf 94567328481320) (lf 1597579) (lf 1597579)) (node (lf 30239321546787) (lf 1117009268034928694) (lf 30239321546787) (lf 30239321546787)) (node (lf 1777863) (lf 1130500274633703462) (lf 1777863) (lf 1777863)) (node (lf 7449960551) (lf 828746999200677914) (lf 7449960551) (lf 7449960551))) (node (node (lf 253969) (lf 136353132675083) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 131956429455444) (lf 3154468903) (lf 3154468903)) (node (lf 1513254010252525584) (lf 1103500669115629636) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2056413) (lf 999890383050244134) (lf 2056413) (lf 2056413))) (node (node (lf 117110136283283) (lf 1117004868243521564) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 1130500272620437512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 675616915288408076) (lf 14564384981) (lf 14564384981)) (lf 3277089)) (node (node (lf 1279038238836817932) (lf 8633886968994110799916) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325111) (lf 1130511268676403222) (lf 12819325111) (lf 12819325111)) (node (lf 195719848542244) (lf 7231862348601457147924) (lf 195719848542244) (lf 195719848542244)) (lf 3211601))) (node (node (node (lf 11074084997) (lf 819749693805658123) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 8634112154473037873206) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385855918090) (lf 138001057775658) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1076488969238724782) (lf 828753594659684384) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433739) (lf 126452897726554) (lf 1433739) (lf 1433739)) (node (lf 1369121227842879504) (lf 1080990368768245846) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 46734814781461) (lf 134704670638160) (lf 46734814781461) (lf 46734814781461)) (node (lf 3187075) (lf 7969885249331675054128) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044239291965446) (lf 954857684640038952) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 7010591510958326464662) (lf 1130488178260787212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275530) (lf 828739301008474124) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506477)) (node (node (lf 4228128799) (lf 1053936877918961708) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1130504671874973722) (lf 5033746499) (lf 5033746499)) (node (lf 15504007335) (lf 82468741054486) (lf 15504007335) (lf 15504007335)) (lf 3440987))) (node (node (node (lf 1630343) (lf 1053941275965161483) (lf 1630343) (lf 1630343)) (node (lf 58827831861283) (lf 1053944574500356154) (lf 58827831861283) (lf 58827831861283)) (node (lf 121509793849541) (lf 1130514568956166192) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023651) (lf 1071975465952673824) (lf 2023651) (lf 2023651))) (node (node (lf 5435957257) (lf 136354743484423) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 1035953273654001764) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 693629111553441800) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 7969903274725300846660) (lf 3326217) (lf 3326217))) (node (node (lf 14563844233) (lf 102260621656104) (lf 14563844233) (lf 14563844233)) (node (lf 16711622837) (lf 1130488178797658132) (lf 16711622837) (lf 16711622837)) (node (lf 12913148743045081579550) (lf 7305703363693911605260) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3391803)) (node (node (lf 1297054836638056464) (lf 1080976072835170356) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 11953868503918561476612) (lf 138001057775648) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892581) (lf 909809593470238742) (lf 1892581) (lf 1892581)) (lf 3441003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1080992565509832756) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 1103490771363348516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1126030764498763978) (lf 828746997589950490) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 81000834017446539126980612) (lf 123157785698362) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 131956429389900) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 1130511271360757822) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 7305739406784581795878) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1116991674103791644) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 1103463281693196296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 7231790286609372577804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293463)) (node (node (lf 87421711769747) (lf 128657893703720) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548469) (lf 1130488178931875862) (lf 1548469) (lf 1548469)) (node (lf 15504023779) (lf 8781343814799604269076) (lf 15504023779) (lf 15504023779)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 15033491496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 1080981570527608886) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564237449) (lf 1130507971215212582) (lf 14564237449) (lf 14564237449)) (node (lf 7449927759) (lf 8781532969282489057306) (lf 7449927759) (lf 7449927759))) (node (node (lf 385035) (lf 1053958868151468043) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 1117019165652992084) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1130534361507938372) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 909823886718533674) (lf 2007229) (lf 2007229))) (node (node (lf 12147925125) (lf 136349911564316) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091751) (lf 1130511267736879112) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777879) (lf 693631311247785996) (lf 1777879) (lf 1777879)) (lf 3227943)) (node (node (lf 103914386186381) (lf 1116992774689177644) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819292319) (lf 134700241387542) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 6494001592850987663380) (lf 15369543845) (lf 15369543845)) (lf 3342673))) (node (node (node (lf 13221601413) (lf 94564040146951) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 1117021362663014454) (lf 22542605918217) (lf 22542605918217)) (node (lf 927853687049044106) (lf 138001997414442) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177905) (lf 999895880608120864) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695879) (lf 16106864651) (lf 1695879) (lf 1695879)) (node (lf 16174686383) (lf 125359358771290) (lf 16174686383) (lf 16174686383)) (node (lf 1531270608053633044) (lf 138004682096720) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 8191327243009885143088) (lf 3252619) (lf 3252619))) (node (node (lf 12282224791) (lf 1035922479140667432) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 1130494775330652172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287405265141786) (lf 909804095509102604) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309873)) (node (node (lf 6375596059) (lf 136354475638828) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1130512368456482842) (lf 15235326147) (lf 15235326147)) (node (lf 16577781959) (lf 855766396733571094) (lf 16577781959) (lf 16577781959)) (lf 3277151))) (node (node (node (lf 9740061023700435124228) (lf 837769590141796359) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884532267569981440010) (lf 131956429242426) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 1130522265537675312) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056403) (lf 828752495148089380) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 131956831510630) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 131956832206950) (lf 12550856883) (lf 12550856883)) (node (lf 65427317907527) (lf 6789140484234552836104) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260685) (lf 8781623064364780814404) (lf 3260685) (lf 3260685))) (node (node (lf 118757323341960) (lf 136351924568104) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638576050203) (lf 1130493676355878932) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926440472734) (lf 828739302619283468) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3522875)) (node (node (lf 2617548835) (lf 1008923976355463220) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 138001997414432) (lf 15369543875) (lf 15369543875)) (node (lf 16712081637) (lf 747682203089240090) (lf 16712081637) (lf 16712081637)) (lf 3162479))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1053941275965472820) (lf 15235063971) (lf 15235063971)) (node (lf 14295801989) (lf 1103473179177041956) (lf 14295801989) (lf 14295801989)) (node (lf 1925227) (lf 891797393312579610) (lf 1925227) (lf 1925227))) (node (node (lf 221195) (lf 963870385144250422) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 1080990366889197626) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 1103489673193881656) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224480056518695862450) (lf 792723699739787300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 136355146457194) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 8634112179761805312100) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 7453313342881852227592) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260687) (lf 8781623065464292442182) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 117653784674344) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 1130500273425743892) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025212121) (lf 972854491232206860) (lf 123710025212121) (lf 123710025212121)) (lf 3350935))) (node (node (node (lf 1597573) (lf 85771235835932) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 8486340043499488362550) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503843527) (lf 1103500666968145956) (lf 15503843527) (lf 15503843527)) (node (lf 16175177957) (lf 972862187813290010) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552966797) (lf 136351924568075) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062952877763625100) (lf 1080992567120445516) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714443) (lf 1130525565012131902) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 8781478932684030279718) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 837755298638151708) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930791) (lf 137997836353544) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 8191020978444014092300) (lf 1777753) (lf 1777753)) (lf 3277083)) (node (node (lf 837755303000948874) (lf 131956831207464) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12684992669) (lf 1130494776001740822) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 882786895388737556) (lf 15504007363) (lf 15504007363)) (lf 3260747))) (node (node (node (lf 4630585349) (lf 16107266088) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1026943872557416502) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081294923) (lf 1130514568285077542) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411994831) (lf 909811792493494298) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81605370723245044590002182) (lf 123159664746582) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 136353803878486) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 1103503967784779846) (lf 14430150867) (lf 14430150867)) (node (lf 974943) (lf 891820483057057834) (lf 974943) (lf 974943))) (node (node (lf 117110136283269) (lf 1117018062383251484) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841255) (lf 1103500665089097736) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777877) (lf 7453178237092054122508) (lf 1777877) (lf 1777877)) (lf 3195179)) (node (node (lf 990895282651873428) (lf 1117009267363840044) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12752224440) (lf 1130525562327777302) (lf 12752224440) (lf 12752224440)) (node (lf 65428391780423) (lf 6051225692985136201750) (lf 65428391780423) (lf 65428391780423)) (lf 3539285))) (node (node (node (lf 73735) (lf 1035922481624170540) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 1117009268303364154) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 138004682096682) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 1071964470836232224) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187857) (lf 16107962503) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 136354743484506) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 5682227753418909384712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3416479) (lf 882806687403638840) (lf 3416479) (lf 3416479))) (node (node (lf 10134659209) (lf 136351521865768) (lf 10134659209) (lf 10134659209)) (node (lf 12416639157) (lf 1130507969470382092) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 6789140486433576091660) (lf 14832803997) (lf 14832803997)) (lf 3506485)) (node (node (lf 12819095707) (lf 1117021361991925804) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 1130534358689366042) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 8191210135125922136086) (lf 135805726941383) (lf 135805726941383)) (lf 3424613)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 131956429193268) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1103478676735262756) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098538) (lf 1071941381091754010) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1269899) (lf 1053942377691824182) (lf 1269899) (lf 1269899)) (node (lf 1351104630041640972) (lf 136355549495354) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 134702523088952) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 8191183121224739258404) (lf 2007221) (lf 2007221))) (node (node (lf 5570256915) (lf 774704900767809564) (lf 5570256915) (lf 5570256915)) (node (lf 11363446580124630417428) (lf 1117021365750022244) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976631447) (lf 666609712812425228) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195157) (lf 999917870841004112) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 15033122856) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 1130514567077117972) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15101313240) (lf 6051225691885624573972) (lf 15101313240) (lf 15101313240)) (lf 3227973))) (node (node (node (lf 1597575) (lf 94560953106439) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 1080976072969388086) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564253893) (lf 134701314818086) (lf 14564253893) (lf 14564253893)) (node (lf 15906676909) (lf 7969786158045244817434) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980976582794) (lf 1053954470104891403) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 1117010369559838804) (lf 3288719399) (lf 3288719399)) (node (lf 1071978770998051014) (lf 1130514570298343492) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056427) (lf 8191246172719034187814) (lf 2056427) (lf 2056427))) (node (node (lf 12147925139) (lf 1008918477186629660) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 1130494775062216712) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509781) (lf 7231799293808627335180) (lf 123709622509781) (lf 123709622509781)) (lf 3178785)) (node (node (lf 18143888236557) (lf 16644964392) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341791) (lf 1130504671606538262) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 6125057704176870785044) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490125))) (node (node (node (lf 4630814725) (lf 810742499986800684) (lf 4630814725) (lf 4630814725)) (node (lf 819750800901554310) (lf 136354475720758) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979607107) (lf 1130525563401519142) (lf 58829979607107) (lf 58829979607107)) (node (lf 8855513644349823500462) (lf 8191327230915257237530) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1433745) (lf 136353804247126) (lf 1433745) (lf 1433745)) (node (lf 26941055115281) (lf 131956429471830) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134419) (lf 1130522267282505802) (lf 14430134419) (lf 14430134419)) (node (lf 7449862207) (lf 118753162035242) (lf 7449862207) (lf 7449862207))) (node (node (lf 10256632915856606773254) (lf 136355549249564) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322663) (lf 1103463281961631756) (lf 135802505322663) (lf 135802505322663)) (node (lf 2040025) (lf 8781343810401557757964) (lf 2040025) (lf 2040025)) (lf 3375405)) (node (node (lf 1302559) (lf 1117010366875484204) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1130494776270176282) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 8191048005539336503318) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3227993))) (node (node (node (lf 1122439) (lf 136350984929291) (lf 1122439) (lf 1122439)) (node (lf 58827026571307) (lf 1117010367815008314) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388872717) (lf 1130511270421233712) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 1071967769371164704) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 16644833419) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 131957099675738) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834291348) (lf 6051198663690790535176) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227913) (lf 8781623061066245931070) (lf 3227913) (lf 3227913))) (node (node (lf 14563860617) (lf 131953609588776) (lf 14563860617) (lf 14563860617)) (node (lf 16711622839) (lf 1130525561656688652) (lf 16711622839) (lf 16711622839)) (node (lf 6376087639) (lf 828739301008556044) (lf 6376087639) (lf 6376087639)) (lf 3424567)) (node (node (lf 14966841503) (lf 1116992775226048564) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 16844668960) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 882787995705966614) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359079)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 8634112153373526245428) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106338197510) (lf 1103486373316771876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1126030764565946594) (lf 747682203357724698) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 42334217805837) (lf 918836587893719098) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 136353132789836) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 1130525564609478712) (lf 5302214727) (lf 5302214727)) (node (lf 974903) (lf 6789194543922755797030) (lf 974903) (lf 974903))) (node (node (lf 14161191059) (lf 774704903854850076) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 136355549855846) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 6493920523659648335884) (lf 135804653068439) (lf 135804653068439)) (lf 3211543)) (node (node (lf 85232590831888008332066826) (lf 16643735592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107381) (lf 1103503964429336596) (lf 12685107381) (lf 12685107381)) (node (lf 7181475939) (lf 7231817312605183361044) (lf 7181475939) (lf 7181475939)) (lf 3211591))) (node (node (node (lf 1335443) (lf 98959536488459) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 963870381855916086) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564253833) (lf 1103483074916057126) (lf 14564253833) (lf 14564253833)) (node (lf 61030076833871) (lf 8191183115727181119514) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385041) (lf 136353133191244) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 136354475966548) (lf 4228243499) (lf 4228243499)) (node (lf 1513254010252525584) (lf 1103503967650562116) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2056381) (lf 8191327237512327004198) (lf 2056381) (lf 2056381))) (node (node (lf 10537312389) (lf 1117009266290098204) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730988573316399126) (lf 1130504670667014152) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272279) (lf 8191029985643268849676) (lf 15101272279) (lf 15101272279)) (lf 3326241)) (node (node (lf 1279039888305586188) (lf 1116991675177533484) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325103) (lf 1103490770423824406) (lf 12819325103) (lf 12819325103)) (node (lf 1603336999258325028) (lf 7305649324896429572116) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244369))) (node (node (node (lf 13221568645) (lf 819749699509993516) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1080990366620762166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 138001460477994) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 91264834125856) (lf 16175194349) (lf 16175194349))) (node (node (lf 1695883) (lf 126453166162010) (lf 1695883) (lf 1695883)) (node (lf 1369121227842846736) (lf 1117019165787209814) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 48933972254741) (lf 138003205521488) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 8191246178216592326704) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 963864884028997672) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 137998104789004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275482) (lf 855760899175350284) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522861)) (node (node (lf 6375612447) (lf 136350985306156) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 1130507970409906202) (lf 13356277955) (lf 13356277955)) (node (lf 16577847527) (lf 999881586956828694) (lf 16577847527) (lf 16577847527)) (lf 3473755))) (node (node (node (lf 1122313) (lf 131953475354635) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 131953878319162) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 134701986218032) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 6494001601647080685604) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 136354743484427) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 1053967672163516516) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 7010456377123196321800) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 972885277557784644) (lf 3178765) (lf 3178765))) (node (node (lf 14564139157) (lf 123157785034792) (lf 14564139157) (lf 14564139157)) (node (lf 2039993) (lf 134700106776596) (lf 2039993) (lf 2039993)) (node (lf 123710025162959) (lf 7010591487311040937996) (lf 123710025162959) (lf 123710025162959)) (lf 3440955)) (node (node (lf 158331889238032) (lf 1117004869854134324) (lf 158331889238032) (lf 158331889238032)) (node (lf 11953940561512599404548) (lf 138001460477984) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712081639) (lf 8191264178321450680342) (lf 16712081639) (lf 16712081639)) (lf 3457387)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 1117021362528796724) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893165251) (lf 1130512369127571492) (lf 13893165251) (lf 13893165251)) (node (lf 16175177963) (lf 855768595756826650) (lf 16175177963) (lf 16175177963))) (node (node (lf 95118293082253) (lf 1035930178205564986) (lf 95118293082253) (lf 95118293082253)) (node (lf 846773498580074636) (lf 136354475901004) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731143) (lf 1130512370872401982) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 7453313359374526644262) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 7527091322972686172188) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 1130484879457419272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 7305577262904345001996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326231)) (node (node (lf 102815008792731) (lf 16107962408) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548461) (lf 134700240994326) (lf 1548461) (lf 1548461)) (node (lf 15772459235) (lf 738671705165398036) (lf 15772459235) (lf 15772459235)) (lf 3342663))) (node (node (node (lf 1089541) (lf 125351036780555) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 1117010367546572854) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613961) (lf 1103489671985922086) (lf 1613961) (lf 1613961)) (node (lf 13503516619794991923246) (lf 7453376403172240179226) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647179) (lf 131955623100427) (lf 647179) (lf 647179)) (node (lf 7449600047) (lf 1117021364676280404) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1130514570432561222) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 855785088431357994) (lf 1941725) (lf 1941725))) (node (node (lf 14295408773) (lf 1035951070067343388) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 1103490769484300296) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885015) (lf 6789095450437302304780) (lf 16711885015) (lf 16711885015)) (lf 3260711)) (node (node (lf 121506572230797) (lf 837764094731173932) (lf 121506572230797) (lf 121506572230797)) (node (lf 860289795624386718) (lf 137998776270870) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9003074083391570215076) (lf 6789149498030877360148) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375445))) (node (node (node (lf 11074183301) (lf 94567328858156) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061863) (lf 136355549462582) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634004080183119200394) (lf 138002265882666) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507124990128) (lf 1071953475719790624) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433759) (lf 16643735563) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 126458870415450) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522401300) (lf 1103503968992739416) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260675) (lf 8781623053369664536624) (lf 3260675) (lf 3260675))) (node (node (lf 14429708439) (lf 1053936877918584872) (lf 14429708439) (lf 14429708439)) (node (lf 9076653868811560468630) (lf 137998104870924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 76971182915596) (lf 15101305045) (lf 15101305045)) (lf 3326257)) (node (node (lf 4228112407) (lf 1080989266438029356) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 1130514567479771162) (lf 13624729795) (lf 13624729795)) (node (lf 16577781927) (lf 999881586956910614) (lf 16577781927) (lf 16577781927)) (lf 3318163))) (node (node (node (lf 1188972292932182022) (lf 837769595577647158) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1417261) (lf 136354475753530) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1103503966308384816) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056371) (lf 855774093314965540) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 136354877718539) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 136354878718054) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 6494001586253917896712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 909835981749305414) (lf 3326221) (lf 3326221))) (node (node (lf 118759605059732) (lf 131955086164008) (lf 118759605059732) (lf 118759605059732)) (node (lf 32439015923739) (lf 1103473178103300116) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269340830) (lf 8191183108030599725068) (lf 123160269340830) (lf 123160269340830)) (lf 3162431)) (node (node (lf 2885984291) (lf 8412679166894570913844) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 138002265882656) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974501) (lf 792718200034033690) (lf 1974501) (lf 1974501)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 136351522177076) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 1130494776941264932) (lf 15369543813) (lf 15369543813)) (node (lf 61030076604459) (lf 84667764310042) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 100064886997046) (lf 352267) (lf 352267)) (node (lf 11068262641749675245580) (lf 1117019163908161594) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854107422429315212) (lf 1103490772705525816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2040053) (lf 7010591500505180471332) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 16644964487) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 1080990369707769956) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 8191327221019652587528) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293455) (lf 972888576092667978) (lf 3293455) (lf 3293455))) (node (node (lf 32437673631771) (lf 123159664312360) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 1130507970007253012) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709958095064) (lf 999876089399083020) (lf 123709958095064) (lf 123709958095064)) (lf 3547567))) (node (node (node (lf 1138823) (lf 1053928084040663068) (lf 1138823) (lf 1138823)) (node (lf 810742502000967812) (lf 8633913996089433210934) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503909063) (lf 1103503965503078436) (lf 15503909063) (lf 15503909063)) (node (lf 16175177933) (lf 999883785980166170) (lf 16175177933) (lf 16175177933))) (node (node (lf 6346382602072256233604) (lf 136351925231674) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 1117021364139409484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 1130534361105285182) (lf 14966972615) (lf 14966972615)) (node (lf 16577650871) (lf 8191210143922015158310) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801122309) (lf 8633913981795782049820) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638441930775) (lf 1103472077786349576) (lf 34638441930775) (lf 34638441930775)) (node (lf 189121973370964) (lf 8781316788803793485836) (lf 189121973370964) (lf 189121973370964)) (lf 3375389)) (node (node (lf 837756402512576650) (lf 136354877718568) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564735) (lf 137998775959574) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 81369229426708) (lf 15504007331) (lf 15504007331)) (lf 3342667))) (node (node (node (lf 1409392645) (lf 16643325963) (lf 1409392645) (lf 1409392645)) (node (lf 127005338427555) (lf 1035951071812173878) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829040083011) (lf 137999850012710) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407411994799) (lf 972862187813601306) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187979) (lf 1035945571099918422) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 1026943874704900182) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1130525565549002822) (lf 14295916739) (lf 14295916739)) (node (lf 909407) (lf 108857020432426) (lf 909407) (lf 909407))) (node (node (lf 7822230220957683957892) (lf 8634112140179386712092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841239) (lf 1103503963624030216) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 693631313797922828) (lf 16711885013) (lf 16711885013)) (lf 3244331)) (node (node (lf 990895282651873420) (lf 963864884297777196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12752224432) (lf 1130534358420930582) (lf 12752224432) (lf 12752224432)) (node (lf 61029808136231) (lf 693636808805924886) (lf 61029808136231) (lf 61029808136231)) (lf 3408215))) (node (node (node (lf 188423) (lf 1053936877918584843) (lf 188423) (lf 188423)) (node (lf 31338833158153) (lf 963872580879171642) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388921925) (lf 1130504673351368752) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 108857020432416) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 16107962379) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 1053968763756265562) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 630578716770140168) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3383707) (lf 8191246182614638837816) (lf 3383707) (lf 3383707))) (node (node (lf 12416376981) (lf 100061598367784) (lf 12416376981) (lf 12416376981)) (node (lf 12416639157) (lf 1130512367516958732) (lf 12416639157) (lf 12416639157)) (node (lf 14832738461) (lf 7231862344203410636812) (lf 14832738461) (lf 14832738461)) (lf 3522869)) (node (node (lf 14966579355) (lf 136355549380652) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 134701180551200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 8781505945485701529622) (lf 135805726941351) (lf 135805726941351)) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 136354475704372) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172895966150788) (lf 1130500274499485732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630361895557480490) (lf 6125057707475405668378) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1663115) (lf 131953610285110) (lf 1663115) (lf 1663115)) (node (lf 1351106279510409228) (lf 1008922878454431820) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465223) (lf 138001057972280) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 8191327236412815376420) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 810733698323644444) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 136355549839460) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211661586583) (lf 6051198665889813790732) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227925) (lf 1071975465952673872) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 126450683035688) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126003273486450842) (lf 134700107169812) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101296856) (lf 6125012668180596998164) (lf 15101296856) (lf 15101296856)) (lf 3260741))) (node (node (node (lf 1204363) (lf 94567060045864) (lf 1204363) (lf 1204363)) (node (lf 1026919682631049348) (lf 1117004869988352054) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630405) (lf 137999849701414) (lf 1630405) (lf 1630405)) (node (lf 15906480301) (lf 7010591495007622332442) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 131955086163979) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 136353669660756) (lf 4228259887) (lf 4228259887)) (node (lf 184723389923404) (lf 134703328395332) (lf 184723389923404) (lf 184723389923404)) (node (lf 2056379) (lf 8191264187117543702566) (lf 2056379) (lf 2056379))) (node (node (lf 14295408787) (lf 8486421093999130017820) (lf 14295408787) (lf 14295408787)) (node (lf 65425170161703) (lf 137997836435464) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384981) (lf 7305586270103599759372) (lf 14564384981) (lf 14564384981)) (lf 3211553)) (node (node (lf 15944730714125) (lf 6862999537914772619308) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309039) (lf 1130507970141470742) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 6493992585651732906004) (lf 1876069) (lf 1876069)) (lf 3539277))) (node (node (node (lf 9463472261) (lf 810742494416699403) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 1080989267109118006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 1130534359494672422) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317913600174) (lf 8781623041275036631066) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1695889) (lf 15033122827) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 136354475982934) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 963886882651390098) (lf 1130525565817438282) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1720439936224313406) (lf 1071975465952673834) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10256777031044682629126) (lf 810742494416699432) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322647) (lf 1130484879725854732) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 738667307118886924) (lf 52232909840411) (lf 52232909840411)) (lf 3440941)) (node (node (lf 2214846491) (lf 123156845772844) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 137999044395034) (lf 4765294659) (lf 4765294659)) (node (lf 16040911075) (lf 8781343815899115896854) (lf 16040911075) (lf 16040911075)) (lf 3277145))) (node (node (node (lf 1237127) (lf 136350985707564) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 123157785296954) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104460) (lf 1103490772168654896) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007219) (lf 122052099571744) (lf 2007219) (lf 2007219))) (node (node (lf 2214731785) (lf 1053967664244621323) (lf 2214731785) (lf 2214731785)) (node (lf 3691405347) (lf 136355146186842) (lf 3691405347) (lf 3691405347)) (node (lf 1761367) (lf 6124985639985762959368) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 891820483728162884) (lf 3260681) (lf 3260681))) (node (node (lf 14564139159) (lf 136351656099880) (lf 14564139159) (lf 14564139159)) (node (lf 1515701) (lf 1130534357749841932) (lf 1515701) (lf 1515701)) (node (lf 6376087583) (lf 891789696731267084) (lf 6376087583) (lf 6376087583)) (lf 3178809)) (node (node (lf 999903581552459926) (lf 8633913994989921583156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412128261) (lf 138000520839200) (lf 46734412128261) (lf 46734412128261)) (node (lf 16175128805) (lf 7453376400973216923670) (lf 16175128805) (lf 16175128805)) (lf 3408231)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 1080990366486544436) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504384708614) (lf 1130507971080994852) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1126030764565946570) (lf 6789149501329412243482) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 80999653353768227677749252) (lf 102263910252602) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 1026943874033811532) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 1103512762938409016) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 7010591501604692099110) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 1116987276057215004) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 136355549888618) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 6789068428839538032652) (lf 135804116066455) (lf 135804116066455)) (lf 3227927)) (node (node (lf 85232590957989897477251082) (lf 125359358771240) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107373) (lf 1130525562193559572) (lf 12685107373) (lf 12685107373)) (node (lf 7181492323) (lf 693635711844433940) (lf 7181492323) (lf 7181492323)) (lf 3227975))) (node (node (node (lf 1597587) (lf 102263909990440) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 1008923976489680950) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630345) (lf 1130504672680280102) (lf 1630345) (lf 1630345)) (node (lf 7449960527) (lf 7305793443383040573466) (lf 7449960527) (lf 7449960527))) (node (node (lf 647185) (lf 123159530078219) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 1117018066141347924) (lf 7449468971) (lf 7449468971)) (node (lf 184723389923344) (lf 1130525565414785092) (lf 184723389923344) (lf 184723389923344)) (node (lf 2007277) (lf 8781650069469870669862) (lf 2007277) (lf 2007277))) (node (node (lf 12147990677) (lf 1117010365801742364) (lf 12147990677) (lf 12147990677)) (node (lf 101717107957927) (lf 1130507969201946632) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930391) (lf 6051225687487578062860) (lf 136904298930391) (lf 136904298930391)) (lf 3162407)) (node (node (lf 86322065875085) (lf 819749696221659180) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 1130512368188047382) (lf 12819325087) (lf 12819325087)) (node (lf 1603336999258325028) (lf 7453223277486374420500) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260753))) (node (node (node (lf 10000375941) (lf 837764098019508268) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 1117019163639726134) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509478091) (lf 134703328297002) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192107185) (lf 111055640805408) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302663) (lf 128649974726667) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 1117021364810498134) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522516036) (lf 134705073340496) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3219847) (lf 8781541988576371720240) (lf 3219847) (lf 3219847))) (node (node (lf 12282159251) (lf 94564040146984) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 1103472078054785036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224209946) (lf 882782497342226444) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178801)) (node (node (lf 2080595991) (lf 1026943871886327852) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 1103489671180615706) (lf 13624713411) (lf 13624713411)) (node (lf 16040911047) (lf 1071939182068498454) (lf 16040911047) (lf 16040911047)) (lf 3490139))) (node (node (node (lf 9740061023700435124228) (lf 136351521865739) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884478223274941366282) (lf 136351924830266) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849485) (lf 138000521101360) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023603) (lf 6789149506826970382372) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 136354743804004) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 131956697989220) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470535) (lf 6125057697579801018376) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195149) (lf 999906875724660804) (lf 3195149) (lf 3195149))) (node (node (lf 14564139145) (lf 1053944574500093992) (lf 14564139145) (lf 14564139145)) (node (lf 1531963) (lf 137998641659924) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 7231952416195958210572) (lf 123710025162911) (lf 123710025162911)) (lf 3473723)) (node (node (lf 158331889221648) (lf 1080980470881746996) (lf 158331889221648) (lf 158331889221648)) (node (lf 13758931139) (lf 134703328296992) (lf 13758931139) (lf 13758931139)) (node (lf 1974503) (lf 1071939182068891670) (lf 1974503) (lf 1974503)) (lf 3506539)))) (node (node (node (node (lf 1138821) (lf 774704907143184412) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 136355549446196) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036163) (lf 1130514568150859812) (lf 14430036163) (lf 14430036163)) (node (lf 15906726117) (lf 891797393312661530) (lf 15906726117) (lf 15906726117))) (node (node (lf 112711552868493) (lf 1053944574500093959) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062952877965025444) (lf 1117018065604477004) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7449862223) (lf 1130514569895690302) (lf 7449862223) (lf 7449862223)) (node (lf 16712130775) (lf 828753596270444582) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 8633895967397272535068) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 1103464381204840456) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 7453151215494289850380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162395)) (node (node (lf 6862900449933387776138) (lf 16644833320) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548445) (lf 137998775877654) (lf 1548445) (lf 1548445)) (node (lf 15369789635) (lf 747678904554356756) (lf 15369789635) (lf 15369789635)) (lf 3162443))) (node (node (node (lf 872488965) (lf 126453166161960) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 1053942375477100598) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1777801) (lf 1130511269750145062) (lf 1777801) (lf 1777801)) (node (lf 132507192090855) (lf 891797393983979546) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385055) (lf 136353669611531) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 136355549708372) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 134703462613062) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 882806686598234154) (lf 1941693) (lf 1941693))) (node (node (lf 14295670933) (lf 1053965468576858140) (lf 14295670933) (lf 14295670933)) (node (lf 101717107859607) (lf 1130512367248523272) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 7010456379322219577356) (lf 15101272277) (lf 15101272277)) (lf 3309863)) (node (node (lf 103914386137229) (lf 8633913990591875072044) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819308721) (lf 1103500666028621846) (lf 12819308721) (lf 12819308721)) (node (lf 1892455) (lf 909808493958610964) (lf 1892455) (lf 1892455)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 123156845395979) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 7896125300132025040954) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576194228362) (lf 16844980266) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 811091) (lf 855785088431357984) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 16644137050) (lf 1695903) (lf 1695903)) (node (lf 16174686381) (lf 128657893703770) (lf 16174686381) (lf 16174686381)) (node (lf 117112149942421) (lf 1130534362850115672) (lf 117112149942421) (lf 117112149942421)) (node (lf 3285391) (lf 8191210153817619808312) (lf 3285391) (lf 3285391))) (node (node (lf 14429905047) (lf 136350984929320) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 1130500272888872972) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 972854491231813644) (lf 15101305037) (lf 15101305037)) (lf 3375413)) (node (node (lf 6375596055) (lf 1117018063456993324) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 137999044706330) (lf 14161600707) (lf 14161600707)) (node (lf 15503777959) (lf 792716003158392854) (lf 15503777959) (lf 15503777959)) (lf 3514795))) (node (node (node (lf 1122437) (lf 918834388870463542) (lf 1122437) (lf 1122437)) (node (lf 26941055131685) (lf 8634103149472806371386) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 1130525564072607792) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1859795) (lf 909817289648717860) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 136354878021734) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 131957100642410) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 6789149491433807593480) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 8781560015069509140550) (lf 3162383) (lf 3162383))) (node (node (lf 972878684649324680) (lf 136353132675112) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1414164371814629418) (lf 1130494775867523092) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269275294) (lf 8781478918390379118604) (lf 123160269275294) (lf 123160269275294)) (lf 3244351)) (node (node (lf 2886000675) (lf 8634040095779488186420) (lf 2886000675) (lf 2886000675)) (node (lf 14295867589) (lf 16844980256) (lf 14295867589) (lf 14295867589)) (node (lf 2040037) (lf 828746997589868570) (lf 2040037) (lf 2040037)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p38355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f047c780cb03da07a40f28ce1178e2f947d48fad1f5e09aa7efc7250ffa1e92135c10900ce021c7e680c504d63f6e0c98fd99f961c7a7c7cc031f1e1ad47ed8fd90795243648687069fb731947c78fd31fb60d2c62782b303fe01a41918c031f82326435a8fdf01ca0f2c0f880ff0e5a2d2c36982610e6e08f27efcc6504e6208c7c78fd31fb60d2c62782b303fe01a41918c031f823f1c64c80871fbe3f9c7f282c11901208e35a86b30d5e1ab4045808d038e209c13788229fcf01a412e823d03e21cdc408872c9fcb038c2458fce9fc703147f0cfb50e593f7e7ed8c030d6a1acc07480ef16de2d2c045804f1f76029c7eec16503893f6e7c78fd30646300c7e086b5178e019c1e58f2f029a1c4c369872d1fb23ebc0f84fd983523f5c5f28fad035a03f45b74fd78d5e3f5604681a29f5b3eb40d6808b16dd3f4e35a86af1fa30ef416083ca9f8f19f4338806f00e20d647d24f8f9f1e0efc6404f8f98ca09cc13f8c2b05022dbc02c808b05563e3c1b786af18063f047d88b4b1f8e06a405380cb1f3e068c191833d06762f945e38c4f0212271e0ff89c69f8f019407a8fc10556021c7e381ed19c23ea47e7c0c51f9b1bfc7e5c6d30e5a07ca7e3c6af077a0cec7b68c4e9f63016404586b50d6603ec11380a7006a05c40e28f9183ca3e327c7c36f04e6319435a86b3019a034c06e82c50582313c640827f050230ac5b78059014e06a46018f6d1696089c0b880351f1a07127b6c25f01ea3f0403481f10e621b6c376807c938f01a412f814d047a26be38c87fd0e7921460a68077109b1c4c425c8110dd120be397870d90261c32139c6af105e212c1398365138e0ef2139c84b077e320441782731f1e1abc1148c2b04ae313c4e3833b0779212e41782731f863e3c7b68c65010e1abc3568c991f2208a4615821504ce098c42689af136621444258b4b1902271c13880ff077a038c60183230916336c07b80c50dfe1b4c3b783629f23326441782731f1e1ad4357867d0ce219a418d831d00ba08ac10089c7189e0ef41ac826102ca2d2a4e3c2731f1e0b141608c4f1902097412b8c9918560dbc114482f905e217442d8fc318ca1ab433d8671019607b40f481e519c22f1c5f281091f6233447a78cc90a4613f44e34f8990322012797c10302123e424aac08f1e5d243611e88338dc21cfa417c6b30d5a19ec33881ed03d207946708be50ada153c6688f4f0a46162c4e442738d5a19ec338895704e620bc0f681e519c22f942b6854f12aa33447a78522905f24341398bc70d5e20cc4168fc31f1e1ad433e8669105e32641e582c1077a0c8c7c481a7004200d4088822b17320c746158307129d3e2660181a917ca04240a687130da6336c396895181ee07c2486c8330d5e25444ab890d03463e22417c6ad12ba1abc4a88c6504e220b44188fc3077e3f1a139c6ad12ba1abc4a8883318ca09c4139882d105e20c44ab8fc30d6a1acc0f48fbb17ca06344868c03038e07147e5816707953f2e0f486af058203f41de80e306460d2c2458c4f19b608f407b8fc98e7e031437087069f771abc7dd4fc799023f167d98cda845308a4011822e9f87300c7e0c1cd0d5e073c0e88be5178e3efe0468fba9f7b07fc11e4fbb822e069a7dcc2cf1f6f03143ab8fb590221bfa7d9c6ad01f20b3c3ab86d30dfe0314246848f1f4d3ec65f28c031f5a3ea404286af0d5a153c4e989bd04e2065439086d70e0203147d7c0f719b53eb60d481ab035a2e645b78fab80ae029a7d4c6ad0936125c7d3ccc91e9e33427d2c6af01ae03641de4fa38cf619c44ab856d12aa25647d0c5390a393e7e3578f9d819603341de4f9b80e23e661628f97840209327cac071058a08041274f93804a00e41134f919f1a2f927c7c5ff0bfa279a7c6c6af1f1702340d34f89831a2f927c3c6a706d2057c17e83569f0b1a2c1ff856309c93dce7b987709f071a2c29886aa9f03081c10486849eff057c1ac4f7d8d1a0bcc18e4f7b8d421a1c1b586aa9ef33ccc01d4f77873204dc7bb476990321da27bbc68705ea0dcc18e4f758d16131429985650272139a7b9c8190ebd3dc634582f5027e0c72404c2e704720cc23e8c8090cc91efe40787be8e4f1f4440c87269edf1b9c3e885529edb277c30089dc9ed701741154f698ac23d9a354c6a90b1d3d9e2a5858e9ecb15541c08f638fae1f7c3bc4f6190321f427afc6c10b1d0e36357838c8ec3203c3b04f5d86ea0f127adc2e105b6038a7acc4c30aa93d5e1cf86c29eab12f426b4f5384063d227a8c5130a160482290c3dd0a413d3e04784a107ba118a7a6c2d11e971cdc4088756871f1abc1cb838e9e931abc1c74f478196033c2bf4f45894e07ac7a1c5130af51df6408877c9e830e743614f3f80120014000848f09ea104c0a78f3d8f323cee3fe87188bb717442ed86849e730e5417a831a9e6f14542bc4f3581aa036c01d4f33840608143424f31811e1ab45a48f2f8946118a796c4ab01c512d624684b49e57157c2444f298f263c9e40887b09e4b04b410c803a9e470b0c3284521811e128422d451b8a4219d428d4f218d66163a2becb410a9e2d222bcc57d01be15e278fc225043a00ea78ec50d0a0605f278dc39f1e33159c36147e3902a1f8a78bc55f0d853c56341867503c607941ab48179032205a789c11f03413c4626384c90075) (ReplayFast.packedGroup 6 0x1b6c38b814c8daf019c0a6426b9fea0b1403886b50d661abc356833b077a093406880df039a07b40f2803903f208040e3846304d61b5c5f78bd116be303c6288c7f18e606b42a7828312291b5e0339009050a25ac36b827f05022d624b5c2b117fa2da45ee8ccf01ea06b424f8ffa850b1ad435981c716ba302c5e78bed18ba318c14281ad0a9e2452135c1e901a225ac5d3400d858a01c4006820104d6256a80fd01b0189405e80b80c4a03b203438b501b8e2e40664068702a02f1b7c382501581e631da809c0c50e0e0b4c3adc6e10eb540468078be303be2e6a807c1d703b62f12806c0090829402e3038bb8a01302140438bcea00f03e40788b42a0072f440eb8ba8a00320443894ffb80ce3f3a7efc067008603bc7e0c0771f6b03144d0cfb50dd1003600689a09e5f03d407c8bfe993313f40aa49a18d6a0f2c372c2c500e209ae19d824c801b1ad4358808b053e000435986ad004600d401c8f910dca326406580df039a07b405580a708c6071423281a9001a07a4135400d806a3e440fc86b50d620a7c04382b71342019c0068f2f17a231fc6398109093e153c30384531fbe0652392c7fd0e493cbe132826304fe1b5c645817116811b5e15b80870d5a126430389d304ee1d1436b8701018a03d45e4854f180100366078bcb17d230a460f810901ea003264cc6b5058a1abc7fd83bc93431ad435882c5053e1abc4b583bd06760d2c5d68ba904c62e8a4b5c0351f2200e435680df03da07a42318ba917462e6c5dc8bc504fe181c2a789d284d709ac5d346e58d6a00047fd86e492b71ad41e5485b842e26823b9c6ad12ba18cc4ad46e5806a3e4401c80230d6a1ac4162808b053e08c435786ad074e3e7c1de80ab014e037c0e681ed03d211940d4846307960d7c3728ba9174e2e7c5e28ba317362ee4158808701ea127c2a7827f10b63ee2372c6b50d620a7c356806704d61dcc30386e512d51dce15b808718e6307c5fe8ccf04fe03d424f8fb88dcb1abc356860712ba25dc4c882ed0d2a0cc43b586e50ee60e042a78c2904fe31fa135cbed18a22f3c6318c5d01ea0ac40428109001b127c2a7800c80031ad4358826b1e5e0a7c0fd82c500e20004045826b0d5e1ab464c8fc1077a0b7c06f81ed03ca09346708be50072118c668854f13253f060fd83bf069632647e04fc3835207c27e0cfc1086e10cc0c04fc1978e33247e08cdf0a7615242bc8ce109fa261a7e0c67b0ce2149427a8f210a3e261a64cc67d0d6a19a479781fb077e0c6c64c8c031f8230ac358867b0cf219c41338b4b087a10dc21f8cdb1e4232ec2de8cc919be03dc24783cf1f860d2c5e3851f09ea27ec10a8ac69f8701ac162807104a616fc0fa84151f673fbc39641fb9e5e30ac359867b0ce219a462781fb04b609645a58c99087a10dc21f816b02e232ec664851f19be13945e38b991e4213d426a8aaa83f73f0c7978c2b189e07ec034800101163ecc357900119020b04632808705663ebc80183bd06460efc11e873b101a3f1c38180e309160312801cc650566021c03481ed03d233845e38fa9018a1c0c36d873b1f7a0ca41df8c989f5f3ebc60146df8dbe1c640a650019e5e09ac35a86b105960a7a7ffc2ad00d23ee2797c00104d609f41498c651902021c1558f2f039a07b40f481e519c22f1c5f28c031f52019c07a80c51ffe313c7dc80f504be09745a58c9920023f327e2c24d06460532797c00104d60a4c6408c650556021c13e86af1e5e06a47eb8be52006401c16283bd06962f1c03381d71f89401e601800104d60a4c6408c65189e01a480182ab010e09f47e08fc49097212c39b500582ca2e62801cf2f03523f5c5f2800104d60a4c6408fff189e097c12e8b4b193240060b88c0303562e627ffc00104d60a4c35a8071058a08041268ffb86760f2a7f3c1d702993db602080769e5f300c000826b0526320463282ab1f8203d47fd82c5189e01a40ff8f6d06463f9c64c833d178e3cbc7fc4f6d9ff60b146278f6d169601a4070800104d60a4c64080f51f82319415580871fa605ac0f88bc70e5a3cbc36986ff0e2603140a78fa909de160c6704f6d800209ac7fd82c5189e0a4c7b68c809ffb204439b4ffb800209ac14986b50d5e0ef47f4c369079500067f480d100013fa65b7826b1fea300c07482c1010631947f4800101ae07b40f481e519c22f1c5f281ad0212019c7d48fc11f9a03141598c4f049a0c8c7fcc14d1f973f2c389400184d63fd460182c116de09f435783bd064600040d481ad1fae2f92000c0e91f82020c0f8872d0e5e1b4c36b87130dee025c0008005008e00fc0a68b99169605945e34fe98d6a1ac413582a518ca2dbc7fa8c0301d23f0416080831f6600ac01a82011f22313c5f28069056606b47f28b6f04d6300c01a8f9117ca06b463286b50d620a941008c4f056601a401c80e91f82020c35680df03da07a42318ce1178e33447d481090a9e3fa27fbc8130e413fd635a8ff38d620a8a7d9c26b0d6a1ac416e82a304d60b746408f9f019e031c13e86b50d5a027c07d845f19b6300c1e58b4b19a23f0419d80650112313c156825f1f653fc62468cda9fdf20443c94fed891e01ac0ed8feb818a1bfc36987b109613fa60ca8f8f818a1e96390827390261c02006c1950e421c9436b86df0e021e94062800d089d09ae1398c651806)) (q (ReplayFast.packedGroup 6 0xa143b98b4f03562d4a3b9c1b1035a2dca142cb77179206bc5aa413186be1ad435986690cf61dcc16489b3026205dc0b884e706de0dd441680cb03ca071482b8917050a03ac07a8b54905b1abc4164285874e1abc4a7825713aa270414289b4929f20c44a9819b129e04945c04285831a2c72098c13100423e44804877313660b24357828482631dcc4d982c90d5e04c47c89009050b20b480382c90d6619c4356867b01be07a40f68653050a097c5908b490bae2cfc291858b09fa2722142c1ed03d2066c7d18c6283370b2415680690d5a3ffc24586530b7e3d3482141318ee60b2480389b3055a08c4034867d0d5a19ec01a802f006e3cbc06580df03d207b432984630b7e04c40f280a7201204844ab908d03360a124abc317044d066e356895712ba3ee4225905e826300bc01b86ad01be118c01a82ad046201a433e867b033640240908131044e42344ab895d1f72112c4e94f2f806e00bc01a87730592401c4d982ad046201a435686af077a0d94113908d12ae25744188fb90916112c32984630b7e274e82f8c5c93671dcc16486af039a20b61b483bc8ee70b2c41687731676073481689b3000208c433c86710d621ab47d886070c6626fc7a785ed0cba27824dfcbfd03a22ee24d9c773105a073435686af13a625744df8257031e26cc59dc16b204d26ce35786ad137e0d7c1d386b50cd219f47c6803500420444429831f13662c76174907890a70dbc1134773905a02e40e682ad00d21ab4357877313a625744df825f211a063c2b78b2f164607fc7c68277006a008401b810302221d1c1158f31163a20342dd8b410db22cec1e8804b00351dce41681cd00020ab411880690cf219c435686af1f62181c3b99027011a3e344298035004203841de8365044e42347975027a0de2e6c0e78b9e8ee700044168fb10c0e073411886790ce21abc19e902d077a038481381db039e300459285830a26097c3b95027846219e433886ad16462f7412f8f4f0ee717b43b94fb1839a2fb40e781d1179e40b45d34853855a08c403486790ce21ab4303885304be3cbe3b985bf16bf17b47a7905e90a707343568b211682075c2318b23006e3e32416d07104be0004797882d165e2d7c84f482da0e2095c797882d00024214156806902e2214c6058ba316f6021c0ff81050dbf1b7c31d4853905a409c043808310a62d741b38fb0a04f3cbc4168001210a0ab403490a1174e09ac0a687190ffa1c1481380c4a1433cbc85080008c7701a4382873d018a18ec12250a183fe0b4a838c001055a08c403486790ce21ab43b9895d106217b431b8f4f1f7241c407a90a2905b000415682310cf219c4356836f21421dcc4ae8831105a17b483880f51e9e428e3038bfca1430ab4034825704be08cc85182d3165e302c7d88b5d2142317a852c27720270314139874485a7021c156806920260b4c31b875704ee1d0e4088742a14703ac80380f516aa3ec45f450a18106303a84fc06900020ac40439012a13b1ab462e8f4f18b5426e03482b10da7031437f86d30eae0b5284cc1ff0b8e091284bc0691f7a090c2e38c5aa12b0314849d0191f794246406873aa11f05345d3508d84ae097c594508583d242140b59006a10b40b4804908517da05ac0b38b2f170207d47b6908b8e62422640686eca10b05ac0b390850da61ba439681f5164a3db45bb508580d20ac437f8737018a126424e908504be18ec82150858d5a2d047a78b3e9edb01a412f8f6ca1070004158800d20fa4214843908303d240b45e68beb039e05ac0b38b2d16fe01940d58fcea10700348439085174a420c0e88beaa10f021c617508581ea2faa841c00d174a019c000907d0562031437f86d30e5a07d45f550818c0e311283fcc451e9e310a83ec493188d41ee03380c52036055283cc3091ee60e0283bc8190ee141d606f83bca0e71ab47a78cc0a0e303d45f6506f83a2075c5e4506d988a171c65e46f790261bda835c3231f791b9e3568bcd17ba171c7a78bda86fb1abc35685b30fc21b9c402866506fa2a2a834ccc120c233627c4c5b30cca3e243f0506780b2029a832c8130e89406680c873aa0c701a48215061894e40d282fcc451682410c0788f4ca0bb073c0d680c50132416e37f88110de9416602d80aaa0af022c02780a6a0ab1ad43598fdca0a7126424e8cbc8dc3414c821873f201a1b845a0879b2081414e35786ad179a311430383d315062b9c20a818f0dc71e7406286e30e11403639b873f0da61b84374879b20191b6e36d90518e060312827c0c50dfe1c0c36986db0dd21e5c806d00d00f5413606284150e06412e4068796a09301a40358c42a08f021c15886af0d5a411c2498b1115d22a1413782d10eae1b4c37f8737018a410c0c78bcca08f311c6609043093a1cfc370879b082a10641e984ef199641162518582a08707fc11f504187a6105281fc3d3207b13f420d503b8b8e105281cc08718a140de0458bef1f77073c0e88bd11f762ea281ac5130b0540ce3568499093a40c66398f4f18e140be30383d30a9e1152816c08d1f7540ae7a78cc6a053019c80b50278926317a135c10302123e445e7400d80020034135895aa04b019c0788269018a1bfc38186d30db61ba438b902380ee4086002814c981f03e42499012905b1ab44ae882d0c6e3ee25afc493168525ae0849016922b) (q (ReplayFast.packedGroup 6 0x118c639478d901a1e323cec7850f393eee32c864e9f4b416c0624fa18e0203123d2c37b018a1e940c94f99818a3c9e25b8f270dfd3e5e0778bea98f707347eb902698cf31441bd8c68981f06a40d689ff16c52fe684581f0979708043724b8586f6064a04bc06501ce025a5b9c03f00822dec5a789ff1709025e04b80791677422437c4b3382120532588c37b04e92c2e03881a29597021c13a42d3811a1ad435986af0042017402c82d2954b04c4183807506d2298e816867d0ce205e41178356940b019407781d11ff1266e80e8730860f28141838b730d6a266c5318b229337266c0988a0517a209a41b48bd294c705c41e54a05860e2dcc09886b30cfa19c433d8a0502e205cc0b28be117360d5c1dd8a6317c627a428f8423215527a635989e894c71acc33886ad0cf62b2a502c1310646266c5918065140a0eec1df83b917a63f1c5e4826704c203bc5e58bcd04020d2c1278b9b204e16fc2ef85d917b62f9424e8a6317c613f40a98a798e26204439681f494c7019453184ef02a61c643fe87990831298e07780650b06128c0fa8bdd0e620f4c51cc80d14171e5c20a4a05826219f43388a0506d20d5a502c3070bf62dca4f7c7bb0f0a1bf24f4c58f0af124fe0b58b22860f04c41b486b507961ad4359812313d22f4c4f781c5060e2f2c3568a050a9627fc142893e93ff022c4ff4a058d6a1acc0e286ad120a252c14289ff81fa0a4c83349ef82461ad435986690ce21ab433d84e70d562af409281c5129527a6091867d0d6a19a418e86ad143a1ab450286690ce21aac29e854b13fe15e42b68be293732f144d0c6cd178d249e15f824c914303144d0807885a7072c0d2413182620b4c35a83a7078a0dd41d486ad14b51dc635a8171078917ee35a816707890b4e35686af02620e9c4dc86b50789068e15f8f9682631ab435781a3144e17ec3b8813113d2320a098c6ad03461abc2fd89ef144e1dc4450899b0262249c0f283bd058a0b0450582d3154a319c12b8c129417068c4f4c6ad0d5e26e61ba8a8a924f1ab435786b50d6619a433d8b73038a249c0928a6309ce150c53c41318d6a1ac41178bd3077e2f444dc8bcb04220a7c09849b9845e0efc5e88f99179a097c0b88b228bf71ab435781a3144e1ad4334867d06de0c6c18e85fb05a62f522fdc6af0d5a228c50541a38d5a068c588835f0bf6083458e8b0a8bf717ec0d18b11147208bc35683bf06be266c35a86690cfa1ac418f829f13d226e4524c2e9042241e251cc6ad077e3e7c446899b17a228e416282c9179e28540ff825716762f2a51cc6ad147e19c4357867b105a0ef40f68be30ada28e47d08a4896231ab40d18a5b0d5a19a433886ab0a9629222fdc6b50bf60f12585c36f13d117ee35681a306ea296a0d1c5fb0d6a068c16983c4954b1ad4334867d179a30dc117831d0ee10b4e7d286b507963f4c16081e503d22f4c5cd83291f2e2f320d1c5fb13361ad435986ad0d5e0dbc5858f9f077e2c441de80d301c20aa416282c9142a08cc59d902d045e3e440d18035004200dc08181cb044e08b423180a504fa0b4c35886ad17fa16ec5fc8bff0cba119c55242d3942a01a40008c0f1666401c12f8b2f164207441694b33a0723eec6289033166609dc0779012981f2854034800102ee303c5d490391f76314463d82770e8e203438b814f09de13cc2c18c7e981f1acc07a8c0f03a207545e290ab8b1e15fa607c06905a631740448c0f18bd2cee00086b50d662f245e88bcf01ea097c5918b3b00a60b4c0b8827d050207140538b5296232c2c0f281e903da2c445f14b0b86de17ec8538bd502922c2c6348b0503ce3294588c37521552c1604686af034e068c35a86b3006a00840888b05044d2c2e35a82cb078d2b2e279856b0a3a16245654b058526072a50ad083186517ee35a86690cfa17ec1b7831a941704b409b81a48bf717ec3b8c99b0cd219c4356835f06c22874355854b141517ee34a82ed13361ab450a83810ee21dd440c880f0ebe1db41848331042a08e42fd8b0d162617bc58b45fb8d5a2c2c58285fb16212c2e2fa85f1161528563568a1d0d2a0bb44cd86ad0702286c3ba880f0eda0cc411c85f5142942b635a86690cfa320c5e9822f063942ae3568aef0ce219ec2b5856d15ae3e8458050a98e0e0312853cbd5205a2eba4cdc6ad13360dd44d550a3975a40b45e9499b8d5a26ac35686690ce21aac2a5899aa1430ba4185509f85d20e02846c463193d42160348fbd179d41fe1748308a0e341cc64f506f993e1264653505f83ca0ef2816c1e320593eae04686af1f553ffe04686af007e01045b28b871f5704440db81a49f470bb41d483809e9b2f3c3038bdc8afb15f4591456f831e15bc5f14f31821241ea797c2ab055a30ba64cc4ab0afd274e0338c6318b609ac0ef8c989393126c24b907e936715b45e2482d8d5e07a419e83bc8ee703ec82b422f82223e42098c2cb0262420c16486b50d661ab41ba882d01be07943298773038a04d44af81710596420c16486ad105a037c329822f04ca1764596422f85921ab441680df0c9e194c1b789b3180e17bc11749b385921ab441680df12a717643294773922e037c06580d10ee6253c4a989b3035a17645f549b38bb22f324a9c5d916b5253e06580d11f551dce35986b10d5a0a1405380ad004a016c231847e850b) (ReplayFast.packedGroup 6 0xdec6174fdb821202147ed503385a603bc0e680650d6a1acc1969033035207140e381f100ae0f1c3988733101a1ff437687b700f2032c0688043008a305c64d82930156119423a8ca1096a327a819c2d3065a2f54042903301de05240e680cb01a20194650903d007a00fc021804516ca305c64d80a7015227fc13e84752156327c12f82ad091a3ee282fcfb500f940f61698bd5021202140a481ef01de073406f80d100ca1acc35680790dd2204436887130036053c1e684ef08c615e464f858f07a20f4c64d842d193940ce0ff8c549f5705d42c74f9781de097c1568850934316fc32948c3839a037c06e86ad18a207fc15980c5048a40cc2df86531901111e07781cd01be037403286ad10a201dc15982bb000e09042df865318c90b4e0f3844705a63e5c62642d39342079c81680df01ba1ab486588c320e20b4a461c6b30ce21ab433d80870112317484e8f4f09fa148c2c588c285a7432c4d081e703ca40b40e6806505a631545f680ef207a3eac062503d81be037435986710d5a1abc33d82bd18ca194c2f4858b0a46316c27e83ab14d13eae4d08bed01de40f486642d3a16640f44d081e5039a019416980051ffe053415a901e85a742cc865903d134207940e680df01ba035c06880650d5a1abc16981a5006a00dc0818463029a1c643fe87050f32031415a82b7049e327c65385bf0bd240fc64e4957856a0aac63442d3a19626840c28aa503ce079481681cd01be037403286b30ce21ab4357867b05a642cc4ab80c5056a0adc1388ca70ca617a42c58523193a2dde27e8a6892af40f44d081cd00ca1bfc3818811101a1cb438b814d020a41e45aa8fab16ed0b4e0d48185154a07940e680650d6a1acc04880e70396025c13e826d0506031437f88110e5a417c1e2820105a6255a865d03d1342079c0f281cd00ca32946008c6301de021c15a90cb018a433637f870310222034396871720f1432e0f386ad218e333c7a78cc7091e3362863c0df01ba1ab424a8499198e338485bc5e90ca540f681e81e70646111c6268c63030a2a9406f80dd01ae0344356824d007218d42318ce1215f181c667503d888e40f47cbcc2f088e27244d081e518763e5c0c28aa5039a037c06e80650d5a021c15a80c50e0620343cb90af188a181c62786530b7e40fc2eb8c42a15f111c4e489a101be034403286ad1e9e118c85b8c4293931ab44e4503d81be0374356903d20e3127c248849b1f52194c2f48cc0a07b26840f2903d0f2e1e6440687fd0e061c648578c5520e20adc31a8ca6a15f40f43cb880d0e06073403290c717da03bc85780890c6a0314864c2bd18c9431e81e8797101a1c0c0e68065010e0ad485980c4a18b037c06880650d5a307c7a78463183a42de1e684fd082540f681e90af864607940e680df01ba035c06880650d5a1abc12680350072069423181a917fa327c62e80ef010e0ad47e7503d864626840c28aa501ba035c032903d0c0e094c2df85df207e316a81ec3231342037406b806504a616fc81f86350bbe3322803c5bf049d268681681e7178a07945d78447174a268431ac0df01ba1ab44a9444783ce079481681cd01be037403286ad088e18d45cf8baf178a03bc15c90b5216e0314381880d0e762e9c0ff82450b7e194c4d04fe18d6a0f1a31ac075207a18d4077900717dd18d681e8447030a2a940f381cd01be03740328fe104be2fbc62886350ffa42ba7f0c447039a3f8415c8850a1873ef45f6485180ca408c3ee873f047a00540038850a0470194378871b2045430624f8fa8a17f40641214fe1888e07940e680d100ca1abc7ff8bf501de01dc37486ed1022203438987311fc142f65fe8f4f17f542be399871920f140f6859903d215e079c63190bd0cb242ea85ec0df01ba1ab432790bb8d9a319285cc7fd0f0142ce07780f317fd42be2238185154a079c0e680df01ba019435686350ffa1c64399907918021b347dd8c02a0f3073406880650d5e3f8281ec447030a2a940f381e5039a037c06e80d100ca1abc5fa80ef18aa18d43fe87190e663f860a681f1020642ba223c185154a079c0f281cd01be037406880650d5a111c19690b317ea329412f8235047203bc6348c55010e3f843278ca7093e181c0628c9f0e063d3c231880d193a0f343cb903c9fc31964653849f1f8703147f081f4888f079435a83c7205a41e45a8803f03ce2f1485a81e5175e0ae45cf80ef039a019485b80c50e02204c36a86ff10221cb437486f5030a2a9406886af00ee08cc2238fc30349111e8168b9f01be0344356803702060444231801b16e22ee422381b1013141e681681e7178a42d40f28baf05722e7c07781cd00ca42dc06286ff10221cb43748fab16e2010403b825b174641e44ff50b7810e2e9a85ac6ad092e126c5dc8f4f176d42ce0f28065065a3ffc5fa80ef00ee1ba440886ff0e2641c4858c2b318a942be0d481a4a0e307945fa80ef03ce32940e680650d5a41c45c38105029e13f464e8f4f193e022424b80c4a0e307945fa80ef03ce32940e680651f562d9404180c5092e124424d9070a15731a41968ba8a0f306a481681cd20cf07c45cf505f839a07c45f44635856607fc04386ad0e0a1cf406282450b7e18d43298fa919c1416e35782c120bd09ce00d80c504e61b523a5c7dd0e9540e632c864a9ff32f941bd8c649fa7)))) (q (q (ReplayFast.packedGroup 6 0x63487c82832202001c0218b7318162d645b18274a2030b4c80490eb039a019431a90c9114143fe23284b096b707f45ad4be980ca053a141c1ad17da2fa40fe828304e943e611990c9039a037406b820121f2093287ec2d30466402487581cd00ca18d486480c50e0a1ff43c08703101a1e5c06e80d7082a43ee2df825321f30c8c1d850f78046093a87ac2d321e72a94878cf4d17c943be3038454a1db07340f850c9856a4322803c703101a1e5c1e6803900ca401c20a50eb8c6a12742478cdaa1d313bc873c109029d43962318c5ca1c741c460050e1a1121ed285bc6ad216d437e15a837b002e00640cc844d04f5413e032904ea1bb1b8c20c50db9e9e333a86cc4fd20f5423662a82d32012037c06880650d5a010c0fe801b04ee0f34303908ca1af08cc06f80dd0d6a1ab486b864f001a0f1a86bc6b10c6a1972829d0531992125466850d5994a07ac5d750d380ca010c132807721a31bb4406875905a918d631a8232a19f1bfc062463b92ae0abc62a42338d6a08cc0f483c71f9a18ea866d009179e07fc39e50cb8bae31c285ecfcd17a142d61bd8a6e8c7708cc0f4863b1f533ea415d82bd18753ea662782b9194d18ee859823303d218ec85a8c4f1806329c6708c6505a62f9404281cd00ca3ea4062870110261d1439080df01960344356837b03fe09d413e8fad032e153c6688f4f08be33242328fed19b542d6859823303d218ec16986ad0d8e31346528be318c60dec85a8499093a40ae8158ccea16b318c0ff82d317c602140e680df01a2019435680c50e021c0c409880d0e8a1e5c13d8607199e3d3c2318cc7079a40ea7e4c6cd18a928e62e38c468e0f181c539423384661c1c5d3473d9f9208fa383c2330c762f1485a8ba50e7a0b4c5cd8085039a037c06e80650d5a0acc85e8bc70ca616fc865823f0e7e1f743838a38a197097c7e68ba8a17b08cc31d86c7178928e606280ef173d18ee11982d30cfa19c435686af03da07ac1ae8baf17362e9431d825f17522e9c1bd8fcd178e28e411c8633144d28e611981eb174a18ec12f8ba91f9a0b4c5cd81ed175e2e9c1bd873d010a0ae45cf80ef039a019451c8bef978e19e433886ad0d5e09ec54187450bda204c7a78701177212640624a3983d608cc5d2863b04be2ea47e68bc705a62e6c0f68baf174e021415c8b9f01de073406f80d100ca1ab43038637177203147a784630e062edc1e68a388c7708cc0f58ba50e7a0b4c5cd808503da2ebc15c8b9f01de073406f80dd00ca1ab431d823f0b7e194c5e385c7176e3d3c5dc8499018a1c044098745174e0dec303827a8e7b07fc5d3463b83da1ad41e381eb04662e7c07782d3173602145d281ed175e0ae40e680650e7e1f7438380c50e7620343a380df01ba1ab45d381ff06f609ec31b8fbb178d08ce119873d0c762fba843c6ad0932127485e5083874e3f82819cf4b048518ee1698bc9065a0ae40e680df01ba0194356808521662fb40ff837b07621dfc3c0880d0ffa1cec31d82451342300a5f7c23317de2fd27a5cf4b05a92fbe119907118021cf48418bef05662fb25f7c2d3179202140e680df01ba0194356903306522fcc1df8bef01e2421c60186530b7e0b543ac880d0e76410c5f6508797de127c84d508384c2097c5f983bf17dd41c60f68bf4a07b2054403c8070cc940ce03281cd21861cfc3ee871b16653f4e0ff837b16b709f413a49c9901a1c5c599473d97d608ce0e6806501de2d6c0f68233189a272439e8fcd189e30bc84382b71f853f3606f80dd180f1ab47dd473d96b608cc06f80dd0d5a30cc4ad9083088f194c2fb864e846707b407782d3039a037c06880650d5a111c39e8c070e621ccc40687fd0db21bb438b87051f9a01dc12f823504662f4463f80850212031400d8497079a3f4a7e6c0ef039a01940018005029e3f3412f823518fe031427e8491092e41cc6394fcd81de3e5e032807c980f03bc5e9c1cd03e92d8e13e894e8e7b111c19481ed01de07341df8c950e7a304c5b188c38dda203439881f48e7b0b4c5e9808501de07340328c0f18a63f3415980c50922125c24d90731915111e07782d3039a3e5c2238bd1179e0acc4288261077e2f4a223c1cd1f2e03bc032808502122ccc50287130e3206a40d688110ffa1ba4382873d16c6230c1df844696c7019412d804300ed111e07781cd088e2d8c1308b5d05662142223c9ff088e09846094b5b81de0b4c0e6806516b6301c7cb903317aa31a40848b33140a1c4c0d481ad10222d94374807913fe010c60b5033839a2d6c6038f9701de019435a82b910a2096c819903d02122ccc5028717035206b4406877f078e0ec41bd8b5d13fe302a81ec2d301ba40240e680cb00ca2a945e88bcf05c607fc32c8bdf17ca124c30380c50dce1c0c8488244a067301c0e68b5b1f2e052433e867106ba0b4c06f80dd0cf21ab48198aa517a22f3c16f864f17ca3d343038f4f0dce17b452a5033839a0ae403286b502122ccc5028717101a1dfc1e382df076206345204c0796b60b4c0e68065179a30ec5998717101a1dfc61782b506f60ec25adc2d301de01948198bcd187602148388b5b207a06a40d58b7f129e09f461782b506f63f844ff8c072157010c0fe82750e8e20343768078a0f342243ac503d85a62f3407781cd207941c61698bcd01de07340d6903d9fb6) (ReplayFast.packedGroup 6 0x43bc6458b6913fe2eb460f510580ca440e0048078a20306a40c490d705a640240e68bfb176e32240d68b6713fe2eb460e45fb83520b4c80481cd17da2e9c62981ad16ba27fc5d68c0a83df1c0440987a10e8a1c8480481cd0d5a07bc2fd8197032a005c876837b193a329c7a790ef193d43b662a8b87a176318a2fdc1cd0196034435681a90bf6438c8768c9d17ea3d3c0d581ad193e2e1c5b2860700ae114c23280a8a1db1ab4357837b16b629cc7a790af8d9a42ba871cc03194e3eb41bd827d0332005413a45fb8bf62d62843c709018941c65e2854f17712e5e670854f1f4d253e0c48233039a037c06e86ad172e07b40f5894f2156421c8718b851e9e42dc837837b21d63f6c83850eb978e12645dc4b8583d607b40c482d3201207345fd8fd91709438e62d90b7205d42ae85582b5056e327485b8ca6a157315462d90b72191421e4a78b9703d607b40c482d3046640240e680df01ba019435680c50e02204c3908745170a3d3c85b8bd3210e064c00a810904f6402c5e35087972e253c5e986ff10221cb40f681cd06f607cc5fa4bd38dfe204439690ec970b2edc62d8c9d02122e124a7cbd30c6a253c838d0871805253e0c4902f018606340d490d705a6402403281ab035a419c249849920e62e345b489ff129e307c13e90aaa0cf3fc47d3502fa13a12646324bd3972e07b431a8bd31ff743248854bd3972e07ac31a818d0352062486b82d32012073406580d100ca1ab406286ff0e022044409872d0e421d143d08c2b16b63d3c5e98c0320e22ff486f860708a209e4232809504fa02b45aa4b5b83522fec0d581ad17162d9c4ff894f16b63072615c2d3046640240e68065018a1c0c40687170312037406b8c5b174e2ccc19185df04a52e5e0c482d3046640240e680650506431c81781ef0c6a000415b80c50dfe20443968b97185607c46004c2b972e08cc0c4828305a640bc0f7863500020adc8639009039a1ab42a78c2b1e9e2ff47fd8bb8985706241699009039a2fec7fd8bb6972f0b4c11990090312431c0e68065050640bc0f7863500020adc062870110261d1435681a9031a30ac5cb8cc6985706340d482d30466402486b8189218e07340328283205e07bc31a8001056e0314381880d0e2e1e5c38088130e8a1ab42a790671e9e2ff45dc81ab035a2e345b489ff129e09f46155067831607345db856d17d140be1198189218e0a0c1699009039a019435681e9200e0dec15a80c520ce1c0440987210e8a18d40c9801504f640bc6638ce11e9e42ba817c189205d431e06f80dd0d5a42348608cc7218e436a846d0b7198e124466050678352062414181e9200e0ad41bd82d32012073403286ad018a1c0440987450c6a419c6638ce1172f30047a781ab035a333c5cb8b6d0c0e253c13e8278a0cf401c817c54f0d9a3e9e3568fa6a00f1ab464e8ca51e9e153c64f4283a13a153c631418985a640240e680650c6a43ac0c48be5179e401c15b80c483130a0c31a86ad0d5e06248338a73205e07b462a8ca7220a181c64f502f83121ab4357906714e640bc31a82d303de00043198a710bee29d2833c189205e0a0c0e69067211a07b48388fdb175d423681790eb0c6a0b4c80481cd00ca07bc000908d018a0adc8848109174d423683390e30212441a833d02f21d618d40c5908d03da44248804189831240bc14190eb0c6a0b4c80481cd00ca443c83380c5221a104433886ad0cf6148c0f791030001419e81782d32012073437f87011022204c3968721032a0424833510f831240bc14190eb0c6a0b4c80481cd00ca064487180c5221244360f6910b98aa0adc653510985a6073406f80d100ca1ab40f78001056e2e9c63184fd0a9e2fa462e871908c61ff41e687990825438e381880d0e2e1bfc408872d205e0a0c0e681f121c5441e81790eb0466037c06e80d701a21ab45e2854f16c62ee2817c28321d618d41699009039a01940a481e921aa315465382b7018a1c0440987a1220a40bc64f510585a608cc80490eb039a01941418635194e315415b80c501be037406b80d10d5a2d8a0c4c18d031242340f68635211a00040f484110ce21ab433d85232202440e15b8ba718c613f431c8ac2a20342340f490d7077e06a414190eb05a640240e68065018a1bfc3818811101a1ba438b90e3035a2e8c5f484fd192a2db44ff8c29175b099c7ef4ba380ca2eb45a889ff174643f6021826700ed438e0e6806521c62e7c87cc4fd029d42360d4828321d618d486b82d3201207340328c55194e2fd415b81ab035a03145c38b650e0227fc4a78813182e09f436a874521190a0e875863505a640240e680652192031414190069373402487c8199021226e287ccff9218b0dec3668c6298570b4c804827504f207f46158c290c0e4312803d0eb0c6a08cc06f80dd01ae034435690f516c7401c231428385a6402487581cd00ca18d486480c50dfe2044396828321da0a0c169900921d6073403286352192031438088130e420dec5b18192a1db43b45f64b5997da06ac5c0428385060b4c80490eb039a019431a90c9018a1c04409872116b20dec0cc8b63802e43f25acc1a905a6402487581cd00ca18d486480c50dfe204437490d717da06b45ae89ff1816010c03c428383520b4c80490eb039a019431a90c9018a1c143fe87810e02204c3a290d70596)) (q (ReplayFast.packedGroup 6 0x319461782bb05061b4c04786ad01c2117c2328b5a905b1cec38b82bb03121abc1de8323212e274c1308ba7105a314a7edc0f120293f660798c5e9747009c85d46d3804e153c66890c103b6021466580f317461b4c64f82c5058231146398c2b84be426a5e9c25f05a92e8e2a78ccb01e6009c66890c103b602140c480650d5e317415b80c50e06203438b873b17a6064464f83bd06462e8a5e9c2b703121abc62286cd193e0ef419180651f7a098412f8c8b077e31ca369c54f03231b3466840278d5a0644013808f1e9e129422f8463198e11941e683d7196e011466c808500ca03cc24786d305520b0c16382c918fe3134652825f03b23f02369c48f01e61ab432985bf09663ca45c240278322333c042806519b203cc246802705520b0c16382c918fe3134652825f03b21b4a013c19119b2009c6318c1d17a5307e12f8a0a97a71ab432985bf0322333c0c486af185632941de8bd3183e3d2e2468065208130ae35686530b7e1234079808500ca0ad406287010e06204c40687210e8a1e5c86f8b85183f175c6634b8580ca1052013c191199e336406a80cf0952331c5c28ca518c6009c60ec1cf1801282e7a58fbc804f1abc0c483bd0322333c1e9848d01e6009c04280650d5a2f4c20a85bf0c96282c155865918fd282e2468a0a97a70c8c667848d01e6021403287970f3220343fe87030e3203141598c4d17470d2c5999070970b064406780d5091a03cc013808500ca076463182b51417031437f87011022204c3d8874509661194224846708d209e465b8b6d04fa41624e3c06509361b6c0328a0a8323064416382c305520384069854f03b6021403286ad138e3d3c22f846308ca0f5c5c28c4718ee3304658825f01e2126c0228fc0970b076c042806501e612447f549c780ca332c6398c4501e62f4a0c8c6ad0322111a4adc1890d5e0ef41918c730bb20aac4e38c44929f3d6c1df8fc68323009c0c8894f0a9e076c04286b30ce21abc33d84a9094a32f45d1852320e213f42c58a68929f153c0c486ad12b6193c3298c5d011e117c231846518be42740168f5b129e31442ec8f2e92b7129462e419183121acc35886ad03220ad44ad808f1e9e129422f84630c9e194c2328039005a00941eb80e30912039404f80fd0bb217bc1158b85183a434c638495b83220ad44ad41918a9e1ab462e8191011e1294016846297a712445d6c25f0da52e160ed808500ca126c4a78c23188e31dc12d86d292b7153c0ed808500ca332c0798491018a1bfc40887b1092203cc25b42d3800a01e20c8c54f05a64272013c18d0322256c0138b8505922f4c6524b85978a06243578bd3194a0ef41918a05180118d601680e2804f009c04286ad170a023c252845f08ca2eb415482c9194218d48034bad8d5a2eb45c2c0270a9e256c0c8818d03121abc8388c9f05920ef41918a0517f92da61559024804f153c356837b16d2009c01680db21c9256e0c781890d5e01bc5c28bd3194a0b2441683bd0696313464a826103120b2435783bd064601943568cd901e6307c4ad8cce983f3364042848d18c60acc84a4bd386f6318a5c2c06f16d22f4c80382c9031220b42a7818f010a1ab45c28ba312b7023c25280e30c9e0b844ad4ba3999612445d14b8580de2da42a78b8497a7063c2a7806f16d2126c5c280850d5a2e8c04784a508be11945e982a90592253c6504bd38d5a02140c7854f09362e8c5d6c4a5088d2e8e0c480650d5e327c66582c9105a03cc1de8c8b06460d2c62282b3121b07fc130890d01892e1603781890d661ac43568c5d011e129422f846318aa0f5c164882d0912038c07e895a96d30dec141837b05a7153c0c486b30d621ab462e808f094a117c231846507ae12241698b5b98be253e042863581e63fb2169c2a9055e038c07e8c50846742dc66041ef99c213f45e34189a16608cc16980df01ba1ab40c481ef17b63d3c85b90f48bf71b1c652426b86f606620f7c94f03120b4c1199009039a037c06e80650d5a1abc0f781ed03d642ac31a826b170a3d3c2fd8b5b0e42204c38080c521d641bc1bd8a731fb618dc6014b5b832a065c084837b175d17ee06e80df046606240f690ab05a640240e68065205e2f4c062426b8c6a07bc0f6894f03121ab4357826b0bf62d6c7a7906f06f629cc31b906696b73324829879f892641ca2fdc26b0c6a037406f8233031207bc0f690ab03d6253c86b82d32012073406580650d5a031437f87011022204c37487210e8a1e8487185fb1e9e1e7c084819906f6327c88190ee8f3f2ebc5dc90df21dd17ee64e837b16b509ae31a80dd01be08cc0c481ef03da42ac0f5902f185507be4a7818905a608cc80481cd01be037431a81ef215607a400082b717da2e9c13585fb1fb206522fdc23303de18d406e80df031242ac00082b717da435c1df8c53213a431c4a782d32012032c068806503522d640d68b5d13fe015c60580a90086099c23280770dd220443cf863908a507be31a823321ae0624863894f05a640240e680650d5a031438088130e421e840f783bf03d200042fd8195002e04245db8ba71e9e43bc5dc45fb8d5a44047a790d70bf60b4c80481cd00ca031438088130f421bfc40886e9129e2da45fe910521dd2da63568f4f03520b4c80481cd00ca031438088130f421bfc40886e9129e435c0d68ba3220a) (q (ReplayFast.packedGroup 6 0xdec24c848d0896420c66d82c70465420e35686af0312122c1d3867d0ce2420c82790532226313c830832d06ba289a461c8c300f94106364904121c60ad404281d900ca0314381880d0e2e009c0c491070b0613bc88e911f21d244641418cbd20c22ee288fc6ad12a544760c491070b0613bc03290e72225446e15f8c06a233009c0c491070b0613bc87182b5010a076403280c50e06203438b870110261d1437f88110f620dec2b590e903fe09ec2248283096a445e8348bbca22b01942df873d04be432a889ccc920c22f1a141c1d9010a0a0a883c4a70956332287dd0fb1709410636480270d5a41048838cd10956254a883d0e3056a02140ec8065018a1c0c40687970e02204c3a28721004e062486f91072225410682090e3056a02140ec8065018a1bfc4088757222a31145e98c72a22b438c15a808503b201940628703101a1e5c38088130e8a1c8437f88110f621d5c1bd802721be44546238bd318ed410687182b5010a076403280c50dfe20443d89041057e444c25b8ccaa22701c487182b5010a076403280c50e0620343cb870110261d1439086ff10221ec41bd802703121ab435790df22263d2c25884130b7e1194224846909de43dc45182790b0609f406784ab01562dba820c0270d5a445c66884ab2081445e87182b5010a076403280c50e0620343cb870110261d1439086ff10221ec41bd802721be445488982c319b544560c480650962104c22484ef04f6160c0ff84ab189d444e0c480650d5a440c2c184ef083616fc3298cdaa20712ac66d50e3804e438c88891028f3f1e7c7d3511188864274887c48f18bd44360328412a207128c04786ad08c60f3422f846508864274881879310221ec4885c4b118bd438e871910b09261264665510ba1c60af40ec808500ca0314884c6ff10221ec48845103831201948815109896e317a874c18900ca310c83084a7174a43a42c1510781c2440e2c184ef0825440635984a721eb160c2b7857ea1a70af404281d900ca0314381880d0f2e062462e8c2f21ca316c83084a721a62e9a872c5c71e96317a871c02720de3192869c58302120cb4277907aa0df1ab4255906f12a70b1c4a9506f8312076482c909b20de434c8308c2f18a22e9c12f90d7865a2142869d0c7197a123466050c7892a123c665509b855e0ae4619506f831207640428065018a1c0c406879720de316c255858309de07640429061185e0a0c5d3506f831212ac2c184ef00ca31741e98412a0b312ac827c6ad20830b0c7dd456f8a0a163a141c109065a41ea013c6ad004e0a0c2b78f4f198e41bc82086db194a3074486cce1056e1274042818900ca1abc0628703101a1c5c4868c4d058a0ef4191834b196f2ccc5e2490d856e1274042806503fe24342e390590e791b6e820808503b20dec67082b70d5a3d3c663849d00ca031437f870310222034374879721361b6c63f8cb70d621ab4357865d0c662a2265bc065018a1c0c40687970e02204c3a2904f082a099400c83cf185209d465b82010b76018413e822a8db71ab47a78ce1198e127415b8065018a1bfc40886e90e0620343cb909b00e21c0440987450f620afc66c86db170a16fc12781f90c6609ea36dc08f0d5a1b6a84dcce1198e12740328c4d0b8e42568818414a0df0a0c631505984be31fa2b7c2830ade41060798cd896b7313467086790ce21ab43578cc714d717b44e3c5c7150515be013828319c2333c24c8085030a062403286af138e329463182b70c0e15bc62682c5077a0c8c1a5901112d641c22b7c0270506338463182b7010a061435686af121a31fc12f909b0ade25da486c0850312019435782c1077a300419183bf039e243464a49c7804e0a0c369c6c919c10a0e8598283004e1b4c4e38b5b105a0adc86081db010a019406286ff0e06204440687b10f2e4104006900714d63282820c027218202140ed82830da6271c5ad882d056e01940628703101a1c5c3cb86ff10221ec439681890d5e0afc8208ca1077a0c8c1a5903b96662ef280ac0651f313fb63d884b6938f1b4c0138fed20b2271c07880f319420b0463b49c7804e1b4c7f69059105a023c35680e108c60f5c1e682a91e9e43040ed808500ca031437f870310222034374879720760b0480a89c70b8e30cc50a8c3f186e0114134807aa077009c4168065200e40ec61d5059811e1ab40708463079a0aa47a790c103b602140329059018a03cc833c6cd19b541663668703101a1e5c8608065199215b42094feda1663fb280ac82d188630ac6384fed804e430404281db05063fb441682b700ca0314381880d0e761e5c37f88110f621cb435686d31e9e4054820c6ad1e9e29ac0fa8bfaa02b4054660502f83e22faa812c3230779405615b818900ca1abc6238ca103fe171c1de832304893fb601386d305062d6e0ed80850d9a2d6a653c3d701fa12225adcb5b174703cc66d4b5b856a430403280c50dfe1c0c408880d0f621e5c3568f4f199243045358cda8c6b18d42314a6b80ca023c356856d08261b6e25883cd08ca1182141c6ad0da63d3c01390c103b602140c486710d5e19ec5d1882d0db60a0c62a82c5077a3f64191834b174e148c5f6810909fa281483d818d0c7229aa416c001194d1b6e5d186ad0da63d3c01390c103b602140328c65185e315415d8b5b1fb21b6c4164b5b804e) (ReplayFast.packedGroup 6 0x1c840ec80851f4e319486f9130a20b1ab47a7870110261e8488291310d9a122c0138085225544c638088130f421c840ec848b019e035401380851f4e3194227837b08ca119c234819719762dbc0d4805b015144ae66790ef18c5441637f88110dd244127e9ccc70d9a3322655c1d90916021425284a9197a310c15c80c50e02204c39087450f4232ac895844e99570ae406780d5010a1194233846919562d9c02d8c5b1fa602aa897c1d9010a44ae86f8c5a832b0214032848f032a413c7d4912b194a076c7cc512b832a413c7d4848f010a01940ec912b018944b68778c2ea2571bfc40887b12247123c25b50b18d66162c01386af216a31925b9c411082610641e683d3147241b46684195891e02140328195194a30ec0ed8b731f523e625b9c0e1091e021403286ad094a327c4dc91211e9526e63cb880d0e0642c40624195891e0b2c042806503b2448c7d480c50dfe1c0440888130dd21c8489584ef1372036c01381850312019435a86b30cfa19c40ca816306aa059c03c81c500862dca4dcc08503b20194062870110261c840138185137144ae381880d0f2e1bfc40886e9091e3c9e0328f26a253019438087031026203439087972232104a891c1d9091e02140329123018a449e15a9125857230ba891c4a501c2123c35687010e06204c40687210f2e44645c291218b7e40e25acc0db0cfa19c40ca816302de0d520cac1d9010a040c0878199032a0dec5ac511983b2009c042801707a60664889c37b18b9009e85980269e63163c2828c5b176e0adc798510d831219c4357867b058e42dc64e83bd069643fe29c851e8b8b1ac432e86790ce21ab462185c518e1438e2bf85830d6619f433886af05820ef42c783bf0a0e0d62865cc9d20c22ebc08481d7212f031480d814ea067062403286ad0d5e0b241de8653064616fc2eb90cb1886097c8195047818a1bfc3818811101a1ba43cb8f2780f200242094a7f858e29fa1bec48f00ca29fc164855108260f341e98a39193d009e013818906fa15fc7938582a05f061435781cf204e2fd4812c34b07793c9e3598a898a6a163a53fc48f0d5a194c370c5bf0dc11e7e24e84110312160c27780650f3e0f341e98a3920da106251cc6ad12ef023c231479f893a06242c184ef00ca28e420d46e18832154679484b686fb1e7c01386790ce21ac435684a7095620b41be8c9d0aa231c432e800d188617162f6825f0b83269431989a88aa3062407086af0f3e009c253837d193a0ef419184ab105a122c042806517f6073c2a8834b18b617045db4551804e129c1be879f193a2fec0e786af01c206241df8c89077a0c8c255882d091602140328c43057609840629019212d0df63cf8027095620b425386790ce21ac41be8ca10aa231dc32e800d188e17b42e3825f134915460c480e10d5e1e7c013837d19420ef419184ab105a122c042806517fe073c2a8834b18be2ef42e0c2b712d515461be80270f3e32845ff81cf077e323c255882d091602140328c470576171c130873d03fe317a1bec79f004e12ac41684a30916021403286b10d5a1abc87182b706fa19742a8800d0b82327a2a8c02709561ac41be865d0f3e20b487182b70946129c2458085030a019433c86710d5a1abc2f685510b83181c79380c5031e2a222a8c18900ca31cc622906d04be411a1bec79f004e12ac41690e3056e128c24580e1010a06140c480650d5e0df42a88c9f077a0d2c191902712d62ee22a8c5510f3e009c255882d21c61ab43578607151218045454551891602143cf8027095620b487182b700ca063c7cc437d8f3e009c255882d21c60adc25184a7091602140c2806500ea19e433885ed204a0df4622906d193e1b8413083bf19150df601384ab0ce2129c33c85ed0f3e20b435686af0aa2181c54185c70b8217145448c3b0bfa18041df8a7f12ee30dc133837ca04b1e7c01384ab105a438c15b84a309160384042818900ca1abc0c7818d018a1bfc3818811101a1cb43cb873b205e07fc2e38f4b048a409464f4a858d5e2a12872c2b1057630ca871c48b019e038406a879f0312019435790e318aa0ef4191834b17da3ec45d38109140a05340d481ad16b21c4c5ae8057102202a43d890fea1c71e7c01384ab105a128c245808500ca317461782bb21ca3ec437150c7865a181c5135073894e33023cfd0b30f3d410603882bf01c529ae6658cdb0c0e104433c86710d5a1abc5358c468f3f009c82084430946431c871879f20e6254e356849312a63e9a3cfc08f0d5a009c251846307ae3d3c655845f08ca310c3cf904f18e241cc12f804500ca01ec376880d0f6a12e23cfc4430f3d438e86380272082128c87186ad093a123c66d89531963023c35684a308c60f5c1e6904f056a02140328c4718ee32c40ff825f008a01ec37488110da21cdc00d8fbd020e04241928b91177a059c64750c7804e062482084a30b0613bc04786ad08c60f3422f846521c60ad40ec808500ca031437f8703102220343d88797221a12c48395083811e1ab423183d7005a117c35882bf01c603f47955041a1c60dec0ec8027010a062403290410916160c27790c7210632f48308bb90212053c38c87fd0e92444c85b8cd10926332a85bc2c7216d444e5dc848b056a31140ff832d04f6214431b825f19a2413c6395083804e438c82090c70916))))) (q (q (q (ReplayFast.packedGroup 6 0x9c04280650ce219ec2b586ed0a460adc06286ff0e062044406872d0f2e3ef427e907d83ea2e7a7dec6ad1f792b062fd819503120afc35783bd06960c8c1d3902f077e01942558ac1180232545e281091666281438981a9035a20445b686e913fe01f41338c28958317ec0ca8189057e1abc1de834b09561acc2c583a7205e009c04280650d5a1bb456080c51fa609c456f4fd38d5e29ba560c4a50bf606540c482bf0d5e0ef41a583a7205e0194381880d0e2e2b045dc810921f12b06381880d0f2e1c0440987a10bf606540c482bf0d5e0ef41a580cf01aa01c4013808500ca1ab41e98f4b0826113c2df84fd08ca11a432590f716a21e0616f80aa8ddb19ec33884110a461acc2c58ba709fa2b022fdc7810bf6076460e84a7193917ee3c086ed1fa6327441684a70bf53f4e0ca86ed1ff6021403280c50f02009c35686af21be1b34655837b14e6181c3198a710bbe331c2518cbc9957318c2538c5a8f03065415f81890f02323e0ec902e8f031bb47fd8027010a01940628c8f0e02204c3d08781194a20b42518c9f07a644aa3c0c1950dda3fec0428065018a1c143fe87810e0620343cb870110261c8415f8071004e44241bd8199002e43ea647c6ed032a0afc0388027010a062403280c50dfe1c0c408880d0dd21e5c655882d1fa6323c641907d0b7e093c10090fd182d41f603280c50e0620343cb86ff10221ba484a4fd38ad6104433886ad0cf6148c5d784fd1f7b2b0c31984189957021403280c50e02204c39086ff10221ba401391352175323e15f8071067e249c12980350b7e058c27784188ddb12ac2548c1d0dda322e64e86cb198d30760ec81db19491bb604280650dda03142558027181f1acc2c58c0e8ddb12940ca82bf0d5a44843764c0f8d5a1abc5378adf04e20eac62a46ed8e0620343cb870110261c847a58b852232327a0cac1890cfa19c4357819505820ef41df83590dda122c56e904f17e70004860849d20d12b76245848f21c644e2376c6ed032a062401386b321c6162c468894f15c1263637f870310222034374873b00ca2fca376c189131a1bb40e7879f22022fea376c98d032a1bb400086710cfa1abc1608189077e0ef41ac8027010a019435986ad15ba310c5f590610b162b7c0fa86391fc52fce1308077000e08f256ec2bb010a01940628703101a1cec56e818905821abc1de8323077e01945f9826121852b76042806505763f0a4c6c1950dda00040c482c10d5e0ef419183bf00ca263405f81cf17d62fcc2e38261201a090a4c6c6710dda19e420885ed032a0004013898d13a2128c62283d315ba0adc6174add832a1bb40008027010a0194062870110261e8489649d18d661ab42c58adf0c662b724c6c189032a0b0435783bd06460efc04280650576171c06288d30dfe098412d881117e6304c3968c0f03e11bb60c4819505821abc1de8323077e021403284ab0f3e1bb46478c4704c2154446982b318bd234e85f80c48ddb0654255879f0d66162c25483bf004e1bb462188d319111e7e0ed8c1c8ddb065435984ab0b1619c433e86af058206241df83bd06b2009c032879f189a2fac0fa815f0e622b0440684f10dda312403c816900822dfa46ac2b31f791e7e0ca86b30956162c25282c1077e009c0429015056615443cf8c8b11a709844c6479f9e961e4c408872d0adf07d45f64195832a15bc65042d9905a30ec33c86710d5a1abc20885c70bda234c46a8ae714e2038c5748c5505b209bc4e8456f832a009c0c4867d0ce21ab42b7848b0f3e413c6558cc11e9e41841ae90eb19b641f41968637147d32ae24e8cda8f3f1ab43cf90c119c2127424c90db1fa51e7e245904e8adf07640ca808500ca15bc655904f1f520314381880d0f2e1c5c66d879f21d215bc0ca8cab03b202140328189209e3ea40628703101a1e5c66d879f0b0613bc2b58283222d32ae01386790ce21ab425384ab0946440c8398c47199617b42e38ae70c0e434a2b7c195188e06542b7904f004e1ab43578cab1e9e336c62f837b215e29ca655c0270cf219c435785ed1fa632ac2e390c514e115be0ca856f2197419c66c4cab8d9633822b7c0e103b206540428065094a12a46658c4719820f4c15c80c50e0620343cb84150aa31ab48904195995615bc61d8195010a062403291370b06413c2778fa9219615445b95137804e021425384ab094632744168c9f0b8e0f4c7a5912b0f2a441640987a08adf15bc655c48b091e124c246904f1f4d15be0ca81890d6632ac2c1857f209e3ea42b781890b0613bc827808503b201940628703101a1e5c5b9870110261e843a287210dfe20443d886ad199212c42329105197a44be047845ea20b009c042912f21de316a5b9c06516e532ae0ca84ab1f5212ac251808503b20194062870110261c8437f88110dd2009c89a90d318c90656013808500ca1ab40ca8cab227244dc6528c9d03b63d3c64f904f1f5220b4062870110261e84882912aa2731ab4248848d205544de655904f1f5202140ec8065018a1c0440987210dfe204437481d9004e02140328b87226b0dec169c2d3033144ce03280c50dfe2044374807b000e1cf2655c1951956329464e84a922631b1c416512ba1de3152882c6ad1e9e327c1e8842f193532ae2458195004e021403281d919563ea406291051fa5437e38088130e8a) (ReplayFast.packedGroup 6 0x42e135810b223e12ac2548c8a821709ac1698189088e042c0ec81d7183a327481a8bae821709ac1698447032a009c04280650d5a042c64e8c3b1e9e097c1568c9f18aa03140ff8701222a204c32987210f42034c0668fb904fa0a0413f8b65182e016405580a708ca06a4229826f032d042e13582d30c620654013808500ca1ab435782af018a1c0440987210dc20dec5398199002a0434085875714e2165c34885c9100f40f43f747578bae445462146e184d60b4c1578756888f021403284ab095230746218c9d05722eb2169c631032a009c04280650d5a1abc6348c7103b23d3c2548c73216e31446338c33213607fc5399115018a182453887010d22204c2e487210fde066440a810d0216201a135c195004e19e433886b108220b4c32e826b001a07ec2f68ae884d7065435882d30cba09ac013818900ca111c0ec8c1d105a160c57484ef0dc1111e48682d384d61ab416982c9088d0b4e135911f03120b4c0ec8c1d0b0613bc1be42d3832a0214032885d12ae031437f87011022204c374872115860b4c1bd8c3b04be01f2169c027010a01941694ac3810a01940ca8957018a1c0440987210dfe2044374802718ce0b4a42ec19510ba2b0c84d82ad18752b0e42e8757810a019406286ff10221d5c5e98c2e90bb0654628426b832a009c35886ad10ba09ac006865d1586076460e882d18aa128c576cc9f0c0e2bb2561c19510ba09ac006890d9ff624324e9c0270d5e29d2135c85d01c2062435784ab04d63074812900e84d71294255885d01c210440ca80270312019433886ad0d5e19ec13583bd06460d2c29189d3121a0aac5ac8ac304e2299a5accc7f09fa2ea24e9c41118c631745d383d313a613f438e879d082509ae0ca808500ca09ac25284ab032a009c042806518aa318c6288c5d055e0f4c06287012252204c27887a118c2113c233843918b121762088195004e19e433886b110ba19742f68b5903b220b4574c6ad15da18cc5744b59832a21744868a0b9f5243940fd485d81c206540c480650d5e12ac42e80bf03b630746268c7f077a097c1918a0b18c521760ca885d121a2cce79789c9856630ca486c085202921760ca808500ca314461782ad175918e61bd897284d7255c7cc423396b231820cac189032a0afc135848b0ade1b6c11990c110ba20b424c863890bb430401381890e0e440466046db8ade122c24a849b0c73336466590830afd15be245848f0926123489c8fa70afe42dc8418cbc84d7065415f8189191e15bc0ca82bf010a062403286af04d61b6c1de8323069618e4119800110ba317a31cc08500ca317c31c885d856e0314381880d0e2e019481d46db84d615bc0ca82bf004e021403286db046642ac0628703101a1c5c650906716c51b6e83985fb0c72328436687068c73336c2fdc4a9198109ae2b78195057e009c04281890d5e09ac1de8323069617ec603800110ba042431c8fbd0b06317c27782b720f517ee135819503120afc35783bd06960c8c2b78027010a01942fd800110ba18e47de84a318be332c15b86da8c731044338867b0ad6148c31c485d84d606540c482bf0d5e0ef41a5856f17791b6e06290bf220a1c0231cc0850d5a042427e8ac30c7241ea2fdc411010a1acc33886ad0cf612ac376858b0a46317c5de8fd3021213f4561827120f509ae2b78195057e021403285fb180e3fec0628ca104d6065415f856f0bf6301c83345fb8ade021403285fb0dda3fec0628ca10e02204c3d0856f0dda009c04291090db6128c88190bf19951bb62558cd88bf715bc3658ca08adf065415f8189191e17ec0ca82bf010a062435986af0dda0e9c1de8323069621742b7890d000227242c1857f09de3cc24e4c08500ca318c4e482b7203d24360c490b7198e160c886857e90bb1bb40ca8189057e1abc1de834b0bf619c433d8411212a15bc88d890d0b0643fc2bf456f8dda42540ca8189057e1abc1de834b06460e9c2fd80270d661ab42b5856f0b1620b47e9864f129e0b7c46c826f10b91bb62fd8195057e02140c48065166642ac0628703101a1c5c376911f16c632948808c9c96c7009c0c486ad0d5e1c1c2c1857f223a420c560837b14e6181c8808cbc958313bc0328c5b0a26439c5d347078d5a1abc6638c6319c23d3c1bd8707199d1bb63768ac122612cce2fd8195004e02140c4806516662d8c7fd80c50e02204c3d0826b18aa20b465290bf0afe420c64f426b8e0620343cb870110261e843908027010a062403286db0b0613bc2099109002e09aa36dc027010a338463186db217e333a5b1d11b03292cce2fd8195057e01c4013808500ca1ab43768ffb018a1c0440987a11582315441690bf193e023c5b14ac18ad61b3485848a988d222a2376c195057e301c2fdc195057e062435785fb074e0ef4817832306961bb4560856f000127260328cb68adf0214032856f056e031437f8703102220343968717166641f22b7c0650ade2e9c4e48730958301942548bb717f629e459946ed8bf606540c482bf0d5e0ef41a583a7205e009c0428065158200043768fbd0946425415b80c50dfe1c0440888130e5a1e8485f81f517f942fe1e990eea12b06540c482bf0d5e0ef41a58323074e40bc1df806517da314c5d381091666281438981a9035a20445ae86e913fe01f41338c0a9f7b243463146ed8822)) (q (ReplayFast.packedGroup 6 0x128c40a80f3091601940ca8c5d171a021c02088a08eaf065c3ab83aa8dbf1abc06a8189034e040c8168027154a1d5c25186df102b07745e38bb90dc3181c5d346dfa19203cc2458027154a019436f8447010e0314381880d0e2e1b8403285c7178e1e86196814c8dbf03cc2458065032a33446228c5d0dbe2ee23abc4110d5e1ab406a8189034e432401b80f30916009c032819b095a1184232875721d91e06013819b219201946708c63189a2f1436fc08703fe0cb436f4757810e3faa223cc650b8e30ba1d5c027154a2f947a684a304d71b345f14197804e062435a86b30d5e0b0c859819717aa02347eb81a7005204442238027214e2f547ff80650916129425584a9193e329464e83d30ead065e827826b2166009c0c486710d5e19ec06a848b094a12ac254819b0f42065c5ef86ed199640b40d38089177a148c08184fd14ce0eac3c047a1804e12ac0cd84a90916036c06a90b3031201943578c5b17b6021c15a902d034e03145db81030e06203438b814d12a60cb46214197804e12ac0cd84a9094a122c06a826b2166062433886af0cf6065c62e8bdd199e021c15a902d034e2ee4291810309fa299c3c0c3a920f5065e3d080270956066c24580db01aa42cc161818900ca1abc0cb902d034e00d4081824f0b7e3d2c0ca8799056a1ff46318ba70e3243e20cbc0270956066c24580cf01aa42cc16186ad179e0ad40cb819508ca119c23485bf17b22d4c325805b0f011e8601384ab0336129424580d52166062435787a1188a31745ee8ccf0572021c40a47a1804e12ac0cd848b224e42cc16186ad22420652135d0b30586009c0c486b50d661abc1358bd5011a3f5c0d380290222111c01390a717aa3ffc55280650916129425584a9193e32943d08c9c8adf02347eb81a700520444223c85d01c509ae859904f004e12ac0cd84a9094a122c06d80d50ade0ad4043818900ca1abc0628703101a1c5c223895304d62f7c376902d034e24345de4953804e062403286af17b640b40d38bb7006a040c0a68323124d09ae013818900ca1abc1358bdd199e40b40d38bb9121b040c87c44478ade021c15a80270956066c2458065018a1c0440986d50952129406a8953121a111c6654953810e009c552818900ca1abc5ed8c43197a069c0ff844d0206044400d80411715243601384ab0336129424580d503121abc1358bdd199e311440ad02d034e2ee408185fb865a43622b7c02703121ad435986af1fb217ec62f8bcf0ade02347eb81a702222054820885d81fa072a40ac027179e40b45d386af011a06240d38111170201045528065094a12ac2548c5d18c6316c3d0c44d0eaf13f403c84130dc73fbc37445fba09e3f6401384a5095612a46178c5b18ba066c15c84478112122c161802700ca0314381880d0f2e09ac5ef86ed0aa240b481f8bbc84d7009c5528449032d066e0ee81e1178a40b45f14197811201947f5419580ca02243718f4a821730ec41686790ce21ab42f68c9d0b8e2b9a013d0b3088e0654085819704d6317c356848b0182009c04286af18ee447c623825f033625cc137899084d7111c13581970916042c01381890cfa19c435686af1942447c1bd8c470bf633047a78ccb092e445c834832d06ba288a2fdc1970916447c08584950936332c6588cd884d709ac22345c58d5a40aa223c19702161ab466d849d093233047a78cca84d7065c62a910f213a110c24b906f18c5065e0ca802704d6065c2fd8001001a282c2e2844700ca01d433c86710d5a1abc4b989910c6609bc3038b5f131d17ee0cb826b0216062435782c9077a1714155875706460214623834b223e2ef42fd86ed0212075c86c475784d617141558189032e1c1e357863b85920ef419182d380ca307a0cbc10b194217140cb8195004e0dec169463989de160a169c6af0d62197453a4197821618e4042806504d60654169863b018a1c0440987450e42317c650810b004e0214357837b112e06640cb8015020e06a413a827d050209fc5c88b6b1846447c02e80cf014d1b868408c4e8c73076465042d38b8a09ac08580270d5e311c1698ca08b8b042c62f426b8216065463b410b832a009c0c4867d0ce21ab4357810b0916030c2478493091a44e47d38953206609ac31c8f4f20c2327c62285c520dd18e6247848d004e1abc6218c9d197a097c31c91108b8b0d745dc845386f60cb451142d384be18e2135c6ad2061042e0ca80270d62042c32e82d3001a09ac4c9844784d2097c50a8c3684d709ac0ca810b05a600340fd85c5141602140c2818900ca111c06281db2006418463f44478e02204c3d08c510d5a3d3c6398027010a43bc1e8842f18d90b4e0ca86b1021619741358027010a062403286af05a63fec22981d9018a1c0c4068717088e1b3453a870706f62b042c144478216009c13581950d6219742298185088d0b4e0ca86b102161974135802705a6114e356882d193a31547a78aec85a70654358810b0cba09ac013818505a6129c38386cd088f3fe44e942d38d5e316c1bd8a74821b181c62a410b84d60654042818503121abc08582c9077a0c8c08682d3223e0cec1a584ab095232248088bb716d2316a169c195021a0b4c797903285a7062435782c9077a0c8c0428065095612a46218cc704be0ab40ed80c52126316a086cc71095242dc81989c918a1) (q (ReplayFast.packedGroup 6 0x9b41698000865f1ff438842d380f6009c5528fb10c0e26fa136c151045e06247eb807d00f602cc05f83a70d6a1acc35782c9077a0c8c7d881cb206e07bc2558583206613bc1be82d3188d07be357808d0312069c0818fd7035240b403d81ef140a077c60041ef973e07545e2419780fa009c5e68bd1004e01ec05980bf02a20624357885d0c762f3a03ec07b016601f203dc151032e42cc03d81ef03e30cbc00641ef82a2065c859807b03121abc16283bd06960c8c04781ef1fae069c1d5856f0352040c25287a1056e00020f7c189032e0544859807b058a1abc1de834b064601c43568f4f011e009c552806517b640245e78b9b0db607bc06282b704e22f942e28f5b0c9d07be03286ff0e06204440686e90e2e408403c407b832e023c0c486ad0d5e01f403d81a7006e118c070848b094a282c0f8407b832e01f43568f4f02a2009c0328bcd17b62f4412f82ad00f6000424e85c7219901f60a880270312019433e86710d5e0b041de83bf06460d640a4902d21462f34130807d0dd2204439b81ef2109065e8598151032e062435782c5077a0d2c19d845f0d5e09b40c48151077a01d4531426d8d5e05440c48027154a1ab442e8bcf055609c41368bd10b8a193c4a782df10ad17165cd86b30ce21abc33d84ab09522f8c291858b16ee2f6a22fc151032e062435782c5077a0cec35a845f07960eae357808d0312069c08180351fae06a40a882c5077a0d2c191807100ca15bc3d080cf0916021c7f280c507562e7a22fc02717ba4024013806517922f7c2468fc2832f054433e8671032e117c8168fdb0983416c1df835888bf03bc0138bc8832f05440c4867d0ce21abc0cb82a9077a0c8c22f808d205a3f5c0d383590352040c1df8b330f41117e0138bcd03df0acc5e74197832e05440138aa503de18dc00041ef832e122c35784c1011a06240d381031fae06a40a8902d08be1ab41648653077a0c8c3d09033092a256c5dc4197832e021c0448c5c832f009c552845f02a213040f882c903de000403280c50dfe204437481970c0e30ac62241f18d5e02340c481a702063f5c0d4902d02a201941de83230f42021c06286ff0e062044406872d0e2e07c40a68b9e8983117c0138bd117ba2f34260848d17bd130612f802717ba02240a8818900ca1abc062870310ba2f3c40682c90e7641ac1de445f82a2009c0c480650cfa19c435782c1077a0efc1918359029240b48518bdd179a02244c680c509162b746038bf287570194381880d0e2e3f12197c4a5223d01ee3568f4f004e062403284a5147200dc1eb8f8d17b22f445ed8bcd20120114078825f00f61ba440886ff018a123c5ef432b89323fc2135c6e1178d07be6398c510c0e32020cbc6af011a06240d3811118a22e047b68c2e82a33f840138aa50312019435686af032e05445ea90a7105a02340d38fff006e07bc04382b70c0e327c231848b094642cc65281df114107be62a8151832e062435986b10d5a0eac0a882bf0ade2174047845f08c6329c82041518756009c0c486ad0d5e07bc0a8808f1e9e118c5ed8037034d05460f781971f520eac0138aa503120194357885d011a40b47eb81a70352040c088826b0b0613bc197832b0c0e311465e8bb9171a14141968041199a054438988110e1604ac26a842f19590cae8168c5d174e0774195432f8312160c5e38b99199207740208505102a337c38988110e1604ac26a842f197509ae013819b04d60cac36685c486571abc0468189034e040c8168027154a019404484990c0e30bc5d3832d029a1c643fe87051fb20312135c02703361abc0468189034e040c816806518ca338440a808721821c643fe8705174603120f7c1971f520eac013818900ca1ab40f7858309de09ac221808f08be118c2328037079a0f5c7c68bd917ca2f343738045093a106c3c987950f36204440987dd0f121b5439f83f507e6009c552859500ca40245e781ff2086426400d825b065e0cac2608f8884d70eac0c481ef0b0615fc20881970ce219ec42e902d21fd07be0cb83ab004e062435681ef011e118c01b8f8d04d62f920f7c19708223ea40138aa520a61e0436f8b87010e42bc0f7490d8d9a333a0f7c6af011a06240d38103205a009c0cd8bc703de313c1968ba320f51e060cb841120a6009c0cd8fa907562a940c480650d5e03cc486808d205a069c0818b870f02021c0628703101a1e5c38b8b73102a13f4805490d81e61044829802717ca2f345ee85c7032915be35a86b30d5e15ba42ec02721e51e865d38a0517d91b7e0138bde87570eac36f8027154a440c2518ccb0eaf181c62f46df832e432c1d5c48b01c2036c06a8197004e062403286ad0d5e03cc1d587a103361d5c86486df205a069c01a8103049e21742218f4f213a2edc04380c5124e1c0c191891490bb177c2564757804e0eac3d0819b032e3ea43ab47a1804e2a940c491072202128c62d860719791d5e079848b01aa062403286ad0d5e1b7c81681a702061d5c2218f4f213a310c5db8087065a405a3abc48b004e2a940328757010e0314381880d0e2e20543038c450f422ee240ac065178e1e8462747578916019462e8c2f174e022419680c52036423a36fc027154a1ab45ed8be51e9e3d321d5c0e101b603540cb8027154a062435783ab205a069c01a811121921b7c12785bf0eae) (ReplayFast.packedGroup 6 0x402403886b30d621ab432782e301aa09f4152804f0ee20da40e28927015207e42328b112215068e0388369034502ce0138b2f06f602ca0cdc4a70bd905463038ce082171c14062407b9fc201ec085837d059642f2085c1510216009c21b8b3682a3042c0138151086e2d020a8c67d0ce205441ae819b021610dc0f741f18a9e07c20cdcfcd00f504362a4858e81671acc2c580270165042e03d80df209e066c64f882d021a08cc5d7867d0ce20d7461d80df209e20b464e85c7004e2cdc33c85ed0d6a1acc35686af02162a0c529818d0652251c6418171038908ce06f904f105a052486a854f021a042a0cdc67100f6037c82786790bda19f4357819b188a3344836823306ba2ee41969113144908ce0f5890c833701ec06f904f0ce219f40a8835d0d92066a0f7c027165e0dec169419b804e1acc35886ad0d5e2d2c6278bc71ff20cb451382d91445054603d80df209e1ad40f5815102d60f120a8c02716961b345a440939f4a026a03dc6790ce21ab4357807b01260df40ec81d7183a327c61d8c55105a2ebc83086070bda327408585c7031e2a0a049c09317aa41640cd4093a0b2307203dd0090d6601ec0a8837d03de114c0498c9f105a181c11990f50822401c1d54233894e08ca049c67d0ce20d7403e86ad0d5e0dec0498c451772334403481ff02120cb451386cd0c66333c12284a70b061cfc27787dd0e360552049c67d0ce20d7403e841106f60b4c07f809308c60cb43648bc681270dec35686af10f621f45118a270896153c1358607089a04246278ce1220e07fc2c184ef0506055438c87170ffa203436e87490e46006c13a8193007a024c13e81a9014e2dba229c1ef02a20df433e867100f60d7401386790d5a19ec2f68453166e327c61d8c9d105a2ebc2e386070216294c2a78329194a320c0bb851f13d1114e33881510cf217b40f7837d0cfa01ec1ae86af06f6114c6228bb919a241b41968a2488a707bc0a8837d0cfa19c403d835d00fa40241bd86ad0d5e114c5398a230c0e117c627445386f60b4c229845f08c71b24627445fa09207fc1968bb7173e2ef45e3826b0b8e03dc5f744538d661ac435686af144e0b662248a21087a11fa169c0270d5a1abc5968b21218e2d2a0f7c15118aa1b24632415182a22f5482c86cb17c5054603d815105a601cc20884a922020b0c33e867106ba1acc35881ef01fe038c045848505b2327c8038ca111522d9216cc6ad0d5e0dec43e8897114622548388449065a3112169c67d0ce20d7403e90090cf6412482790590916148c1698c9f187632746528baf07a613f42a78a35130a08e420d819713710b4e82c904f06f6122c82486b30b163f4c83882d30212311465e8ccf034e17ea169c48b0a9e41c46268c010dda042419680f7202d07be33e867106ba009c3578b2d16422cdc2be845282a30b0c33e867106ba009c35986b10d5a2cbc62a8c5d185e2e9c03680ff065a054425480e3011622344438485089221fa0a8cba70ce219ec82c8c5b0a46318c27e854f146901ee0a8807b06fa0b4c0f7906108220b6464f9007088f20b430383ab8d661ab42c58ade85b30df4364906108222e5c0f8c6b303e107be33886790bda07bc07f86b50d661ab435783ab193e30ec64e882d05b2171c3038a83031a3f744a343ab8ce219e42f6806f0d5e0dec1d58c45197a33442e38a85113a3d6a1d5c6b3075615fc2c185070b1d0eae1bd83ab0c0e1b345ad43ab8d6633842a781f18b1607c21bed0f1060d0b4e03d82d3193e1b2466842d38ce201ec33c900902a207bc11990610bda15ac03e86ad0d5e0b4c61d8c9d105a171c303810b1506063482a894685a705241bd82d314d6445a169c37b20921b2424580cf189e300c0ff80f7018a1c0440987210e8a09d413e8fad0326041c80242338466327c136c191199d08ce359858b04661b4c65242338d5a153c0f8882d0c0e2b7a0f8c6af216907be01386790ce21ab43578b2d166e2d045a5837b0c0e29cc2be90610bda271c59f407ba09e01f4255807b032e1b2c60080f70dd9069e66580f717f9065e65080f717e906260138b2501ee2d0a0a8cc5d02a2319424c8c2f00d201f48048bed0312065c6328499185e01a4381880d0f2e43b4830858318b613bc1e98447083506265f68c5d18ca1264617806900fa06240cbc0c501ee317a0c4cc65093230bc0348703101a1e5c7e48cab07a6111c20a415198be0b0c0138b2f01fe2f3c62e806f00fa1acc5f680f700f64164071858b18c6153c468407d80fa0ad41598c3a80fb449462a407b89524124255848b2012031403d86b30956162c01386b5078a24fc013807d004e0dec0b580b38afa3f4a03ec16b166d01ee38287fd0fb61c0440987210916315462e8bcf18b6318c2a7857309de13c411940278d5e06240a8807b004e0b141de8323069601f4059902703de128c2b740b380fa009c0f8815080fb054401381890d5e0b141de833b0d6a0f2c03e8151004e062435782c5077a0d2c191856f05a607bc255800080fb054401381890d5e0b141de834b204e01ea013c15103121ab43578197011e009c0d3803708c6038425183bd064607ba013c027179e01f40138bd1179a097c35681971e9e2f6c221807b018202cc05f815100ca09b400086e7201a410a136c07b016602fc0a881890e0d065e0cb902d02a2)))) (q (q (ReplayFast.packedGroup 6 0x7ec327858b05be06420cbc2d317d906467e9826f139d031603d82c10d5e0ef40f681e9077e1acc358844920e2153c6008c4d192a2db419481ad090a247203ec02716422cd4596832900f902ce05986710cfa065c1ac8191018a1ad435981c70d5a0594142894b02da3dea0c8c0ff00f619c433e83591f8e1ad435981911fba415a0c8c07b03d20b0407f808b01c6013c35a86b30cfa19e433d829302ca082c0e28157007602a420e83f707cd031603d86710cfa065c1ac81e90d6a1acc33c86b1038e031483090590bda00041be8607185e2fb45ae8c5b035a171c49c8449090a24ba062c6b50d66071c05986710cfa065c1ac86b1018a2d4c2428bdf0b1611a4136892c818b1ad4359807b038e02cc16086710cfa065c1ac80c5032209c460041918d6a1acc0e3819104e3153c412826d82ca0a120c8c0d50d5a318c0a8826d16d9031603d879f016603fc338867d032e0d640f48fc705820224071848b04e22fac6008bed16aa01a4159854f0c0e07ec254819117fe2fec062846907a61c2422782758f0a1e9a138c07b0f3e02cc338867d032e0d640f48fc704ea01ec338867d032e0d640f482c11f8e02cc07f80e30d6a1acc0e380890d5e0b4c30381fb095206448248165050a24941388fe485a71acc3588b5d035a317c2428469125509d616080ff0f3e02242a78c4d18c62db403482b3035a03a47f240b3804e2cb40348b2300f62c940e782c10ce219f40cb835903d23f1c1918089165e0acc13a82d3011603f405980e30002122c16c910103122cfc062901921310b66013857d07550b4e0138b2516461ad435986b10d5a071c58c81ad16861214234893084eb009c5918b25039e01f2136c64f035a0b7c411881e832f0efc03d413190221c7a03ec027165a2cbc159860701662d2a03dc6b5078e01f403d86b504da327c1e28185214e01c40338c551942065c1b48131124e181c01a882d1f1a09d406f81e7193a329427e8a7e84db1ad41e2807b00fa01c41b48927006a3e340f38671205a19ec0c2813105b205dc28e81cd0d5e02340d286b30b1609b45dc8ccd199e13cc51b83a914d109b60d4902d03de3fec135806705a60cac044826d1f9d0b6603e802716822cbc0f7860716950b4e5f68607180505460a88c6284db3ebc07b8756812700dc207407d80f6024c64f808917ea061485381d1205a113403e8ca1032e123406286ff102208ce396814d83a207d2049c07b205a19f4338835d01263ea435a83c5046605c4136814d01fe013c04686b30d620dd416982df087a11fc055414d8d6a1acc0e5814d1fad0b4e33486790ce21ac421b843d0bda16f4301426d86de08cc0b880ff160a03740a6829305c6069e2fe8228829b079c0e68185026240b404686b50d661abc0c881cb034a040c136844d011209ac19580c50e06203438b814d065a30bc3038c4e812701ec816867d0ce20d7435a807d05b20f141198171205a11340498c45137e2ff40d38bb9171a0cb40828a790299024e11980ff0586024c16984478cb20b8a169c37502ee05c41618185026240b435682df0c9e037c7eb843d014a0b4c223844914860cb46238467187d111e359858f0cd219ec2738a2f065a2dfc6248c3f09aa2a3a169c6b30b1e19a433d84e7177a2dc45e08bb309aa119c54740938d6608cc0bb858f02e20b0c1698087205a11340c28131011a1ad433886b10d5e19ec15284850322072c7eb81a518f6079c081851d012609bc7e9844b0892111c4d98a5e81271abc04989bd075226da16cc07b0d6a0b641e24093889a112c2248092889b019c0348ba48127064435a86b3039631ec0498447818a1bfc3818811101a1ec438b84b3029a0cb462340938d6a1acc0e58c7b177a2d445cf8b7101ee011c04942d986de3f3458242d3a05a31746178bed1f622e9c62f808900d20cb424680f7018a1c0c40687170e76053403486ad020600547c6824501be2682119c185026240b40138b2d16822c9459082b903a60cb40598b4b0c0e2cba059c08900d2009c5a18189091a0314381880d0e7602cc12281ff165d02ce161855080f73f84059807b06fa07be15f86ad0bb240e2059c6b501660f1a0d1c201045502ce0598c9f18aa068c4168607004e2cdc35986b10d5a328421f843d0b1e11fc64d8467153102ce03d80b3034607bc15f80710d6a1acc338867b078a0da40b5817704a6163c2bc81f1884e147a0f7c0270d922d2a0d1c0b300f60afc35684ab1f7506460c88bff01da2d520c8c0f701d22daa059c07b201230740598c9f18aa32942a78447194a125c0138b3704ea065c64e8c0f00d6031438287fd0fb615cc27e84f1175e05b465140b380f602cc6678c5d06f606440138b41199e1acc33886af0cf609d42c58a6f0ada29a428c816d0a4502ce03d80b3183a402435a83c5034607c40f78c0101ee123411941f199b207c462f42338d66162c86486ad0d5e08cc0f78ce118c60dec30381fd113e0a0e809827a83df07c485d40b380f602cc22682d904ea0a0c16981ee889b0ad4631854f181d0b6615f848b092a4232169c6b30b160b6466c82d318bd0b6607b8bed18020b4e1bd854f1fa50a0e359858b0d5e01ac62d837b113109d625490b683df307480480c50cb207ba119c6af181630a41bd854f14dd07be38088130e8a1bfc40887b10d6a0f140d180ff057e) (q (ReplayFast.packedGroup 6 0x100c4d0c4c509d1266e26284e6931f0e6c361498d87360c724c2c6db0e9925ce204855092cf3dcc850495b8d4e057c1ab49578b3a118a4a9c6a702be14cc28e494f8b42167c01d4947872e1b0a49fc5430b0d24e60a1831e926304940d9492f8e0a0a32496c2df078d24ae16f865c924f0ba41c2460f8112021c2ca860e924b12fc2ac491f80d21e6c825883320a2004411f491d8042089a403c8070b95245602d80a8921b3f546e648d58dee1e52469c4150dc601da461c2af076122a63468689045922862d1846281d70abc85480c50761026e075846b0092026a44fc56103952276022841511331b8c03c48979ab611b473048958abe068401080a890fb013c054487b83c6045c0cf485d80c208ac11480390286103a3c2c0cf019a1e142d1864e90af15242c64851823a0bd40cf482583ba0cb436b482382c6141c0c1481f84520e8c40cc22904560bdc18e47cf81da0124236809a8bcb187c3e742d38b560b4a2f0c5e10bca1a122d6c5ad0d090f862b286c287bf0f841ef86848f4b021c15a87a48507021c15a837b05052056425823e8f231e441bf48138fa6154a408c4bf0aa5203e179831a901b0e7c1e2480b894e0542402c4910e21200e03781e901c50f061e086c2900300fc23680790fff2cec04c47fd8c4215ba223c2c3088d1d0e21f817c8327164c2db413186f60ad409887430326005413d419386f607640c947fb876e038a3e8c1ed0fa11fd6328864f0b4615ba3f8c52f098a3e123f6c3cf08251f9e32080e28fcb188c15247df821e058a3eec1f301321bdc39747db89561e123ebc34f068e1a123e8c2c91e591f3e2ce856e8f9b18742b747c385d20dfa3ddc46d01311eb62eb815086270c4c11647ab829e26bc12247a79e6608aa3d0c6870d851e7e27981f30f2f266c0a7479389fa05523c8c7090c6d1e2e26a812a8f0f3d4c1134785859219423c1c32306ee0ef23c0c4ef0b7e05423bdc3cf08290a86311829e853b0a8435f829c8ee3100423f447d97f201e21edc62305450b3e378875b059d0f661ed83d90d090a6e02c829b08fa02aa14cc29b05311db603b884d0bf50d6e3b4875e86a70d4c33b835a8ecf0194461473d80d21cf23abc06911a51d56074905c832b12540ca475180d640323a4c1d11fbd1d1609d8f248e7f021c588473b81e612c239bc491096d1cce04490ee8e57022485f40978106025a394c1d117d11c8e2478b848e433d34183407780ca01da03cc06500f1064e0428192847b01a411e409b8106026a13bc08704ed06660428198882f01ac20b441580d61052228c08908a1104e0358412883701ac20d441980d61062120c069048109160348244847f01a411f424380d2090a0aac06702a9053e033814e82a7019c0a940998106026213dc08704f51156044845484f3021c13c471f901e1f4238cc80f0ed91c5e40787e48037203400d4713901a1f32387c80d0e1d1c4640890ce8c2f204430b470b90221fea384c7870ef51c1e3c387668e0b1e1c3aa47038f0e1caa380c7df0fad1bfe3ef87c28ddb1f7c3d646e78fbe1ca2370c8030fe91b7e40187aa8dbb200c3f3461b9032186a36dc8190fe11b6640c87ec8dab1e1440046d38f0a1eea368c7850f211aae3ee87fe8cd31ff43e746658ffa1cca30cc8130c3118ee409878a8c6f202c332461b900a199200dc6d90035186636a801a8c2f1b4400d42d981de019416c461586f6076415a83b08c2701a446a45fb8212019c7f345c580e2249a2dec69f1f0515f61ca8f7088b7023c22d40af811602ba055c08b01550c7e346831e849b01c4126445d811e1172230c08f08c115ce356861484ab01c412a425180e20942127c071049d094e038825287171abc1c544e78d16139a2b7c6ad0c31058e03781628153022c05440a78116029a056c08b0159154634485bc89db1a2c27644e98d1613a2272c68b09c913ae34584ea8a471ab430b44c18d5a186a231c6ad0c250c76346831c86431a34190431b8d1a0c6a22fc6870d550e46357839087131abc1c44453811a3c4a0d0c08d0341067e046819e834b02340d2407d888601f2227c68d1e71009e0138b40889b009c59a444b804e2cba215c027165110760138b248757009c590437d804e2c8a14cc2990d850b665fc807685a716a401d42858c421b0a138c76304db200c3a841c3873a0a7a0e0c1c30d820702135c16b079107ee317829e832f0abc07a82ce832318bc23f415180e610aa062c7dd0f0502ce194885080fb01ec33e867100fa40b4260407d816601f4062807b077e0b0435783bd03d21ab451f815103da07ec00089d10cf219c421b85ec82a3009c5908b3506522cb2062c07d060e01ec16086af01660ef40f481ed077e009c35a86b30cd219c4356857d20e2153c6268c950652289c0c6891f038a05cc3558a5a80fb01ec16086af01660ef40f6807d032207ec1be407d80f602cc1df82c10d5e0ef40e681e900fa03140f686b50d6619c433d8197038a05cc28e81fb000209ac0a88607185e314c630832909e628d20fdc07b05821abc7e683bc832f0efc16086af077a07340f4807d01be3e7c35689ff20ae0b7c327800104d6181c6178c5318160ca412c89668323153c7e68150818b01ec16086af01660ef416580c5217a0df2062c0b30d6a1acc03d81c7018a0b0435783bd03da037c35681970c0e) (ReplayFast.packedGroup 6 0x2e5e1cc8f189723153c0cc4b8d80ce077c8544b8b89960f943424b85856609125c0c11b0a1e058a5b9c1b711f92d56206805d0aa12c8e5918684968714d42c34b23894a18441f2845c94bf1b843ea49bf8db61d7a486c393147d2366038824f0062038a468c6af07261b0a464c4c50d4e1a12462c5950b6122e62b0858a91370d9c52f488b838e071402b80aa91031bb43f448698b3a15ca099c2f902660c7a049c0210125219602d80ae90c33a4474e86071d49209e2ca85b3137e1faa410c08b0c5a088415245378a8e117a280c5010a6e229a40ac81500ed14de280889b0a960cd41f7809701a60344017801f08be19d41de817d078a0604360839b087a13940a34501866a2084280888b110214dc2a5845f11a221a4302809701aa034c068869d10ca194c1de86330752379c77083291d5114de19a888107de025c06980d10a6e2434413826f077a0ea445c4537866a220429b809701aa034c068808d118a06342a5845f11a20ef42c1886111b209bc2b688c891b3023470d8e15064a3872462c3351686231413788d9121b2e1c468c0d501a6023c339869d16e52316440809701a603441de88b99d26376c1948ebc911714041f78821066a21bc415888b16aa242a446c55f1709222e04b80d301a2022c04688b5012a237c0c68d291a7a0c9c1de8d3e91130e6c18d450191da0cd45928500910f084c2dc45018a0223123e3c7c71a66119c69647c788d211ac6f645018a020e7c19a80d301a20ef41e2450189de208419a809701aa034c06880310af6140434e8255077a1f1c1d48edf1bca0ca47534501866a117c2a385011171218671a8dcd06523862280c33510422184440845f0a4a13bc06a80d10af614043e3c56d11a1140634d82ed012e034c068808b110a14044438ea3064e0ef47534501897a031c047808d0a0237346ee87c704de0a0481e8b231bc2164422384c0910f034c0688329065a0ef476f48859afa34d41948d6a9103034c43fc031049921562a6845e904322244498335012e03540688033011a0fbc4108887031a14dc44288550a82117c34e81510b0615b44868e4d09ea390242ac3ef1042063442a808f011600cc00f808d11022e2c2af887f012a34ec137888d0bca222c2078b80971714dc1f788211716215229bc5370d3d2e2e0c680d501a2022c04688850b0615b47138d4b04de02544468b8510fd2e1e2a5845e96ab157c5aa4b85811e022c310848497030fb46a04b7f8c4a1b0a5bbc56709092dce2b784c10c3a19425b8c53b0a392dbe6d08d91035a345a3cbc79703e90cd61ba833496ab189c5aa4b6d8a7e13925b4c5b316cb1b743b14b59873a022c16f8b5896c70b9c18543ef873e0fba5afc6a303e12d762ae852d13352d6e6ce81ad1a1d2d56047808b09092d4e1098b418b2a16ca59fc3bd078d2cce06980d1011e0ef403d4b239682209a524c4490c15214e2ca826f0c1914f62248552866b025c45383350a7a2d54415453d8a7a158447647198e0e1f1229ec39f011602340e343358a7a0cd41af884906de292443c453d866a224c0698031011a1c6412688490a7a08441b788788e3309f400f803110a50cd6449886f07520cd229ece0f065a371219ac39d06be022c1b7884910f22c741068215054a18b447b409781a6034459980970a7a0ef401780d102c605240468b53164a20ac44982ed16462d541c087750e322cfc0b28cf50d2a0cd4130884896ab063446f4b23811602345918e2e96a70dd45a9882a8b9f173c3424b5382ce2cfa29ecb33005e03440b18b550a7a2d4a5aacb3301a200bc5aa8162915322a41524b598c520a8a5aacb5116a70ea44494b5186ea1a7a5a5c6dd0b612d261098a2096870ea44434b41831a2362597c36f07892cb65968b2e967f022c59f8b2d965a368c0d78d54967f022c0468b2f965e38024c7c68d131d0fbe045808d0ac2071a04bc39f166600bc0688b3f02c63dd40d4808b011a07040e38123026e059c0b285670d3e22d446f8893118221e404b83611091025e25f808f011642843b286ff09b60fb41f788f70bca24142248d791a0a3b0413780968d3f1a7c22f4b3f811602340b481c0967706c40d58d46966f1b041e54b3587360f12599cb3301a200bc0b18b25114d2cce1ba88a6965f364c0d88d3e965b06ac0d68d18965306bc6af4b258d3e14f422f4b239aea06b472f4b21909a1b5a58cc2bf15cd2c4602d80aa960b057c26284e5085e147a576d07706fd2ba604382ab21512b9e100824e95bf042453a4add8112125c3884ac381e203cc7424ac18b2a16da552c46908ce346a44cc89908252a66260862108b52a3e01f846901312a1630384508f17012c3c54a839e9e1484310857294ff04140848d0a94eb019c84b4a7380c200ea538c5a50d4a1a12537c2dd073a18bc04f82a294d71544315862d015d29a615581fd04fe09da533c1e3022e058a531c1d1203e054a52fc2f307460c72529c0fd015528fe1d982fb071128de2b380a5039528d61e581e9144f0b041de4a2589563c8a511c55d0b1d28862c985b28db31b643f04a158b263e22505c373140b04dc18e49e9827e0dbc18e49d38aba1b0a4e8c55d09c923f6088819e91f323f430088f8939f187436149c986ea117a4e3c6610b6d26fe3838308937b1a042a849b985ea3d224dbc36f064126ce3538356935f))) (q (ReplayFast.packedGroup 6 0x2d8a3f4c7e90fd61c1c37f830f0cc6136a62acd9b1b5606b46934c2f842a288260fc3ed1ea92ff6164865c925b0e7449647278e4e24924a3c6af128d2fce2b6855297d300941164bc98abe162a5dcc4db17671bfc3f44ba7899a00ea5c8c1e316db045c0d04b33899a1a12582c0f91fd5298e3b087d28e4f1c9c4984a0b8cce1b0a3efc7df0301249e4938f7320fd281620085508817102c4f4c2230aa1255e4a68125157d24be32e8a1e9203019c53144dd97e61372478c111028d208e0f588228f3f07543cf47a583b21e92141c1d905051d9e079876691531adc45448ef81e62eca059c2610165239e07c82d491c303bc0f948db8a662c120cac0f30329235e1308bb89197076c5c848c98d1623223ddc0ed0f7522562b08894900303b4400473f856a1cfa45ec0f70e6d1cce24c87328e57125439548bb8aba2db2456c20718a9226e15f8c2290eb079c5f4486b83ce0682434c3a31409219e0238bfc90c7159c5e4485f8c4621a242cc3750a6d210e0f48ba6907b0e6c4f448358746282a418c6af034a00dc3568fd501be25dc0f2807a90430bd463047d58c3e255a376c1e7185d18962e98c1e88df0e844104453826e226a14cc37516490a5e0f3845281731abc59940b18162187430f88f1106a21640418089010e188c4358217051a1d4c376847107da22f43a68f610c0a021443a856b115902c60448083010e02c46b888350172216423286bd010a022441e829710d6210c3ea88db08c2156449283d707c6130c45e84e50a5e232a14bc0b10106021c41a80b9107a189411488311ac502f62e3823e816320d405c86bd10c6162c47386bd0b16219c0588083010e189442f887311c102c642c86bd0d6e1ac405880bd01760224041808704fa18b43148299052e23c473f8ebb0c1e08543fb82d10dda1d7423788af8da612da431c835017221642328863019e44ba431c85908ca20f445780aa906320c410a821110c520f643388590112020c316862911e2183c3fb86ed08e20fb445e883d11cd219e42c80890106021c48088670c4a23bc10b828d0ea61bb423883ed117621d641e8874916f02140438926915f0094230483d8d7a24fa05cc835010a022404180870ad602e448088670c4a23bc10b828d0e9a3d842ab88d6817320d42b588af116e189449782290cb6021c0448e7f010635c431288590ad622bc2328ebb017203ec6808265106102e60418087011235c400180b9015a02ac0d4804f1cae340413282d8906320f410b8830925f20d442c846511c7128c89748cfa1a201da45bc6bd116d210e041808704da0a341088842916f24242a6858f11cd22be04280890c5a18a4478860f0fee1c04456c55711b5219e480862910cd1ebe23887050f5d14fe29f858e9157085c146487590b21af40448083010e238c311861f10be238410b828d0e9a1d4c7b086ed08e20fa41f688b710ea15142724875810a022425d8559119d21c6100824c90b32164312862b115d216642c88ab0c4e23c242cc083010e21c442c86270c42240443588738c1e085c49787f890b321c40418087115e216430e8217115a0a344c2860e90e318a431788ae906b20d443a484f8a5e139241ac629109e1894438861d10e6183c3f987170b2a16cc109883498c714ec28d4c61872a0e2262ec2bf04a5316e01a80210459316682380030026226262ac33704a1314610082508483234c1204a99953215ca627c0f1047d3136341835898931ba403c4c47909a01e220bc3cf082d1f7e3ef8182832f09fc0cb423f91a608fa622c4ab188707b42bf4b8583fe2e1261fc05d028d303e1f68ac09653303c5948e08987715742734c3395760fb45514c2f823e3e2a43ec0fb10f930ae0f388fc8b4f169c01d4c29877a0e4c7a44c238bb2094a5f4c4a30afd2ede1d08bb68c9715841d28be887cb023c037835106923e0434283e50075192632480e10c95307e339866b0cf219fc7c08c1d857e093a02dc05b014d09ce042810903ae09ca5d6c5c71759193e2b381ca81b3036c06c86550c9d305e25f84d695d32b2c3a58ae8981f06c40d58d48981701bc0bf4c0783be300e27e814e97fb06c4074809897f319fc2754bf5873206825f9c7c50e0e0c425f7c1ff0e792fb65b285b897d70acc8314b058d4e2c125f4c6290d852f9603e802697bb19940fa4bd98f32412c79d9051001e053a5eac67f0ce6147a3aac2b1010a1d525e8c2b921ad2f3e3178f40979b2f3470281af1ab12f360d881ab1a852f2631780a509112b7e0eb8ade978f2f1c6758ce3035a33a25e3cbc719ce06bc6794bc7836206ac6724bc5842e16e2469c019000e234a5e0c5910c350dce2a6837296a3164c2d848c7873a220e16f83ca9077235404c48398c5a1b0a1b9c883107201c4036801d0056341c75a883b04c2096c7758e8f06e617fc116483990720d7c037806d030120e6039807100de3dec5a8837517823a8c22f8ee71bc61a7427a8838913b0f3c44e430b86162d942d8488381b6035c2bf4839918e220c11c88389783036c06b869f0b0128de1d28a36977b0e4c1e34bb984be096c7404bb78c5a08844de831a91531aec4544bb38dde1e6479348c383a6230a11fc751047d2ebe33f868304152eb615d823e9753177c5734ba7858a40925d2c0cf019a194a5d1c475173f0f5c22d4b9b83a63f3a5cccf810499) (q (ReplayFast.packedGroup 6 0x3dde0e9847c9ee703c403b4f718dde01e27b7c5a31e5d3db63cc8f3b029d329e2b28139194d11f6077847c9eab422c03c48e985d2186a2e6c6d90b992396474860111c93d363f18a211e73083414f4f31872e0e225fccbf90aa13cbe31185729e5b17a46d14f25845a08ac78cc3a11e270bcc775c367063923be24788ee91cf0ac44734e618c3a3982190c3a30641102e317840a92e718ac4b94e4d872e0a825ecc3951c992e1e350836d170d03ae0e980ea8907019c5ec448189061af42404e1583a23852773c04500f122664778f3b0e52005c00288989dc3014c7bc4edf85ba0b5c0714ebd898606342aa4c3b87421b0a2a1c5431875121e045808f090d3aee0b083589d6b03ec0554ea98d0219cc1ab4ea7873e227a749c4bf09b513262648f8a9d1f0bfc7c54e85996e2b8a1f3c4cb07cd089e1138e818402358a73fc2f314e126fe3218e5f0cb90a2613782888c1b09bc6f089bf0c19131e1fe84c709d5398631f857296671a8c5994e2f811e38ba72fc2c30ae5395e137837e8f7701243dd4e4d85ea0c72720c1e51f15249e1378926923b00d448e4e2f87ae00ea70ec14f001e1c4270ac105029d383e3198aea9bbb37744da4e098c0e09da51cca3900f538161f1845a8a8f032c2a34af58d262bd24d9c15f1ac626cc6f3c2c5049d37960db81829bc70b243294adf89fa2b7a562c1c9158a2aba681c6a51b561a1267dc04100f1235e6818cfb11ae39da6f0c21120fd0d566d583549bbb27c41378a1c9bb7208c0bc4dcd83761b0a6e2c2f705f200ea6d5c2fd1b55364e0f581809a07364c6814dab85fe00ea6d1c2c7049d3686099831f05ee00ea6cdca8b0c662a1a6c9c26504ae33fa6bac6a7099a0bfc3424d638d4e3dfa5bbc0a516ed0c8609b83209a073a5446b8d0298b301ac62c4d01822604543424c9b8c461ab4361428383fe0a0a5f6c99f04722bf20dec5610d8500b60168623074a02942b382a50b761222016c59d0c4615bc2b984a5011e1a2422d802d074a188c5f687fb071a067407186ad05ae0a8c0de86c28ff70ed43fd4c718c461ab42b08f4097db0e9404e82dd0545007600e802d00da01cc207844095ff2fb41844af58d222b52574c9e3042e2862570c217042a257a305c5950c152b6e2528634958f15ac45c4a9793ce085c50f4a098ac22a224f7c5610b1d1ea60a087178ac20432363c6930d2a28f22a3c0cf0b0511c62a589c8839312fc2618aac82830504679854715f105062a38b01141215942ca8a9705f60bd417286830a8e0e644ed88ed11d2283c52682170e2e1ea43e987f316061a5465889ef153a2b8c2618449159e182c63886310d8e05042ab84eb030a0fa423881c895633d6c1e541418aca19bc46882fb06060c043408399028200ec2148c9b070e196c1e34a97952e151c5804a9794123dd454b854713b6085c5718595159e130c4868a4d0d3627be17389ee8b4f1a8c34285a58b4a169a54dc36907892a5e2a38d07141d2916297899a947f110c2a94a098a8e33cc57c854713b634b45078217160216541cc8ce7141228fc5264a0985ce1a544f7c6370e0e0c241b0899e88e30244238485987323d223a7c9ef096117d61558ae88a8f0a642a3874f121a33cc1cc86af15ea29145638af7156212f46ba8a971eee282456d84490ada154c3e988590b2e17d23a7c54705321d3a4ecc71909b5204e680875e8e9f24343a78f770c02283457f8ab315c2165425f8a9b159a292c22488128e9f24341cc86af0ace358c57f8ab30b2a2b8425f8f77141a0dd41e283cb074e0b2c4ec8acd1496085c34d856d10b21d3c3e9881d0512154c30386ce981f2ecc60748138ada204a6c8cf6f0fc1204e42c88129afb11245f940a38146193a31ac08f0c69151e2b2854690b30b9c34d871e8a8f216433a85469aeb159c6b14d6b841a0c6a2a3c1390a8e139a6b1c6270f41357e2ca860c9ab71c143f54d598472172a276c3ff09d93556251857a94bf297c3054d4b8072133a462c4db176623126a4c21719050f7e1ef81509a7f0fb460b8d35976616e2696c2f51a0d34a628e851f094e15fa679c5ff19e5341e1b788689a0b1c343ca4d019ec2155264ac2e70422325267ac4a308b933ce2fe8b0299d70da44ad4ce986d20ecc1cc83c499cf2b8c25f8ab499cb33641c44ce1811a3d2266fc08d07193366180830300753346046808b0391333607080cf05c5332e095882f03e52dfe3448b7e92d7019c4b544ed8aca04e42a284ec999308441844cc78d1218ac5cb4bf389862fca230c3d708c132f602b80a692b3085c4ac4cbb80ae03f40534cb78ada2b3a64dcf490cee17b464d82c5071932c634586270ac6234249fc55d127d32ae2fb8afc8e2f1d8438b830f195616da656c6a30d0932066408ac099570fa409184ea98e331c457e4ca78a8a139a652c3b7071124ae314892a99470bec1c84ca18d82158464fc1a11e91327625f8ac5897a2b1264dc24d0bd932561b08308972f1abc5cb4c8f8abe161a645c3ed0b61322617386990c35320e173830899032d941884c7f8d4a0d62440c471110216da63dc6310cb931de02c80ae90ab0d7c42a4af38d8e182a2fac5f515e5256610a895898e7074453a4c718b2e18cc3054c6d812a11c2634c217012a0a32633c707061d31961c9838b85f60ecc1c54c6180b202a21adc33106b6) (ReplayFast.packedGroup 6 0xefc68c41f7886e347404382bb0b8e1274686843d1a360f3c0348d21082a03dc3cc904b0cca41440fb81d5039e06a46928f851a15259e0b58d168bab259c84f45cf8baa173a855ca0f024a250a5b7cd5316dd429e28585111f01428e0d29071872e41c228bc5170d093a0e0ae817e9cfb130c52f4dbf9cfa36fc2358d209cfb11b42338d1e9cf33a0c73c82af1cf93a0e15582b51d0542666128ba1183642645bc4f2d89523cb284ec6890d1a08041164f2d9e5a17a401c8150a137074427a8152a13313d4050509780c2103a84ac057028d4236233908d0c0e424e3d9910508a1423e02f8146a11b119c25a50858116418c1524cc381e612dc8708078824f049c344868715f208544cf4bb589ea13c45e14b89976a330c5c4903f0141420e58c82a4a103127c3a4507d81e640447738c18a0f329d42419073802e104a838c38f03ca0e22837c1e71fa941b63408c28a0d704740cf4f65831a3d92239c473200d29262cb8a4899a3050c1d1856519a141a604787cc9b33025409281b498ab049462a44878c56121a6b8c08f0116023404a8d711a7611240c688a296532ca46cc44878ac6102424350678806213a831c01f006208b252fc44914be154a830cb59121537e63fa852296b72d6c6c64d4f9a9e37e40d78d9ca0bb378482cc271051135460d78d50a0a706b40f95047a096105280bc08d1c9b0e4c1c649b9811a0e544dc4cb9825e0564299817e996b023c2f249e98c5a10344f44caf872e3934654c2a501fa02a263ac6bb079531ae35c8a8898af0d7c1e54c3d83aa07d25fbc28f1ab616da4ebc9d713f12f9e83c88e697af19bc35d86b701163384151850093f72d6428049d787da27d2454c66f0d7600c400f808b19c222a428049978846147a4acc0f301e231d2050c5250d72163c05041278d1a049a050c68d0142049e3438a0e81432f5c26a8525024627ec0bd81830d721a2435d868b024a049c829904720b2072c80b8a67208625644cb8a37013a02844eb851317ce0f542074be78d121a3460c8cb517ee2ce4149822d03aa31ac10082d904be30f24ebc06f0a4a1a2433386bb0d1a19b428c89d718322fdc59c8ca9052608b40778c57078e31ac10082ab0fa230f46468cb893af1a2435d868b0d6e1a342078039045a32bc1df829e932f1a243468229164e2f9c60c80ef184210bc60d81f70cca23ba4acc52502f6405c0f181170306256433786bb07123e2a4acc20d0d761adc1df829f0d1225644eb8211132d41665eb81250a4a1a1c8218942a0a7048c29289fb1eef0da40c14caf964e2f9c7bb8c14991b097c05e4bd7a0b2414a555c0ef00f127ee29289fb2086414a4fdc4d5191a27ec21b843d195232bc24780f703ee22bc39a49fb8352149409189fb06be05f40d5843d17222f5a4fdcaab09aa323429286b90cce1a343368437087a3214657858f02d62ec428f8e1503a227ec80e81250e622542646c43d17ed2aae82c8437087a2aac0b58c85191a321c82dc48f0a4e1fb47f787c895571494333868b0cda147c55550598a4a410a827c6b9209e038a3c4cfef0f1132262c98c88a0af04944fa483b81da3e34234883aa0ab03cc77350538d0e1a2c55a504f8aea2d0a823c66f0d76411a824c6670cda01bc039851ea08f338404b50438d72163a7c1c04b1f0540fe27a84f319893ede07c8fb686bb1a941ae503b85d209bc1c24d598d3235621f0c68b074a0f82413c21506c20b9c41350398bda40dc1a28684a06f0b145cc503387c625da680cd01007540c602b80aea05f0b1419d8b98a0570bdc18d502784720bb41984dd583ae073c0ed8dd4a04b019407882ab02154086262901f8d4e057c28f4ccb820a0744665501b8ac2068275ac6bd0d820a8a6c8c04f1d69266e0b3899a92a713144a945b1897e16541f685b10892364280cc05f09c939861d482ed06fd380e261853c9bff168c7304d539c06354c0d78dfe91431594275484f898a213a31fc63f1141405e35d86b90389380e0d88d529a7306c40d58d389b5308041a58da5858a093205ec49d0179367e0c2837b071a29926a0cd41035e06ac6ab4d419a8206c47014d8f9b1e34426cccd231b3206b46d44d959b2a06b46d24d8f9b1e06b46cf4d539aa606ac69e50159346259410b895ea02708441098a1290ff21fc0714fff80863ffa808c04300f1403e129824f06823e02806c109029d402e1cf81c6a00f128c5cf50058bb2093a801c5d30d0937260e98dc89fff099403b4ffb89ea149a7fcc3d3092a10527f8c03f00f13d567aa81f49fcf0bb41c04fe586960cfc1e44fe1892612746c04fb785623edc4734fdf83a229e436b4fdd8aba14fa368c6d10df93f6e25083dd02a1247e11481a305e60d941cd805d06391cf648f84150026006439e4fd987ae33d20e1c62903853f5e16382529fa704945b14fcf82be06027e6c0f1059f0b3c03b4fc99b8a00ec096831c9f5b0e5418f4e8186ce0bcc7408fac9f8f04fc2a284e89f8b128c22d4e7f8d1a39fa7dec6c109cd3eee1cd8fae9f630da41e44faf86ca203a79cc5950dba3ce42d94fad86ce26ca7b1cf630aa9313e1568c4e9f5303e4259475d81f20b4425986d30eb922b6456815107be00e41a082509f4f126c3f64fa5891e13d43f64f8d892a0f4c2094f8983aa23827c2c11710d51e4e0ef87929f070f3c7bfc4d507e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9283dc0dd049a08046878ce304ce345c1328d15077e1f963f28d0c9e3b347427e81cd0646054c79d88ef1a41308e06e90048e933cf40a9464d8c9a3452193c0dd02b6308a015c6310646032c06e824d04a608046898d0f010e0adc193907b0056338a193c3231a260adc04380dd049a08046878253039a34641938d170e9210dc0bb8d1d1a461274480c4f521ee41e23a4cce30e92127478e47e599c603bc68c81cd01ba01943f2832310e2094c6878d130bbe176468e8d27093a22b619c908920211f9667180ef1a32037c06e8b4f169a2ea4687826504ce345468b864d1a4e0af487e8d1d0bbe093c4568d1309de429c0438d25093e2402326c0df0196037432c85d9088e19341ce87e4a1fb073415e849d21fa13f469281e71a1629fc87fc085205143f648090dd810e344a5d4cce301de0374100887117522b9c68e85bf0bb2349c24e889d1a3601842dd8f24a1030c8c126507b83da34348408d24805700ac78ec5df1a3900ae6868d131a4e0adc043824904020b1401a85bf169e2d3424e802b083243f4684816b20f617747c08d211e3a03dc69281d521b943f668681d1090643de07b8d20805700d4277907b1a1200ac27e81ed1a4940ce68980870402342487b82c509fa34940f684ef0b7e151c015414b953240ca015cd0f1a1213d469184fd1a4a07e4018802b01c6128c6908d1f029643ee21f8ce282970f4c03580431e9606543ca814b0c3143e62ec82011a1e13bc01c8031005643d468e84fd1a4a1f448748100a1ef344c1008d0f09de00e4018802b056e349c87987d11a4a13f468e85e921eb12a40a850f3855643a468a507b83d2058a7d9c1d11a1930f61d08f7c8f5703cc61e42459f660532026c04d079e03dc247806b0f6a1b4c8258fa50fda342427784f11a4a07ac689808703fa0adc00d9087020643b40b140158bb2368a008c1dd00ce0cb4008905120f6424400a82448023003c00887aaa1e3006468850dd89de16fc2138d1d00d64372877c7110e5a42a40628323067e230c30a8d0906ee342c81488e10206433a876c1d103a643ae6848b8186963462425c0ff19c6010c69080e501962d3c5a680c3091a123c24884931a3e34746928d270a263f6c5c085e906464324688823d109601da457c8af0de543a607280ff19c6343480886ef0cca0532873cb4f169a123424784911a3e347469290a71fb543968578d16a06f13bc27e9036a1c702040804f9989223e6286fc0b321b70efc68b4e1d8f6a1ec480e8e1ca1b3023c68f8d2121af10dc8618d1ca1ab16fc32c8650a1a701b407f80e29eef3e1444f83991f7d11f603a8f768763021405d80031a160ec423e8377219f06a40cf50cb81ca03247cb901100f20984687803d1a2208047174bef80ea0d7c0bc82430306348407290cb085a34747a5879d0de63e5c808807904c2343c01e8d110b762fba865cd2101ca346c5528ee70de61b4c25850b983a60abc38846e38dc63e5a1efc34b1a320b1c121815702b601bc191808f094a038c0728d0d1a260d560e98087056a042c5cd90b9035218541d88d0b06ee067a19cc087056a4142121c34306720d0c67180b70186057c191816f1a2e3484247848d0926347468f8d27085a3f6c68d85bf0bd23b9c68886e904c23ff412143439a4205ac0af806f091e12342498d1d1a3e349c04783dd1fb6432c35285e900fe0d5219cc15f09162d3c5a6818306860ce4690848f0926347469385d707bd432e04784910926349469380810fa14326133825b1a2e0cfc6884a7387b229ca7ffc071169e2d347ff80771a1e00f4100804500760f6468d50c381ee430c68a90c90f6a448a861c0f707a6123403680ff087a2a948618d252196074c0e881cf1a323424685808d0fa212c469387b520963e3420a84ef0b8e299c1a58d10a19710f455290caa19b10fc69150cb81ee12342588bdd0f6d430e21e8aa501ee123425887b52096430a864d04b1f1a13bc84890c903a607440e78d191a12342c533816b06460d2c68b8d1104ba184c68950c9a18a123407b806b01121c443d880f7091a12c421e8aa4a18f03340678650a18b0aac68950c39f1a13f42788d0902da348a565cd1504ca03e415882d104fe344a44dcd21006a343413e8d13049216fc1bb81f9091e03dc44d8d27056e2b2a44dc201053a092444d4acb80d6021c565874720ca412c7d0841903a213bc81bc1631a113236079807697df080479248e783a63432385c0f90e161ec424e84b68f73128c81947598bf6342a355c3d307a234742188d1a88bb021c5f740199a420aec2e3849d01f23234671801904ba345c0bb8d231a1a448c3da87b920961aac20a84190c7a0f341e9903709e2181468f8d250946193c22e401980321d6447340198b8e12748259091082a00645d64c8d81f20aec64650c1891e348285fc0f91a4142f62498d20a177075468648158006004440a4b8182c62e0408c85e0a16f435c684464f839a07440e78d091a16045c7c28f8b0732193a85acd0b2167073c686503787a6347c1e78d1b00260ac407c848f00d6421c7f586d308ca40dc8038d24a06f22f46864f278e5a03dc0fa4bd39a1a073c0ea81d31a16349468c8a6702d613bc2898ce31a3a2f4c82590891e4d2f4e533850d0a2a2d3c5a6875917a640dc6884bd382d6338c1df8bd31a2942c668681d3215f) (ReplayFast.packedGroup 6 0x2146018069210e09d4828904b0c0a17ac2a78d25094e34742e383d3082917ae245845507a60f444268d1c8507045c68581030bd6193439282830956129478e8d24850717ac08d8119169e2d342e780370bd6311c08b8d0b02ae344408c811b17520a0c3294f1d9a3e232c1bd8d12850701a430282831a252ea65a78b4d1e3a349424d84971a3a347c28bd0f51752145a78ecdbf1c13430468e4dbf8a2643d2326c5eb188e045c68581d902ae34440348085023604646018b4f169a042c3268d251a42123c2468d1d1a3e144c2f08fda8bd717ac623c7931a41308e08c8117093e127424c8d251a3a347c7a88fda8bd7349c0ab8d1100d2045c85e8d0b03b20214601810b0cca07640fa8d0c82af055c61145e38bc617ac3424c03988e300c6934c47856e344a611c0350499300e60182a9006a4012601c9751a212ea6252861112ed078605f81e117a60cf468c4a7f8da629fc2584a8399c612443c9842f1a363b9c37986d30e7629fe2328520920301942488793120108261048d271a2610bc68d8a830907124c68f8dbf0906181c1e89092944b0ca419690e485b30744081800514fe433c16c498783ba42240338793130d003e0ee80670f26239c4b886e9211240040a986d709de003c4128d271e5a347424789878672344a4b8c79300f1239e0ee80670f26000c004800500861b5c687871d203a2c643ce85bf0e4634742f48d27104b124c15e90508eb301a43c98261064a184c84888e706711d1e0348d13010e1ba438884b591ce34621f2c25f1ee5052e1338d0e809b34740a585bf0b8e344421f8b191a46343c02688bc829734741e7848f082a412c3da88bc80c7346c68e83cf091e01ac04787930022128c25a8d271a1a018c07f90d320820b046888d131a32171c0e990470671018e04784a3096a349c68e8d1b00222d3c5a68ce30e8e16fc2e38d1116320afc82086251a1e018c62e824f006a00e4874814b07ca34223a3c48f0f26227225acd1d1a36343432c801109460b0c8698ce3091e1e4c25a85bf113912d6247806b0f261f6c6898d19010e074c15a890089071e4c68f8dbf09690eb624e806b056e021c1b5c7931a1a07547f187aa84f30afc171827d0c6218942088b4f169a128c13b8d1f1e961e54832910506d6177468982b70c0e1cac0ca827906ee0eb40c78d191a161bb481c436b849e344c0fc82b71c1109de3c980110b7e120c67187591a220afc58c8c5d11b2093c1718d0f1a2612ac25181f9073a09f40218d271a3e420c15b86070c5a09dc301874706d6422468b826700ed1d662df85c7144a349a241c0111a1a43648618d1f094641048698d110586171c69341cd8906104a05dc4f520f100ae79d86ef0fc900460158d111a4200442488d2503da34640f58d09065a34340f38a7f0f263f7a008cd21039a34340088d1903d207940f68d0914fe349405d8d2309e6053c38e83278da622f205dcd210f2634344128ce3002234640f48d0903ca29fc0158d1102ee345c1948fde802334843c98327104a338c0088d0d0056344403481cd05723f0a008cd210f261d6468e802b1a22021405d8d0b03c607940f38d091a32349400884f3086a348a412cd210f2600ac6888971010a000c0078d0b03c607946848d19188e20924b8c02b1a2225c44bac2b31a2525c63ac8d1d085e346c69087930056344403481cd120341448448ee68fcb3b9c426479381ee3432193c7591a3a0c9c21b8ce2864f1e4c0158d11057208ec11b8d190fca0c9a3c9c7591a3a1e4c426c42f1a351e4e0158d1100d207340228ee70f261ba411c90010e2202140078d0b0dae078c68447599a4200ac6888069039a1d6468481e903c607ac68c8d0b1a4a343415c808501ee3e623b6c079001210523accd21091e00ac68881cd1a1a03dc3ac84fd1a4a07b40f38d191a1629fc15c832d21fd1d666908d0d091e03dc44c8ce3219a343469081cd01ee29e40158d1121361d643b647e5909a3e5a3c9c02b1a2201a40e68fc1010a342c0f181e5216e34623b6c32d1a311d660e681e903ca07b46848a7f18063492193c1e903ca1d64684402b864e00aa326c4911a41065e2ef824e805734240158f1d0fc900ae6868d0919c61e4c077802b1a4e308c1008d0f1a26010c03b86e90de240043ad876d1a32065c326476d839a079487c8a7f029d00ae67190bd0056010c5d48d0e80571e4c01580ef039a1db403b800f16411db60328793039a03bc015876d1f82342c15e81e51a311f963c980dd049a081c21b8d131a3a1f94684874302ee348c27a890103da079c68c8d0b07220dec4b8857712e924063c980dd049a081c21b8d1d0fca34243a181771a4613d4631858d130d1f9668981e903c607ac0ae816d1a32342c1c88d251a460dec27889708f271e4c684832783d207ac68c8d25064e1b34693479392021e4c3f250f78e3a1e7420c49018fca10dc06e82530bb234743f28d13010e0734693849d056e343421f89011a451e4e87b85bf0bb2177c6938d1d087a346c1918d0d1a4212741e780f721fa105468c879903ca07b479d8a7f0f26349287bc0dd04a63c761918d0d087e10f421b8d231a363474690909b1e7a3e923f2c0dd19c63c7457382531a1e43241338d091a2e0cec3f24f1d8bb2349c78e8d0903d207ac68c907b8d9a349278ec5df19c641ec78e8d2503da)) (q (ReplayFast.packedGroup 6 0xae01a802b023242fc60e8d14823306140158255006a046408d4255800e34740858029005e00d4008848b093a126c6938d25058e095407182ff047b04842668546805706140038d1d021600a40178035002200ac1628c47049a0c8c17f8121099a046c245849b01c6151c69241f7864640a2015cc470b7e34642e985d90056001c68e8d2702ab127408dc10b1a1202140eb8103180640a2015c0071a3a349c24e810b1a12075c04280671806040c01b803500220c8c0aa8d15217e09347d0908701c2344c7fb879d06f62a644bb8d1f07a6232c20d86391a49001e0858d091f66042c684800703ee34441948d17065a3464326843719c6046c01585bf180642fc12f8815226507de2ef802a823700ac69084930bae349a015cd21021634247d9803702360544085843719c61e4c2778d09020600ac0a7411b8216342460181030916129c2508d251a3e34840ef80890f2629d4690879302163424033848b094e34940ef8c030942347c04487110dd213cc691842d086a346c7738ce2800f001c2538d250216342424581df1a421e4c0818c030942347c0449028800f07dc79d86ef086e338c0038d11023634540abd0bf0fc9046e01a811b057e055a003c43719c607dc79d86ef0e3620cc60180070fca345405b811a800f097c1f28007047907de0858d091f66042c68481030dad046e0858d0900ce300c081803703ee0afc1608d111a32344c0ee80870236311c82841f7821634246018103005200bc00880e321a603946718d0d03a21b5c8148f3b00063dc20abd0bd1a4e17a41274155857e00d4840411ba03a42440aa87811709046619182508217300c0818037169e2d3408b81190236342c042810b03ee055c69382c305920b1c68a8d191a26344485f837b00d20a0c1358d1d1b7e349428b8d1f1196125c7c7426b8216055c69382c31a2a0b1c688827b0592346468990bf180609ac30983251a2e05ac67190d11f2d09ee12f825d12ce338a135c10b02ae349c1638d1100d2045c68582c91a32344c1bd81ff0586345485f81f701c2021460180370e724244832905104f61254302826a8507055c693811b02322d3c5a685ce82af07dc08581171a16021408d811918062d3c5a681571a2a0afc141845d08aa176c68e44559a2201a424e845488bb042c0ab8d15057e344403481f7022e342c0428c030506308c22acc471f410a0e08b8d0b0216055c68a82c11a32344c1bd82bf1a2207fc0708c03006e419413d86050c0e09ae4bb8d1e82af042c070811b023200dc01a8b4f169a055c688826b1a3a178c0a8816104a109ae08b8d0b02ae34440fb808504d6338c032849d006a046408d82831f6e3482141cb4f169a09a468b833f04a21774801426b8216055c68882c5059609aa0abc15704be11520abd0bf02ae349424f828308ab338c00c834f886e3472141c1f700d2045c68580851806417a0abd0bd00d242fc0fb810b022e342c042811b0232300c01b90a91066038468981ff175a055c68e41f7822e42d20abcb4f169a144c2ed8150821734341a78d27217a045c68581cf0216055a0edcd1118060a0a085c1db1a3a042c68f81171a16021408c8c030b7e3f6c7a8842f086e349468d8d211202338a0abc1571a22300c0178029002207dc07180e50bd60a0e22e8d1283b70d3c69385eb005e00a400881f701c603940ab8d11022e342c60185c7093a1aaa085c34f1a4e12640178029002207dc07180e5050634640ab8d1100d2045c68580850232300c08184551a3a042c0b08f51077a34941bb81db1f1e232a085c4551a3a0d3c69384990bd600bc014801103ee038c07282831a32055c68881171a16300c081803702a216fc08585831a4911561a78d2702ae34442e38724869f17ac0178029002207dc07180e5050634640ab8d1100d2045c6858085023604646018037169e2d3439986050c22347c2f0834f17521a148368d13064605840ff86130e724244832910520a209ec0c78454869f004408b811905060d3c68c45e1969a2d3c00881170232046c1418d190e66184468f85bf0bc21c9468e46118c220d3c342473383ee0a0c68c811b02322d3c5a685cf1bc51c962f5802f005200440fb80e301ca055c68881171a16300c24a86aba1661cf2085c069010a076c3ab810b06461c941de83771195115630285a308aa43d41e98d1c8bd70a0c68c81571a2217ac68e84370e8117ae017801103ee0a0c68c81571a2217ac69380191a2a434c39945eb822e046408d81f7169e2d340ab8d110b9e0a0c68c80110ca230a432c833d1a2a097468b434f869e30a20fbc2831a32055c6888069022e342c601848b188e17ac3558d1d03ee349c25584a51a42349468f81db15ba3fb20fbcd13003234540fb873399c6098486d46ab8bd6055c6888c471a26122c1418d1900d2045c68580851806129c25084a91a4a347c69381db0a9e421c13a87330d561d06671826104be345c326c3bf1a2917ae0ab8d11188e344c08b8d0b0c9a347425384a10952349468f8d2703b6153c30385eb132119360ab8d11188e344c24582831a3201a408b8d0b010a300c08180110c9a349c25584a51a4a347c0ed810b21521c9441988cb0f06184a326c1ff0916045c6858c03175a171c3a0845d0f3a076c3268d2507a6128c68f484d867a2f4a326c48b082917ae68f8d270916) (q (ReplayFast.packedGroup 6 0xc9213bcb4f169a3d020ffc1db1a3a01346718d210f2607fc2528d1f0dc63d2a0ffcd1d009a338c6908d2703fe347c25182739a4a0eb468941ff891634740ed804d19c634843c988d30ea2349c5d68d11169e2d342218f4b095a412c3ce82790f6a1bcc32d8c8d09661b0c01e8043154a343c2dd82910345076e19b8d110022076c32c82db1a4e348415d85c71a3a01cc2178d1b03fe038c689808f090507fe25384a11a4a347c044834283b70cdc688804d19c607fc22382e31a4e0aa416085c71a3a10bc68d8045009a338c690879309261d1c0ed41ff866e34442df804d19c6019400882d71a421e4c13b8d1d00e610bc68d80451a26021c15981ff0686349425380e3011a00cc0478d0b02a2347c289848d07a209cc6844343885e346c0268ce32176240213bc3371a22348424782771a2634940268ce300ca021c159836a866f34842df8d1300220d0c69382b7057e236419b8d1d009a338c24586250f260eb4692827709461f3468f83d30c0e01346718b191a1e010c15f824f03f231740328b4f169a3eec48682df069e43241338d091a2e09cc80786ed1a150d3e4b1895d0bfa216a1a1c659088e0e7484186230c910cde15f804d19c6082469042d59f02093a026c34f009a345486283371a1234846868793219a018e24781d109ea0b540099078809b343486c8063009a349a031cd211a1a004421b83511a3a430c68f404d887a346c6908d0d086e347402690c31a4a018c68f43379a420d0c686800700222d3c5a6833703aa074c0e78d251a32342c28985151a3a430c68f84a30c9e116c7c5838717150cde1a183371a2a10f41bc83551a4a144c03143799a1a435c68f4355866e345468690d900220d446938437066e345421e8d1b009a34321a8c4a50586434a1a1cd0d000e00440b1834302da348c21b8d1d1a42430c68f8351087a346c1e783551a4a13c42098fef1e4d0d5669084371a3a34348618d1f06a20cdc68a843d00c50d46686801103aa073c6928d0b09463ddc2bd4337869e3434247806b218a1e4c0fa872d21ba1c42192c19f1a150b560e884f5039909ee247877a8463349c2528d1f095634941e9808903f201ac3c9848b000e004411882011a1e344c155827f217642a482885f50e96412c5348413082a182481b84fb09ee13f44038d0906f22e02104c27b0952065e104819684f7095400888d882af00442538157057e095446c4157894e2d3c5a68d1504f605442778513214e34240ab86e920020b5216cc793058a0b1c68c8d131a4e0774043882485ab09441278323058a054c0ee8d1884f71e4c01c83cd07aa0f7468d8d1f091a368c689908d1a4d031687680ef064601940038011018a345413d8d1706aa42f46938d210ece0a0e1338d0f0bb22c6213dc0c51a2a003c69040c5856a021c87680ef0646019400882cb018a099413d8d0f21de0804141807900e2001c01e80451a3638bc2178d1f092a3472141c6e905061df41bb88c28507001c00886e90dde1df4332861511c2433c68540c59a2643b41918d15217e001c00882831a320b540628325067e0d0419b8d091ffe0b645904325850609ec68c42d59a32344c0468d0b19460dec41b428380ea0d2c19d8178818b43b419190bf000e0ddc17d88c30efe031484490231ffe0d44684427b9a2a0c8c85f806500ea001c0088355048605e212ac25518b909ae4118d2484ab2c6468780431a1a348403280e5019a43b40078d1704ce01dc844824f21ce344c19c90e921d5003e191833f067634240078d18847b010c0edcaab1a19046e378875b04be0ab485f82d48233127415890bf1a26021c8788d231796314468c833f1a1213d40ee9078821716742a840b3858e176446c402b80da302a014c2bf0052347412785bf0bb2349c85e8c47113900a615f81968033075456e4007800e34748608d0d21ba311c00c810b1a12300c0818c728033311c0858d091f6600ac68880071a3a046c68c802905820b2468a80191a4d00a62778029021634240158d1101660ca468b811b1a32001c68e84f51a46019c6019051211208f40ed864d04be04620edc02b03b508f611c8f9721f502ce27780b28237042c68484ef0056344419680b38236042c6848c03020640a4014c0b31a4a00a401780110112347c251854701c5046e0598d25002203842c1402b9a1a00ac689808718060afc68a90bf0216342403382c51a320774388872d03ba07d2015c02b1a16047c01b8021005200bc01a8b4f169a093412785d31a0502ce0858d0903be001c68e84fd1806040c62390dd14e900ae0038d1d0216342460180850166345485f802b1a4a126c56f402b800e3474860802b1a3200bc0598d1504d600a400890bf0506038c0858185006e008408d8323077a336411e411b8166345485f811a823305dc671402b816634540158d1102163424196827a81670464693802b1a22042c68481d7010a001c68e8c03020600bc00882c3188e0a0c8698ce31a4202cc2478d1704aa40a2141c1191a4e042c68481d7010a001c68e80671806122c25284ab210e347c692879d07a613f4209427ba17e046c0038e0884d742fc08c8d27005634440858d09000e34741648d19065a430408d4119988e001c68e802b1a22046400c8d148233042c684802b1a22289408c4255865a42ba0aacf4b1a3d046600381551a39) (ReplayFast.packedGroup 6 0x34640ee804d19c6019401e80e521ba3f02062c03d019a0134671825f049a344205ec20114e502ce19180111a1234640ee803d01ca013467180650033437438890290dd2001403c40118022057c0398011007a013467180191a22095435180bc803300f46868011018a34742898d2503aa34842488509009a338c2c680b301ca019400c84271332291c47c82350e21006601e8d0d1a4200440628d1d0a12144c2c68d25016603940268ce300ca2a0c68f8019046e08ec4b440c5807a3434690801109de03940268ce3000e123c68982b318b207545e9826a817b02cc7f7803d00e6004427780cd009a338c5a78b4d04aa2c2c2df8d0f1732171428781f91a3a212c20c40b3802200f40268ce300e602cc68882550d461ba407280c9018e001c5a78b4d047a3b9c6878d1b161608041a48a7281671ba401e8d21002213bc072804d19c602cc1308d171dce346c689842f056634742478c59109a12d2059c03d01ca01347cb8ce2802301cc0598d1d000e00440b18243064600f4072804d19c602f468c834b067a344468b82611f2e1ba47fe8241007a033c0668118817b00f40598d1d000e00440b182430646033c06680bd1a22031408cc5c721aa349a062c03d01ca01346718d0d03a601940ff8d12817b00f468681d3016634740268ce31a42001c008816304860c8c0728065067e095468b85bf113a2fbc68d8d1f21960f7c37490891a4e1df41d88824816710cc059407380e63452059c04d19c6001c008847d02c501ce026803d0596040201ec04d19c601cc01e8d1104be42fc08d8f9680e3019482f403d81660b1c69380731a42344c04382a901a642fc0268ce3032e343c05e803d02ae347201ec04d19c603142df803d17ce323201ecc51040201c40268ce3000e00f4022803b1a360fec21c81a3045a046461e40c582aa063a05ec04d19c601cc85f80b30552344c0cb8d0f0402348404380d300e2001c5a78b4d04d2345c0ab8d1d018a06542ee80bc82af013467185df0686055c69240c59a360134671807304d2345c85f80b30552344c1628d19032e343c6908411079e11040ed8c51018a34320edc04d19c601942df872302de412c16c8d08832f010c132827f059d0656038804d19c6001c5a78b4d04ca09a46878d17040231441a080bd80c216ec1898a7281673484039804d19c600440598d1d091e02f42df85d91a4e0ac40aa818f04ca09a46878d170e162f2c438833f0c7a346468486050d9a077469281951a3e128c31a418fa17e01346718c8d007a002402280430e46346c687879b0b7608043ad822b04fa0b420aac48f217e22ba05ec0b31a3a01cc165804d19c600445738d0f0086099464686f10eb62b2c127823111b102ce0cb85df002212a446c4073809a338c68a80b31a4201cc68882bf0bbe0822039cd211a2a02cc0398011017a0554249848d1a4e347c161808f01c505560f080bd1a260acc043804d19c605541308d171a421e4c68a80b300e6076c032801120a242445c28323031e349c16180e3066a0efc80b418f9a2a076c68982b31a421e4c0268ce300ca0784043905121222e1419180bd016601cc0038011031e347c04780e3058234641968d0902c6144c83d418f9a2a076c68982b31a421e4c0268ce300ca063c0f0c04d19c605541308d172162345205ec0bd1a25063e3038087210e1b5431e4155831e345c69087931a2a02cc03981db009a338c03280111a26021c1598beb212220cc11f815501c6122c25390a91a4a07845c68d0882ab344c047883f02aa347a11fcd13010e1e4c0268ce300ca0b0c1608d271a3212d4412418f9a4234540598073009a338c0088d13017a063c68f808f01c60b0c1608d271a32124c3ac418f9a2634540ed80bd1a4202cc039804d19c60044221848d0eb2346416080e3107e05562e885d70982349c3038840817b0acc0438d211a2a02cc0268ce300ca122c253836b1a4902ce6898d1d03b601346718d21017a347c7a5879b1066123c3c980b31a220acc5c28beb047e065419182611a122f4c68b40b39a3a076c0268ce31a4202f468f8f4b0f2a44140aa801100e2189415f887f01664104260890d1a4e023415b86070e56342c0ca818f114502f669081550022023c8208d111a3a076c05e8d270586038c0378d091a2608fe247804d19c61e4c03282b3047e098468b83bf1a3212d419681ff867242445c240bd891e0134671879303b6019415d80bd04c2345c1df8d0d1a32074c68987470672412c3b641559a3a07fc0ed804d19c609cc6888d0d1a4209dc69384ab02aa34943cc86650f5509de0268ce305760c9405ec04d19c61e4c05e4155809a338c25281551a4109ce13b86c10d7a420c2ec8d2704ee0b7c0268ce31a4209e4139427783b6122c070804d19c6111c1718d271a421e4c19b875111a62eb468882771a1e010c4578c8c866f01346718d210f26122c03283371a2209dc68782671a2e0efc6868d1903a622b46894337809a338c15d832584c2345c1df8d0d1a32074c0ca8d1f094641ea13bcb19161617bc48f41ff9a3a03840268ce3169e2d340ff827705c6196c1e0898f1a2e099c1308d0f1a2208a42f78b1884ef122c0268ce300ca001c008827d04ee1afc14a8d131a1e021c0fe825b04ce344468b83bf1a1a072c68c80ef03a6031415a90a918ba17143a5889b0e7e)))) (q (q (ReplayFast.packedGroup 6 0x7640eb81d103ba38020ecc70b039e07646e8470b9b92370a1c8c3911bae073c6e7439183ae0744706420984120e42378c5f50dc723543e746d589e6145a368c1e5070e41aa366c06d00a23402355c49316091aa60f483c4838339040e046579e7a145a32ac08705564142242c6bd0b1d016e242805b08fd18fe360810c868708541a141138a76057c0be863f006a133408981f1136519466d5803b0b562322327c4a508b5193601b8025028d18fe0af817d1f9e01440a3463d87aa17a231ac18d097e3d8c7f34625898a274215cc68105a90ad615c82b51d21185638c830e8a8304bc09e803a89ef073c2a042fb85f613da0f8c6a303e10c96022832480c703dc031461381ee448a308c087204918262498fa888fb157423e44838a8a120a13bc55f04ed17d624787ec80ef0e8403b45eb81ce3fc20e1c2df038517a629990208bcf152482145e389e23e9a2f0c52f135d176e30e863e83c7078c7df45d180da3b82075c0f501d5173e30e89be8b8f157c08645b58abe2a222c0ceb50451017602e8f788a8303a4829451783ae4032038c29300e106e60f3811103720682287c675189914262af862b0ee1140e162825287c318a41f044f7828218bc5cb44dd8d32409a25ac565109d1286136828e893f0e7c54d4483827a1014274447d8a82139a22ec69d139110b62168a1a88ab164c6ac441b87da106c60f44478d16274a216c6011439106e5a587c087fb157c2c74157873a055a1f2c5b316ca0dc21efcb150c662c5a1e0c3671f9204ec7be43b18ac613921d6c08721490de648e8c3e86e7166c656437185d20c3a16ac35706b20b1416a436b87360dc418d867708bd0d566c8817885f718845cb423787660bec4ad410b8c3e042a113c15f1f2608dc6d5822686a33a047dd434b891e12ca1a4c04907e61b4404c422f86da2c92080c2d30f99032625581ed0696402c046839f039603240808ab11f563112080c34b09560dac08086b705920d2c80584ab18d621d43fa410181920d2416481ed0696402c1cf81cb022208bc04684ab06a20ef41c38583188a0d5446886a302021a14281858e86d7043405e43518696402c1cf81cb02220ecc72040c983da032464c40d98cde0da46b140c983da12ac06483510b0503261a5900b073e072c11780c906d6241a064c0c9073e0d2c2b587a106e6036431184470d520f2a1b5c65503790d5625587db04aa378a1a8c539209104062d2878500a2195c080434f891e22621a6c1d103e50d2e2b08c44869307b43e883ef19310d162c986970c6d0d0e1748afe8023126400843418f8e37aa19ec12509b90ce64bb8480866f0dbc444432d86de2f6205bc5270f921c4c7f787310826030405b81f2864b3e248458aaa86272544417878a85b3071c02b81c485a315d42c642cf87420dbc44142bd929e088408d42bb82220682159ce6b08d63572141c0570151055635e86c102aa26f418f42798d1a371451c868483e314ec0f842778cce19c45e7423d842a08f41884273806a008411542718c460e5c152426b8c4e3c5a12ac6ad139d090e32187e684830e6c4db423f87363eec02e8f12847b2d942da423b82be14e410f82491f7608c426584290a3d08c61b38231046f0174029817e846300ec0968f24843f0bcc1b38d6284132fd41c441ff87260f120f0c6a506ad076e36083c4832f079c6aa419585f63a3a0c7c6891071055e16f83c282ab0ff420684e31b41052e1438271061105163468c3a823718b42a84119874624e205ec1ed0b0102ce311856e80ef087c0a2831e80e718bc5bb407181fa01640558f1b13fd013623a8460807b0e7c1e3402981ee201200cc39b1e2500461e88a84801f192432884a50add001e0038323005234440088d09003200f40398b0b1a1e43cc6894007809a00f408080291a2200640088d09007a0324063804d19c6001c5a78b4d04aa003c68c8d1321e60adc6878d27161608042f383450179003e01e8d210052344400780111a120134671801901860394473898700ed00a64ba8018801f00640268ce3001e344415682b904c2439468a400f8032030c0268ce30052346415782bd1a2a34846938119001e0a0c68b40298032030c0268ce302360cec014814b1a2d006600c90c11a3a0044026843302f500a601e80cd0402093c35280c9018e01346718007169e2d3419d83451a2e29cc1348d1b0052345200cc03d0192031c0268ce3000e2d3c5a6801900e23444059811b06760d141a68d1704d2099c68a8d0f040202f605e80291a35046e0088d09007a0394066804d19c6093412985df1a42343468e90331131031617a8fac816700446848fb300e2344486e80111a1200f4072804d19c601947e08005008640a46878323023501c6059803d01ca031468a90d1016600f4072804d19c601dc0aa800300e105560088fb31a1101c6059803d01ca01340388ce2818b00640088d09007a03940268ce31a1a074486f40b3803201343a040198022342401e80e5009a338c0328d1903ba02cc688832d003102ce0628d150166346408cc04d19c62c2c6878043007a00446848d2103ba03940328d13067242244b840c581660134671811904ca097c0628d0f0402344208cc03d01ca013467180111a1234640ee811917a2344208cc0b3009a338c08c80431a1e046e100803d019a093208cc0111a12) (ReplayFast.packedGroup 6 0x441548ae710e2080402985f3045a0d5c14a83190bb2030c05f843d00da026c35886b30002122415b80eb18bd004610080331bce00442fb85f90ad6215c5814033802215ac42b80330bf2018e2fb8b0280670a540b88201183a0f22008c29502e208040088722802741e400981cc802300cc318801108ca10dc14a81710e5601c40a4843d00a6427410085bf0bba17cc2e981a3045a04b409b831510fa018c24980bb03a203dc07581030d0a047c3048f9b1e62069208fc01108ca00cc3188053213a10f403882950e5610dc2df85dd0ba608042f9822d026e0c5443e80630926052405d81d101d603dc0b8811f06461c9208fc067023e065484390290f3a005c20a8e3d08d2350a0cac0830112351208fc08512d5040e418807b0e4240247cd810903ed03ae14a820100a617cc116813710fa0c6418a81a30ba6177421b872b00e24274036808f01d61d1435688311fe6238c8978275161502ee03680bb112e023c3be80eb1e4215e460040eb811e1a141f186cc817711a42338d5680c7119405d8bff1cc639bc3428063056502ee0e880bb1b023f846c38d8516d613d43b8868502120a5c6a340bb83a2020c07480eb1dea3bbc24e80ba81d7020c232846b087e3c046608efd0d0a018e2518e048067004423284370e560a54038843d00a64274100824b0bba17cc2e985d9045a04dc18a887d0066336c7878f031ce23be46c4868509ea07441e780e908d60734784848b1c0900ce01980eb00c63bec2368d8a81d73bc42368d82806739942368d60802310dc14a81710e5601c421e820100a601b40088033020603ac38d82010be617641168cdb1e1e3c0c7388ed91df20c6404d84f503a203d41e78f09092a0732081c733052903ae0088033086e0a540b8872b00e2019c029820100da0c8c08f824f1bce368c06e81e101f206547768e731e0a3b3c0ee848f010e40a40758b9b020604241bb81a9033e393a0cac32303b204440ca820984123e2a0ecc0f9029207641188291091e390c39c8e688523019c814905102124074721909b1c1908c604380851c51047e1918149213a08042df85dd0be6174c2ec822d026e0c5418c8357001a1a1404d86090ea20e440f080f9023e3c2c77f80631cd907863a18edc823f0224033908720521e740848ff91c8500ce0408071029210f4029820100da2c6458582bf0bf217cc2fb85d905c608b4148829306ae000404d84811551004621b829502e21cac038843d00a608040368631049617e42ee85f30bee174c0d1822d025a04dc18a80111ede047c585829303c20ecc1dd819f046200cc06a8339116108c61dd8293092608b431881490efa08c476f84170eda09d220bc57907fa2aa213ac3cd064616fc25682790eb61d6208fc319062a052484e820104ea09347cd80d301ba0384410877d0b06047c3b3876d0ea909d624981370b7e18c40a4832306ae0034342809b0c1209d420b84191ff209ec27a8ef2882f105c71e8e3707a21262304cf1505751266249870b1c3e38f471b80f92119105e2498067010a075c08486ab205203dc72c42758f32412c79d87b50bf618243854011852a0804029824b0be608b418a8137025a068c2e985dd086e1cac038843d213a16fc3188f6f0022428c0d04011882e09d40eb801084eb391c7118e3f1c722f7c27a849d0d0a10643dc87950ef63912008c067010a04243c08ec71dde399c66086850f723bf424c80110f4609d480e90870dae03d41918b0b1da11e0624e877109ea335477a8ecd0d0a0f3c3dc84151e0e1e543bdd10500211dc687b814e882f3c047868ef71c921db427a841702123db23aac0670d561d523b3c087010a389a125c2950402092a385ce2b0e1637f23aaced51db6018c72d472b82e60a56100872b05291d2e2ff8b02887f0f3c21f472b80a608042f98f250e56080402985f3045a2f2c3b847438e96397208fc11f1f151cae03881490e851bc627a86f0887f01ac24e904c86af1a941ab43c18a8213a21abc2f306ce0d5a14acde718a230747d84071840201c46288c1d1fca01c414a836918a10a563a1820100e2092e6f38c1d0e5501c63c0877b0402014c2f9822d0bba092c0d185d90ba617e42fb843f086e10f484e80711605026e0478279078101c61b382f306ae114c04088571e4207b4342829701360a540388f6f1e561ee41a08aa881370e8413e809b01163ad42c7409b9e42114c2df806d0782038c1e6827909160ff443e83410136374c6fb8ddf1be237b46e58d3300d601243aa409b813603b407b8d2a81371d3c25887b50f6e412c33284150ece37a4697809b1bdd1e0602982010be608b47cd8b0b03460e841b783c28eff3c447e3477d83e2132c5d3477b8402014c2f9822d1b520594792877196161d5a13cc3e31cfd047e01b811f04f10d063e383411a6211b46f9476d829207446ea81df1c151cf639e86d68ecf396471584f71ae51d6e38e901d0f3a1cc420a8bfb16ce2f6c0d689508eb317ec0a98be109e62f8a3abc36f07911d462478493091a3bfa3a5c0631dad1d1e2c188568e83127487b81528e7f12ac2c1473d89ea43da39cc1091fbd1cce7cd872b82e20f22392cb0b1f360f22391cc1d0e37379c1e44537873a0f2a0f0cb1902ca07821a2c21518ce0d121b6c36d0d4214da23dc47b12291c6605984a51e5d1c2e0318e2c83b3)) (q (ReplayFast.packedGroup 6 0x10fa41ec83d178d1b367a487710d99132e35685a304af2ccc265803a83c333b412b8cee82ab05540f0484189ca1af42a842c5858a403a41fc46100f63fd47cf8c60907b030c12d878486830d044998a6113862a54137818d1b8d20e67ca8b19078520de4ff83ca906715747a0400f801e15ca418c2791e46003c2d48f3484f315cc291808f04f120be2e28da5078d208e80d858e90430ab4078825f119d2056136806c900b2c2c7cd83c28d530dbc402426983021aa43ef426184d2099c1308e7490270d7c402c39b07951fee07781f48feb2b442b68ae48fcf084c03847e584de2712070c0e120e918ce3198a548fa3083414645098cbe136a263c08b05490ec629984c5076112ce3149084881b1b0435f8bf883c3131c0f0840d096511be31585490be610042848f2b1fb61dcc220440782720e5c67087d10a810c6e110846f07422edc18d83fb080e133a3f1c5950fc640f45a082e51ad51f6e1cb87d186023d2483882ba8f9b079c82240778442100c03b4793842a320a3a8c4cf06351c2e62e8fd70cb90af612f8792826703dc665411b8d1a1d4203bc3a102660af408d868100ed1a8e313870a869703dc1a5434f81de0d3a08cccd102310976356825c84771a8c11d47c7891a4232355c0671c390ac615886aa8f870e9c6cf47b981ea42e2014c1d500511df63118cae857b11bc15e45b599be16d2223c629088d050e1ec805f80be103a08cc14302322284112877c8f5707b451342938526294a3d1c183021e06023d0c2e71451036e35780da8f3714bc4d04793855a3f323c8c2e121c51e166c78d391aa237ea29ec4bf0a791bc617a86f08da31b440f288fd06391e0e0ae81f08a3707b40f4851a8f0304ec267477f8cbe16da3a4c749053d1df610e84148daf1a2c36b477b8a8229123b8c3b710411db61cd836f076e12723b3c3a5031d1d6e2b08f568eb30bcc09f8eea8eab037406582e28ea30e8c0de43538a76265a0adc3690776056c1a9474998c20a8a0bfc05502fd105e09684168e8b165c52f43e38d5e0f8a0cfc6af033d1d0e01c802504551c5614f87150545139e80c84e68e7b04440d246518d5a194239cc57d078d1b8e37190a083ff0ecc0ff47338a8e215a30ac3bb01c5169e25e81250c2a136220cc4270bd10d9e1d082f31e320d9c20c831a8997132c2d3472b86be231a392d0770f851c8e25f89d92141189629686248e43092c4068a2703da22e238dc561113e192c1358d911bb6162a323c0a50ace071a1c8c55f07211916322864701c51c5602c822c8e170b8432e40db87c21a2c2b280da8de31b347a440db8732036a371c18d10251b6e3f086db1abd1b5e26285a688d711ac36b846908ce35da36bcee308da35e2235cd7b1dd211ac772453f8aca14fa366c1a1057609cc06243c181fa02b200ec01d07811a7600e877c8ca30074328405d803a01722a0c01d0a81089e00e822682030074080423b803a08ea15ec01d0579169600e85a48b4f00742d34155803a0552121c01d04851a1600e904e8c13007468145d3803a253a2dac01d19c915f600e8ede89d700743fd44cf803a3712259c01d1b4112b600e8daa893b00745584499803a3362245c01d0fa110fe00e8f5a883300743a24417803a3c7a071c01d01c500ee00e803a882b0074788419f8d1a067a1f1c5610732192c12a87a8872318bc0a2438184f23cba1abc68d0746095217bc26f0f2101c65a080710fd50b4e1d38380856700d46a54297831a02540d94295881a2d542754291815e219402c810a85131a1413cc01d05a509d61e783f284bb18842af898e84970e7c1e541e183c20c7a08cc14302321a0c450423184ae2caa06dc2550281035e6dd8cf104b636ba037c2cb00db0254147401d803a0dd4037806d0a9a060200ec01d0a92239200ec8e501ae23347ee89070b6a007206bc0db01ae13bc4838583191e24fc00e41f7891e104a0f0c68309d500762fe801c83b307540f941cd84ba33e20d7c69d08bd067e1ca826a823f09bc57687e08207130c7b2402b8a8a00aa04bc39b165d00ae41e8683073604fc1b78f7d0afa13a40158103012e10f40bf4103907a1a0c1b7839b0206120c7e483f90efd040e17b883c8187030c5ad40eb81d606bc0d68da681d7001c0d58d5c8187353c0d881ab1a6d02fe1dd83c48177057c0be40b58aba133a04dc6b90b0d01c638282888067151c2c6401180a60804036843d00e2052414a872b02e210dc00882a9017e030c57388710b7e17742f985d30bb20c8c0d1822d026e0d5c04d803301160a4c43e8745001a11941e68279016a02ec27a8749082902ee05d8ed7056e3ae205dc2ab05623b2a05ac0c3016a03ac05d8ed305563b22075d04b0f6a12ca019c0530402427414a8171086e00441548ae710e217742e985d90be608b4096813700e205241ab80eb0e56026c0d1827d064616fc06180bf087a00cc081811f1e0a3bec6c586e30175047e08f81090bf61cf438a8ef11b061bdc3e7411f9c8638ec3788d4c8207030c05f82b70206047c70f819589ea1d0208fc1090bf61cf438a86f71ade1f3c76241039c4a17ec38e879d01763b22075cf910c1240e205dc27b1ff23bca04dc3230b7e030c05f909d013640e430480bb056e03aa05dce4b1e1e02ec78140eb9d9a388c76380bb82121cf204dc001056e317a019c0710292) (q (ReplayFast.packedGroup 6 0x2d4018801f04b23eec830822a816b02ec2d7843f016a3eec11dc23b1d0102d605d843f04b216bc1af8143068210fc05d85af0d1a3eec11f874304e615242c785a50d6602d43044341817610fc12c83050b5e0d7c19183630ede40040a1823f0736152442d858f0d7a24347dd8019025a025c16087331072056c42b848b04f2038c251856b00562b1435984530b8e1b441d389ff0246083434685af06461d0c1159097016a08144a787d70d1e148c5a083410fc61f842fd881b1ec21b3c2aa8e0e8a472af4589877d154d143e72f883088af196c30143f787ee120221fc0bb06be0d4435085f70d420d7c46380bb08a609647dd85af047e1a841af839b003220dc3c8822b040a20e40ad802b02461a344cf89db156a3a145628ae3087e15a454e82550b622c0221fc627115e2c045a988c50fc20fa47b08a3f09010d4611f850f06a10f9635f82a2817709642d780bb011a007c017808b109221e4831821507ca0fbc41580c31fba051a1f2c25911da02ea081d031030502ee05d871704b2040c48d80bb12ca16bc1af890d0b8e27c41f28fdd118e215c4eb8229136a41bc3d18a070426063470943e584b2287c081c0bb121a09641af8103073a231c7ee83c5151a26b455f83a7042a05fc38b894c82ff04941b8875f20ee427c0c68af0820702ec12c835f0e2e040c09ccfdd0225040e09c85f702722b844868fdd021a215c35e86c10ad60f2c1e28547158a0b6c1d383bb0916038c251852315ea040c2ca8b410fc2205c4748d9b0d9d040e545894b15ae2bbc174810282732b844868a8d135a279c4a68fdd157e04941b887630dba221c2e3889a8177096450786a104b20d7c0bf89bf1506231c48682e1087e04e457082cb13b62ad44cf8a7d00e22c0430e82430a46110c22b8ae319ce234c54e88871a7e1f843f485251ec2048c2a980bb196d04e6463813882ff1a8412c835f118e24344a18ae114fa05fc55a812507ca164c655417f82fe29f45708acf0d2632ac1748a1509862b8a48bc94b024a2af242acabb024a2522264cf1509911a8612c8b0284cf04944c14263938a049448b42618a9a3dea12cc6a110a9073612c8261039a33da12cc26304b2099c67e4add85fe3aea35fc6bf07952a0e1cf80be91b7303c54c40a3873e028a34ec59317ed13b622b85228273243427681388a1f057c0f8869d0492143a420c61d115d10a63c48274884b1ab4541442181160a8a16ac0111f9d050e16786030d4a025c1dd85490b8e0e841e58c3d025a04fc09d8faf05e61a341b385a50b1e15f421086b310ae050c2558425002217b20bfc15f0a6617a416a884108520bf4256801d0a8205fa16ac2d50d66236a565c43d0305037606e80df0ca5207e40f82f8954b10cc2f6481f873e04dc1b78321014628dc40f4a6f9fa20f12212c603084a1102505c88d00b904d63388a0a814704d4051488d80722fa23c0c39515491c6619b87810481190e356862f0abe22347a0866f0cd613aa1decb59073a157c12a892b0cde19ac32184eb125a0ef45e444eb9e621c6453784ea95831b9c0d94ab18c6224aa523c2f5071e291c838803703412a965ec8a9b85ea22b23d0c2e90f4127664ec82a495330fb426d4a8584260a32541c5a30c1129d610b80951acd29ce43e8915088125a64b4885a85f334b417c45cd8b2617323c9c3610f2529a612f8a688f8f0f443e3476d93721db2534c48f189d294e5a28c7904ca3092523c0b30e32116a514c68b145126be06689ae8c8b188c79790710c8a003a514c6ad0c4620ca512c3691ac914b629680ac85ab1a2c26286a702be17a424182d5083e12b250ecb651789286e6d890311ac921062f485df1ac50ae634484c50a66057c20182b91081276602b88a0803b1314299801c857319fc33c82b893a710f42a843558e660b8a089c3690225055e1b4815683973d7c7f441398aca0e7c1b48139038a072c0f18354911715841cf888a8a5b15742c5858f0a5a151a4e7cfdd1605272626285330d4e057c69449bf873e3fa24dec3691f9d26de30f86ad0d121d6a4d7c0cb167d1e8e21e843903061e8c8474999824a27647e94997812a12862508762932318b4153498785ea0cda4baca91012a27124b8c36f073625ae1e58969812e259e3d5885685131ab4144496395a22b945868e03153d2576530844914ed256e0c68d36929f1a343d3493f80b2029a49cc91312fe02544af427184e20312483ca9f15ca11245864901825a04ec01d46cd9fb61b3236dc6db168123e683881a08d9b43d4291469985ea0e5436645ad9e6616b217cc3a31a0e04dc1b7824105f20f2c1e281c10527016414945cd8d3208e42e68b4891cf110c2f248e586de055a128c25118a240aa470c401021523660c68e1a91ab09cc13c48d3956a0fb454e48cd993a136a44dc89b1551228e4518b0c9197271454880951269230e6a08d95000d22c62db8ac10b262c4a3bec593114d09c63be805704e122be12185728b97164c2e548ad9e92329415d48a787da2ee464547df9b261f7a451ca8104de277a2e4c5930b921b642d947e5957a1f9453247fd8b521ff2450cca9053d227e437826f114d0a1635682848ffb11643fe489b87da2afa44cc52d1445225e1378928910711642f2487f8346087a42dc36f07950ef60f683bc909b073c0e8837d205a0eaa425c5770aea) (ReplayFast.packedGroup 6 0x182a147c59500b6295c17686950e3e12fc575421b9fba2bf2048cafd0122016c52b821b14320b9c0558b0915d23f74121828e852b06347d1424388ca2aec42a8c33061e1fa43b282238b6e1bfc284421b80b625c41cd82f5038f0dbc5ec8f490ee2044480d810c8123024450c8afd025b171c17c409195fa171c57e89ef0122071c56a821b15762c24551805b14ae278c2928c1f0f8a1c1c09641c7860a02445848ae913c62bf40e382430ec61b744588aa313c60244584830515d213bc57e81c704362aec12182230ac20e7c12a8b148487016c0968a5684471d8c3b286dd0dfe16dc32f8a990142135a10dc53f15f9071e1f48625186502464f181c715fa26dc58989e30ac20e7c3ba8091150e1abc5bf8b14838f016c52b8761025b32544d3405b921a2a1c02d845314320da41cf801f11fe127c54183cb074e0b2c58a82df093a0b844f189a70422088c58e8b13030a187412184ed11162bf202dcb15121a2a1c4a4805b154604b450c82e904360a543af90770eca1b9c1bd81c6843724344a4812d1432016c10d801f024621541b48afd0a5a150c2648d52852b086c4f1890d150e04b450c82e9003e33244d3421b873a2c5416f8fe8838f0b4c16c412d962a04b41b288c6825b278c58a8afd038e0e8202dc05b025a097457e412d943204b4584805b02ae1ff4575890d150e007c83f875f1ec2016c3108949031a2c7410d856f08861b2c2ab421b803e24345438949031a2c741d3907f0ebe3d8438382e900b618842c8868106d233ac7548ad50d9a21ec2618e310aaa13ec31b4157842a269a096c05b0d5a2434543801f11fe1a242ce812d1432055c14a8ad51aea0c6408587fd04350c6600f83e908122aec42a872315d50a56200894902160834575907f031a130c3af8f6111ce1562096c62100323eec2fe812c82af016c4a489a7003e243454389e3143237843af8f6104221ff42ce862111fe17942218aeb031a0c642ac8abb0976130c2b1829512e62b5448e865080b7269c4868a871626055c4f1805b06fa28641bf801f0c1a2c542ca83a18bfa2c220abc05b02ae2c521bfcb1307be0dfc0ab89e286ff2434543801f04de0dfc83f875f0d921c921bfc211134d0df61b2839b078a016e58a83bb162625244868a87003e189c1be89e304de016c32e83bf15d63f5446c405b974a378c252805b0abe2bf21bec3a712922434543801f073a070c106837b163a28643468365215a09ac57e437b831a2baa16cc1b3012a24b44f141c79292071c147c5c71545071e4d382130736119404a8fdd10b60b2c1478d5b074102ae2fe8b1481230ba4137903b06fe06141d3803d101a15841cf81c50246071c048835f059602ac16f89a713c608441be40ab807a20342b0839f038a05c409181c701fa024416c835f059615444f180ab06f62c2410b837d89420c421bdccc701762a1c1be837b089515462b0839f038e029430186890ece31c403d88e311710b1e2ec82c715cd148e84485ea8a1f248c0928a3289d70d8450141218cfe1a0409040c98916022c064426384c626d224dc49b20291376570846e893711bc8098ae1136911be4d1901313bd10562ce840b1106126427543d987521372111c21120b9086e111821b0075017608783d900b907360e688d687df0dbc3c043a1944230cc2dc43638bfa29721a0c4bd14290c66092818d06e2298c49241198806046216ac21312dd064e10b819281771a2405d42b3891a119c39d4261a0023fbc27e849b20e6301a12cc04500f241540778e54843f0acc799419b897a229a0bfcca5193d051e20a84e8817718ac78b40b58956066a00fc01f05e60d7c19b83410a9202d416a821e816b0d0405d80d501a21d1a046c89f1209007e05d808d003e17bc2f8890a803f007c2fe808c803f02ec0468cb50d422e1c1f78fdd003d023605d80b504c223da00fc02f003e051c06a80d30ca6022c046887911820f7c62a882a828703444e440bb828602ec1af8350828705fc2fb817f0be602ec1af817f0bf202d457c85f90736050c237417f8176114c0bf85fd017609841b183a1063205fc1af8259160611be04b83cb07720d52096c225025a174c10e800f0a1e0ee43ab43a19f7602ea1b1c0bb06be0bcc4c6425987420884407417f817602d41af823f07360064130812d04b2171c1e580970a920b042c783bb07661b4435e873310ae038c24584a304f2180c167894515022b9448388a3031a3882089c43f06c622ea05dc35f022602ec23785490b1a129c2a8839d07960b742e3871714e60f1448683a7118e3f745c38523041a287c4a68a8d02fe2afa2a8c0bb06be044c4638b87016a2c3a075c0eb1c0e03ac59d8d968a4718b415240bb82260d7c463874b017511be1ce83c507960eec2be443f8c5a168410d855086c719fc4f48414817702ec1af88c70225089e2f4841f0a81072e3538adc82270d0438b83630be60d8c1af81cb0d4e089c08941cb86c617f41a0835f087e1524081846f03960b8c1dc863f0789072e2a481ca88df03341aa90e2887f0d042378362827314e44f7813886c70d0411480b506be2e1c50989df1346084438b85c70a9207fc4a28103153e2a0404a885720de256c57241038ee6040a1a0c3410bfa096215cc59d001d089e15c8533044d0d061308b0284b3098405a8af881772bdc05ac0bb0b5e))))) (q (q (q (ReplayFast.packedGroup 6 0xfe421e842f19fe3a6c0638d69194e0a0a063c5eb0de61b4c07e84f11d46394c1a584691f8a3a72060c4c5194e15140608e9b0fe213bc7508e9f09a2000c1418d69018e3a6421e8cff01fb23bc072c6690a4d031e2fa804908da10a2060c7f11d3e13440018437085e33fc74c84b5008a415429082830dd63a74235863b07a20fca051d06314150176076874f0131014623683488007028c6b480fb19fe03f474a80031d46394c74f80e51d2207542488bdd0c2100a633287fa800b11b43a787ba8007151c74f84ef00063a640148cff20aa1ba47f790010bea3a6c28980051bb100a60018e9909de00a407280cb01fe03ec02e8e951ad2394c74d85050a263a846ec81d1023636f402880c10df21bec80e87130cca145c293834d1c2e13440d4885111e1030674f87cf05023a4202ec0031d3203ec6b480491d3e11b427785f50f2a1bdc15240039d3e000c2478055885e3a6a001ce9f00063a8421d8cff00ba394a001c0030182149401486770d06031c02a816d0a3e0f5424c84ad1f3905b672980fb1ad2015427780291d3e031c1a385131d3605946de81b1008e20ec74e83d709323e72060c00309de00a474f8cff1ca603046ec83470a263a6c477866502da073c70b83871f3905b607281f48183394c07281d114f2001672981d109de039439480051ea9000e7298e97000633fc07f83c88007074c0018d6901ca01ce01f8f548007039407d80fd19fe3a5472981d31eaa000c026405d8a0a05b474d40299d3e00a40518d6901823a640f7805d186a30dc249848f091a3a9474d8e9d0a16144423a8b2280bb01cc67f8e9f198607bc27780c11d32394c0398cff00523a7c0638c35186e01040218dbd1cee070c74d834f1bb21454286805c809b01940e987b9009907be2a38028838707ec060c07319fe394c12c86ef0de6199436981c301821fea0abc48d1d39028e729807319fe00fc0148e9f15561bac37b80a31d32090c0f740a380e633fc01f8aab0dd61bdc74f80cb08da1eec433815680e7032c07d8d691ca601cc0d481b1035a028c6de407381f635a474f80731d3211b472980e50f761bec37e86650da612c4060895080e701cc2188e9a80e703ec6b480731d4200a474f828f1d32090c74f848f1ca603ec6b480731d420d2c3da87b320961bdc4338dbd054a002420982b789ea05946ec42a581f635a40f78e52851f394c07d8d691d3e11b41a587b520961e347d28f831bb205946de4073805210cc74d80731ad20a3c74c8e9f091e11b4072854709de12c479485f4851f10ec01484331d3601cc6b48cff1d3e123c07285230f6a062474c84b104871194234821ba00e3a720f7c0e50196219c0ab80988313123c23684b082db13bc283834f1bb101ce219807308723a62039c0fb19fe3a6c072804500f21bcc3698e9f091e0622014cea300e63a6c0b68d691ca6020c0358e9f092203940ea81ef005241443d88523096233fc23681fd887a3a620f7c21b1d3e124407280cf0a461ed4258846508d211b474e8b9f1d3105b6751816d1d3e12440c4416d9ca603ec67f8e9f01ca07f40f7407382da01cc6b481fd81fa07f2039cea302da01cc10dccff01fe07f610d8e9480e701cc74e8e9f092203942f58a7f0de501ce74f849103fa1ed4844821b1d2a03f407f80731ad1086e1558e9083fb3a7c07284b108ce07ee2178e9882db3a7c751849102da35a407d81c319fe394c74f80e503df01943da87b1211200a4001807883873a7c0c4c0e5096d05b672980831d3e3a8c248818902da00a20c4ce9f01ca1ba43d884b108da3a642188ff119fd05b6032808119fd055e0558dbc823706c47e58e1481e305b46ec40ab835206b4051c2bb1c2d027e4358e1680e717ac67f404d8e5a03c40fa4027a0b241fa006c957143d000633c840b0d6a1ab435780730c5a09f400082a514d607ec026843d00f62f942258027085606240ab83a7108607bc0fe832b105a0eac30382b700ce0eb2000c6b30c5a16ec244809f00e627fc05186b50c5a0f1c35985bb08fe27fc08d800d015600020abc84d0839046e35682c915b502ae35686b30b7611fc7a789ff0cf219c4318865d0bda17fc1ef40a38d6601cc35a80a313fe0f1c0f6858b19e5028e2dd86b30c5a1222039c0730b76218a039c073074a18b451b86470222028c2e98a0480e7023c03940919cbe1d2202dc091162a24ac58a821b0c822c4c067809102362a1c0558a1902ae016c52b862905be0b9c357839d03861d241068cb110aa0c3c3b18f39161202ec57e421b81222c5410d86310156286402d8a570d2a0e9c16f839d1bc60a8410688c706be320c3af88170d9e15ac42b8afc843702444968b14815702440558629162902ae055809104362394301421b81221a3408d8a87128e2c5416f865d0486086c320876c84873ad4048421b8122046c54382f5071e2c5416f83b70cba1a344a38ba5112a2bf208dcb150bfa046a0abc71715f9046e58a8afd0122055c10d86ad07c20b7c3118b0900b6046c1de824b1432269c619835f0685055e048821b00b6090c55d8afd162a0ef40ab88c706de2862121c091043628a457e415780b6295c5518b0909a20bb40ab824284370b4c10d8abb16262c241478775103a016c52b83a90d2a39847d186070d9e153c57542d384362aec5848b1301222c5414787f31562) (ReplayFast.packedGroup 6 0x12c05b8dd90266394a05bc0e91d46039c6b48f851bca039c6b480e91d463e1472981bb03c6045c2518ba31d32000c0478e9f1d42013c05b846508f203c44aa85b5091609e2078c0051b7a135402583cd07ba0fcc74d80ed8f1a1ed41a540b781ce35a40278ea101d23a8c729811709462e8c74c80051b7a13540f3808f1b223f14290912f079a3a6c1c080b709de1cfa074ce9f01d2394c07b81d503e60c9c39a40e981ce35a474f809f1d4212440028dbd035221f423284751d32135407484b10f6a1c4c29540e99d3e03dc72940e7800a36f400b8e5281cb00146de80178362005a055c4a707ba25dc30280051b7a160c02681e703da1cb470b8e531d2e06ac0988e90813f00146de8cff00823a7c2488cc2808f148474d4017808e10f400b40518696394a023ccff1ca63a7c05580179d3e3a643dd86f90e1e200467f80051b7a011c04f8ea1002e134c028812901321eec37c878d20961bd4236808300d60f3c2fa827b07ea185c34b820f05d62852028c0051b7a041407840178f761be438780ed008e014400b812a813f1eec37c870f01da13543c5801700a10176247805c813310d474d405d88da017203cc5e31a0a1e2a039c4f109fa03c4750404d800a36f40f581e71bb2394c70b81ab0699011682a90e1056500260c180058006001402680e500123a640228e9b00f237640878e9f02da288c0b28cff00e602646b48491091a022c65e90951d463a7428983dd06ce1f7a03cc0791c2e075c72980091d320394026800500063a7c0b680f7013e35a402481ad0fb9027e1fe828280f301e4072858d000901e602681e70575011600480e51d42013400280e709a215742728115008a376427a8ffb0f9240041308517013e3a8a022c0e70012134474c804d00062e447298e1702ca33fc02280ef00f21bac377863b0cca09d427b84650235039e0268005000630dc07480e71ad232f40798dd9021e0e4484a40f3809a00140728ea100123a6427a8e9f03de385c088886b10ad03a6001804d050635a4073ce9f01ca3a840048e99009a123c0b680ed013212c467f87b502ca412c7d28dd880130394002814d085e3a6c0048e9d08e61632004c04d0006053423d8d6901ca3a8424a83d3001233fc0b28dd909ea394c20980e90489002624a804d0006053423d8d690bd61bcc3698e9f01e603f400484b080e717ac37986d30dde1994073804d09621244751886b00e6385a0a6c0e50b1e001207ec04d1d3e000c14180f3018103962a48004813301340b6905521c21cea026c1a9009a35a40db8e531c2e073c0728e991d3e03dc0f987312112415404c8cfe81cb00142b080e519fe05cc2c740e5809a35a472981b71c2e073c00281a91d3e03dc0f98731211206fc0018c35186e404473b829b03790306232847502ae12c2026c1a9009a3a6404c8cff1ca63a7c055c0e70bd605343778ea30cca076204cc00502e627ba026c04d01d2394a039c4f71ca501360398dd9035203f4024804d01c901ce02481a901fa026437d8665069a394a026c5eb01ce1ffa004c4691ad100160028e9902d23a8474f8e5301ee002421881651d36376427a848f03a208cc7f790010826005c0a740099d3e394c0398ea3000a3a640b48cff018200246b4814d030207ac055400981ee000c045828308ca11d474e8089091a12c43da87b3211244145559011001239dc22889ff10c23a54245804d1d2d030667f8e9f1ca603dc0398ea3000a3a640b481a9029a35a40db8e17039e254433286ef202239dc0608180829b03dc01f85eb0dd61bdc04c8a8f08ca086a060c1a919fe01cc75180051d323a7c0608003186a30dc0db81bf0536385c0e789510e6a19943698f371e8a3a6c477834b0b7613bc232885d043e04dc149871480e7001474c81691d423a7c03981a9029a37640b28cff1ca6054c278805482a73e2433288ef00a9053674f81691d42001474c8153029a33fa0a9c07303523a7c0028e9908623a6c0e18e5280e701cc729414d80aa03cc0ef8f3f04c23122039c169000a3a640398075887a0602039c1d51d3e03dc24880051d32000c0b28cff005212c4232891500e635a2014c1d500521eda002c1691d423a7c03a8ea30922394c0028dd902ca33fc82a83250de606a4369816d0e7500160ea80f7092213cc0028e1702121b543cf871d03521b4c0b684b0800b0444002816d034212c40f287b50d563a5c80e83af02a500160d481b7000a35a203ace5307d205a403a8dd903d6059422084a71e8501d603a8e9f01ee053203ace9f00ea33fc0b48ea10e62412c7d284371d3501d60a4816900ea06020b4c16908663a6a0b4c43902d237647298e9f02e633fc1a784fd1d46123c07b853b00063a640229055079e227437486eb0de6422480086d3031235a40fd8e17036e06e40cb8cbd03220a0a0fdc34f09f213fc0e8806501ee021408485fb0c320bbc2cc903d100e1dac412833083df195c2fa41c381ee0984396834c82db000c232846d02370a0c6b440fd88da3a7a072c16519fd031e0ea87fa818315147508e9f0182031c74c80fd1d36110415b80e481fb10dc67f90550de61b4c1598e9d1fb614842eb84651d4a124c39d40e58a8a031c74c8ea11d3e134407e8e9b086e33fc82a80e50ddd03f60638e990a8a3a8474f84d120b5031e2a28ea11d3e134400183ff09be)) (q (ReplayFast.packedGroup 6 0x6c20dbc9ef08be19dc091898d0d3e3dec487818302fa3d9c533855f10fa10f459484d5118500ce0cb8191035e3dec0778601006503be11c80ee836308e47b3855f03b621f42818784832f065c09286010246063c4a0419788be19dc091898d021d06463008f7b0322065c0d88125124106c60d886011ef628c20d8c45f0cea048c7bd847d0357180452541979ef6117c33b8123131a18044f541918246063e1cf845f0cee1a7c7bd8f5d079605f41608a6703d230a20c4c75f1ec2258a0b9c48b078d05b6354809705820d520b4c369118d055e10889ca82a717f458b40d781ae0784132825f1b5904ae11c812a829f01843d340918b3a3cbc15c90c70121053600f8a3c82670b9c1ad41318b261e4c10a8b6882570944001412980662672089c40302250476834884082371a2c419400b86de002a02ec369046d0126024805c806726b47b48845122226b414c8375170e11c42a5845d131225b433b8673134a3f744c084bd1ece1b042af8b37078a25f44c98033074e0b042b6863505c625e432289a90b821d1208acbed1499043e5068601141d041e174821720fe1d8c3af86e120ee214c3648e5681fb007c1b08a5c81e7049402340f194f6180453e40ef86c2000c62e8503079103b61888371003e28aa074c4550db22d42055c01f135602ac21640e592ea025482b40c5929624ec2248932818315243ef40b78e7e1972055c36114b502a628789ec81331b041c4838d0606406a045c95d151501e61db8bbc80af015c02c80c480e71a241b9406f89363042035cb790142309202ac6bb078d013e00f804f14a2007c1b1404f803e27b402789bb003e1cac52e404f803e297400f896f009e248c00f82d506be29342a485f700b62d243f587050b8e163c59b806f145d013e00f827d0b5e1a341af8137064221a41d182730cfa1c6c526404d873e0a8a025c01f06be17146d283c2808f2ad43008ab2808b258410989b0806f257c4d5897b0936249c4b2402f873a2642014ca0f133e0d8452640178b1e2c0a005c037005e00d42678901131900261ce818e8007000c72940058956378a001c00b1d3e03dc0048e9d092e00146de80031d36005c74c804b07a2119c02284b119fe1ed421a878d1efe3a8200bc055000703946b4800b1d3e03dc0ea80091d3a000c1e980171d3210e475084f103ee1e6482586650f6a013c4a8401780123a741e9800b1d3e03dc24b8467008a12c467f87b5002e412c0fb401780e6002e0048e9d0016123474f400b80523a5c0e980091d3a02240028dbd001633fc02080ef056a01e2005c0291d2e011c00582b50115002e00b8ea100123a740028dbd00ce002c0358dd91d363a7c2188e9909aa119c026408b80523a5c0e980091d3a02247e1407980ca3ed4555404f8352030448a404d80123a741e880051b7a012c1f9878f065e04ac0d481ab1722385a023c0f71d3d00a60028dbd1d3e00a467f8041198500a60728d69002e3a8474f80f71d46002474e80051b7a00a474d843d1d32119c07684671f0500a6001808b09163a940048e9d1d221f1c03c40179d4610cc74d80091d3a00146de85490af213bc2838f8d009a3762004c0051b7a394c00480171ad100260238e9f1ca602647518491009e3a6c07b8465001212c421a802919fd02660278e9b1ca63a7c07b80090a0a02aa027ce530152385c0e78085009e02640238e9f08ca023c00180b70552038c0f682b51d2d02de247806b01ee3faa054c04708f211dc61a8c371b9a0264001808f009e079c07182a91d3e123c72980f71f0a37640e886390025013e0238e9f009e3a642478e5301ee119475184b10f6a00a482580b719fd02660238e9f091e394c07b8465000a36f42518ea3013207540f984b1035206ac3d88e1704c22e446ec40479ca600146de80031d3e03dc02380df09463a8c04c81d503e606a40d580a91c2e039e01081a0808f3a7c729804f1d3200240028dbd01ce011c27785050a0e3a6c6ec848f0fda013679e8e14808f011c0738009186a013467f887d1b220e9407485851936238a074c04d19fe21f40d48e9f091e01ac0738e5301ee00146de81971c2e041c2bd81ed1d2e1e94748404d9d3e013c74c90550dde19940738e5301ee01342c140e79ca63a7c07b8ea303aa07d404cc04f1d320024398908920aa33fc04c804f1d321cc4844905519fe412c75180b780e617d204fc87d0c963642028c48f180e13f438e879d0fd9013e21c800980a20024027807988623a62027c0f101ce35a4028804f016e385c75080051b7a000c05484751d32135429580051b7a041c3e5870d01e61e2a004c0e71ad2014402780091d463a840028dbd00063a6c27880790152119423a8e9f1d3217d43c48f8280f300247518ea11d3601440028dbd016e385c08381a900f207f2028c009013e3a8a004c00901d2039c6b484751d323a7c2328ea1000a36f421b8e9b1f061e343da805081e706ac72940e9894603a4012845a81d303a474c80e71ad2000c05480f18352394c0028dbd1d4202dc70b8107039e0c4c74f40e981ce35a40018c35162211cc7ec8915074a326a05bc0e71ad2023c002800301d23a8c25181e701c602dc0d4886b1faa00d40108037023a2f6405480a712aa3cc423c839709160b0442f8714816f3a7c75080e71ad203a475184a317463a640028dbd09aa) (q (ReplayFast.packedGroup 6 0x15841cf80890106021c01e82cb025e21dc346802b108e22fc07d886d027a240c4db828511ea22cc10983ed0f5e0a2a09ec847027a050e47a85fd121104f604180870426183c4c2828a825f03ec077880d06be00f416580850112020c043886d108e0844143814b0e9a198c7b088dd158e156a07dc92d121103be47580d38a9a00ca068c3e90112020c04388ab11ea31b420488b2817312fc46d40a39f7608fc43f408f86ca0d42030c3b90c2900ee04780d301aa37e200ec52f0fe201cc1ce84c51eea00ec312884f0f363f1c35e80a3017203442108061003a10fc3ed86bd073a03bc2c089af18c103be1ce82a7135e0a0a030c6bd073a107c07d888d054e018453940d18a5e00ec312803305be2c0a05cc52111c611040b28c62814700ec3f880a3017217f42628fc7073a213c35e82df0e29028e01c80a2817300ec1ce84c50906213c7e380d10d7a3dd43f8801d017217cc04840b9807613147e3888d017103460188cb5035502e601d813c8147188c2d5819a80f7188c1168205033500ee297803b006601ec2ae80a280f70e74039803b00f602e45a185770aea1ce205cc03b0a5e00cc051c92d160501ee07783c480773dd429787f100e610bc28d803b014614bc217803b017204fc201839d00f612cc019890a80f704bc271852f07f2100c26284831eea01ec3f88073073a150424c86d7114203444cd85bd08ae1afa068cbd50a06082a05cc4c509063dd43f8839d01a2291201dc52f085e146c1fc8403098a120c7ba87f100e60e7421e814302c22d74522857f017203540708cb9007505860a1852f085e146c20184c509063dd4039816101c23f742bf4161827e1f6c11641438a5e10bc28d83f91eea1fc4039839d098a318c28c86770286059c2038f9d144e24541f2414382b20fe420184c509063dd43f88073073a29140a18f9d144e245401585808287338401dc197007502e67a3891500560efc2c040a39f3a289c48a829c80f714bc3f88073073a131435886b30172213c27383f91eea1dec45086ad08c201ec357883f0402289c5f284310a3501ce4a985e9094e14cc0af81af00e6028c0b086a7098a1a2c0f8841f0b5a1acc0a18a38835f17a4217813d8fe214cc7ba839d098a2684272813d01a31af4450407380e6028c0d788c90b42131435385e1080614bc45d81671a5203441134073814606bc46485a1098a01ca0d7c6b320cd050e2c78c428147028c0d7862505fa17840a1822681473dd40d782ff05e619f4353839d098a1a2c29983b10f36139405186bd13b106be1798139080a0bf417f81430c7a00ea0d5c6bd045a131a0b0c16105fa0bfc0d581af011e00ec1ee85e8835f058431186810add06ae09e85e9085e17a421989a0833715cc327856e82c3066c35688c90b3a16ac31186a7073a1314345879b02c2101479284c70511066e353819b0d5a232409785a90b3a16ac31186ad073a131434580a3098e15020cdc39d0eb1058629d84cd02c22d7c0cd83b9006a093c1b481ca83370bfc675407380e626ca07dc59f07cd018604e80fb0ad214bc220405380c2014c2204197840623e47a9419198ba0a7a0c7ca1d1a9100ce1ba803282af322c32f8a9881e708541f6830d0ec61d9436e822280f31d5403c404581e601144fe40f3842a055a077ccdf066900ce30080ef031e065c22f8677006620d43c04033806603bc506403381e6164c0c880ef00663f740d889f7033627ca0cbc0ef1ef6065c1b58a0d0b1a3d9c0ed87ab166d065e0778197031f063c2ff8a10831f063c2ff8af6832f03bc0cb802b1fba043a0cbc0f30b2606440778033032e27dc08784bd0362229c4f9419781e6083422f81910d1e3dec0c78a4b156603c425e82ed14290646077869f14022b340c7c39b08be19dc18e8f7b0b1a0f141e58f6703da289c0dc8f4881df03cc0d78f7b0c0203bc3008f7b12da1a7c3008f7b1476064451884bd01e600cc0c783930f420d140db418f8c023dec447869f147603cc22f86730cee06bc0cb818f0b1a0f141e580ff0ad61eac16083fd05c628b4520864514b2165c3198e7c832f3dec0d541918c020644079803308be19d47bd89d109ca1b0409483c5074e1a3c525823906c204ca0c8c60103223dec0cb81b78bfe293a0cbc0f3035e3dec077c0ef025106460cb8f7b0c02064452541978c02065c1b08128832f0b9c079859307d200cc185418f8d3e3dec0c741918d3e3dec2c6843d0fbd063e060858c81e703cc0d7860115f503ce7ee81af01e6180455c40f393de03cc22f81af0d3e3dec0c7839d04ee231c52a88fb154216341e283cb04d207b44d282d7087a434c43e8361094611aa0c7c60101e600cc0d7869f15a6278425e81b1154217fc5838217031d03ce0d781910c022ae401580f2832306bc34f81910c022b4a0c8c033035e12f4079836b0c0217fc1068afb160e171c550818f87da34d454c40f3835e063a019c03308be19dc091898d035e03cc0c7c601142d03ce0c881970066048c0d7818f01e50646091845f0cee1a7c7bd81908363157c7b340f381e624f2019c03308be19dc091869f1ef6065c023819182fa3d9c53386c103b63d240c8419788be19d40918acb09d106467bd8a3502f900ce0918197006606444f7845f0cee263430089188323065c01981b713de064409181af0d3e3dec0c1817d14ce) (ReplayFast.packedGroup 6 0x2fc403086bb078a24344218bab03a20c8c018868900de0b7c02585bf0bb2177c64b8c870e82065427e8c91192615242bc401780c2005c34382530bee179c581406180c61ae408686890d1a012c16f82290d0e021c0938060810f007c1b48127182101ae343868d0051018e35c810d0d0e018a00bc6b90d1219ac333868705b60afc161804b154a005a018c0310d0e0084635899e806301ac0af808700d600c4333866f06b20efc1ae408780d600c42ef866d007501be34486870d1a08a4037406b8d121a34043822900621a1c24d806b1821021e16e82d71152021c34380d901be1a1458140d9915200c433687830af901ae277866d03e214ec0b3806a810f17dc018403b8a76407a018c6870d12180c344868d05be08a401d80310d721a1c086849b00c30454602403b81b200c6018853b007500c615f86670cda307407f803104a6057c7c3835300c100ee15f89bd04a500b601d8397005a021a078c10f20fe03c209bcac90106016a004c021101100062af80010011013602682b0826b01347f540e1809a1c4200dc04d003503160268fb8817b12ac05e40c1954e270c1378a60814f3ef418f407d84ae166c115407587da085401080f30cc2198c2db8bb315310096628819080430304012802101a6287a025c0d30c050096012804b00420d7c0698603063605b458140258736002c01282f51a5a05fa012c35f004a01d400f8a270d5101d629d81e90a3610dc0c0404b80ea009400f804b12ce1aa2025c5f9009501d62fc82f5004a0edc005802100ea012c650858e80eb1524581404b80422c0a012c09701a60092024c91d02c5009601080c1143d008630081370736007c1af802104a2012c1238160804304dc010835f1669008603e86bd029a007c4fd80e11f3a00840f48803144e2ff2010c021018a19640a68137003e3e741af85fd103e27ec07088c700fa009402480a70d7a235403a8339026901d61af843900e904d609b807d0bfa207c0a3802b0ad103161af8b3700f9012609d807f02f100961cd824102761d42010c35f026e17f440f801f029a3e74463807d028e00ac0128021014e0fdc2b44021829a04dc1cd835f0bfa050c40f86d1003e038403e814700560f741eb8021188615a4631845908ee3a144428049011717dc02d40498b7e08e46f18ead1d6e3aac70c8eb31b360634024407d803e05344fd85fd026e051c1cd868d06be09540aa82df05b60b840b083c50f560384401807d0c4e44bc09b85fd0286207c0aa82e105be0d7c0a3839b0d1a095400f82db02c205341e287ab01c227ec401807d0c4e02b41d38a6f00562be40458e850a76146c2fb841100b617344ed408b8042050c1af8885119604d40458635018904d66fa83291d5d01f61cd868d0d8604d433d867d00fa2dc44448e850e8625dc667416190e20934103833682ab204c09b414d826e17f419682f5103e0e6c4564147903e0e6c00f82cf10ae1aa404b81ed0de21eaa09bc0c106be231c09b8549021d04de06081370b8e043a09bc6010bfa0304509814706be275c08787170f4604da0a3c0c10c0205167ee8a0e82870304069804e8183034c182808d06c2007c060872b1375030600f8305005209f41828361003e29742fe822914a2224c1af8fdd0a921c5c2e3810d10ae28cc4918a2f02062cdc42580c107da10f453a41378112040c114849b1acd008609b80d315ca17f4578400b8042002a09bc5af02860d841af80d3140e0e6c0a38af1026e09044c6867d030601fc40c82df0c522cdc0a24137873604dc54d80d30736007c1af896b15c5052e34186770a3e0574537414781a6152457141438286007c5204143803e1804521413d843209245d7412f8c3a09740cd412d95de252c5458ebd15ad046e16588148233099c4b240fd932a007c5218361140d03ee00f89f512fe0d84517408d811a287a077c14d09d6262a068c3b7033a3932046c0fd135901de03b811901a226e4243886f105632d446f88b5011a35c2068c13f0806034410e82250a8a051a068c40d02a903265a480b19bfe016a04ec2f51e620e5415083bf089d015e02b80ae811327d448d80951369021e20a8090810b0844094404d81de0134041c54b006501360a18085009a240c077860f0ff21fdc384808310da032404e88a5117e1abc08d40838c1e1fe43828083108d02160a18847009a240c30787f90e0a020c43686291211020e041808715090136026861d1211013607d886d01de013443b88470d5a020c043898f0aba22fc04e8753051a242410985fd11e90136026882901f621b40428083010e0c1405880890726229445b87770ef209b436f86e7115624c447a88bf01a21f44085408981f621b409686ad009a20a407780850112020c361855d11ba1c9c45f412d8106021c346868b0d1221dc45f88f5013a1d4c45540fb809a03bc51488bf013a1de406488a50c8622cc41480850112020c46e89250fb21c0c4988877148e09c42c8859d041a23d41f6888081930e7402680850106021c1bb88b707060e1443b83a705da22441b2880f00321cf41e189ff1a75027604280890e02249446e404d825a03ec07789090c520b7c026809d1172032432e412d81de04bc481886d027a04b443b413d8286020c0438872825f211c43680ef136e23d42b0839f04262424043835704aa08a460440fb81de)))) (q (q (ReplayFast.packedGroup 6 0x1abc1bb88f313be2be403189a309ba2a7c0108c950ec61d7c3b2826d1ec21da4373800906660cc402d82350e2e251403682cd1bfe2c340638fdd156d031e04a8d991262074408481f50e621cbc396901d1fee038428b81990ae2380a062c1250ba9012e317855f009502f608f8b52816f04842e940a5842e0c42008c011029d01f6008807c813f004404f40a18022087a04dc0110849021e008828480f70044162406f8022132a035c0110eb5019e00883e280cb00443254063802209aa030c01104a90156008902e80a300442e8404b80223d02023c01111a101160088a7080870044361403f92461a6c49b403980220bea018c2f3047e3eec1b281a318fd004e06980130e2e2b8a00bc88d00f5004e069801715e205a4009401795e2275400b8a070026007c4868a770bfa2b9410b907f0ec61b74018810715dd00c62fe8ae513aa03244ca401381a62bc4009803101a600e45728ae301a624ec557812514860b9c01f89d5042e0c3c3b186dd00832884045403f81a624ec0928a43002e0e7431482df01fa3f4c3b187650dba1bfc0ab8a95077a3ce4577403b87da1dfc54c4039802600c40698a4315ca00e4572899515c628a44138aee8073034c521801713aa085c07e899519061d8c36e8b5301922bba018c01701a6281a00bc0d315c6005c16586a8802f004c57280170b8e2a5457885f700b624ac31889951fba231c557836507da03a45214017932a24ec0098ae513aa084c578801715de16540188a95033e1f9c53b4031812a2fdc1f68fdd155d005e4ca821304ba3f742fb8a95155e016c04a83ed0d39004e2fe80d315e1004601f80390a4a00ec00980170d721a2433586670d0e1adc01881710cba163c21b86030bda049c0089098807f005c009816b18e900e601d80170d6e197401d8039002e004c344866b0cce1aec34386b70d1a10dc50f8603025217b40088c250422085414f89dc8077004c018816b02ee05c401f8437087a2e24020803b177e334c6598cdd020a0142020c031002605dc0b8816b007e10dc5c4866d0cce2dc435c85890d0e2ed4567403b802605dc01d403f807e0da4018403f8026020400b86bb17ae05ca01cc039006100ee0b88b92807305dc0094031802e31d2009c061002e1adc32e8013007207b4018866f059230a4336803f008e00ea01fc061002e1adc32e8013008a00e600b8054806300c400981e700c2005c35b80b68063004c0188c6b10e900c600981e700c219ac2fb86b70ade0194002803900ce005c35d86b7164e0a7c01840398d76018433585f700261adc2b78065000a079c00b8067053e012c00981e70d7619bc1c4803f007201aa01fc041007e010c5ab8b7316f100e615680170072018c4ac88ce80d700e40318c39185a0abc602804304fe3f32033c66f0d121a3462d820880cb018400b86b70cb900e60238061002e1a2435d868b0d6e19742fb82c71b461c2c14f80230072007c0188b271842303460d8ac318123044032848f05560cfc19d8ba1182a077432a813521121194207907c808f005c35d83c708661ae42c7801700c21adc32e8c45002501162f380bc802701140098067008e2eec5e18bbf08722ec482a86f30da622f45ce4047802e011c00b806712b2004c35c858719a601bc648801f00d501be66e849102ce2e4c25b90e119f5019e0228013163e2d1400b804782de31d2022c1490cce19b45b8801300c2005c35b865d0d121a1c34680450452316c163827d008e03bc033806f0d0e1a24568868d14061a2c556820d002e30fc49b8125067a2c6c5c18b7d07e20af2037c68711723a12033c687002e2d1c63e8c4b04be262a023c01700c21adc32e868d0d1201144468087045209f416380130d0e1a2c0338cd7168e31f46628c4b055a123c12f8a690eba170c023841b1305019e03381df09fa01ba043c4a90f5901be00b8cbf18de2cf4620806f09220ab412f80c4808b018400b86b70cba1a2435d86870d1a011404380631e5a0a7c24d8c2709fa306a043c687002e1a2435b86bb0d1a021c613829f0935021e343856d1329011e344868713450116343898b002e018403380130d6e197435d80631e5a0a7c0238439008a2c9c6108c27181a302460d8c1912b2077c2488655209617d2022c6890d1a0112023c01714a5004e03080170d6e197435c86670d0e19b42928587008e052428e85f7133e049c01080871822309c606806303be13cc385833b1e5a39e4610849101f2004c60d40878a4a199c33680470292147435c85870d0e018400b899f004217dc3468a0f0d122be435b865d111a43d4220903f07d204dc0508593047901be00b8086808f005c0378047010f256407c8b3080df1ae4292858700c2005c35b865d0d121a345dd8cd7010e2e3c05084ef09e232fc2fb84a902a2049c4468c20808f14940378b47008e2c7c04d80871635026e05084d509e22ce42178b3c810f005c0b38c7480df018403787370f6a1edc844866520aa3e5c80885eb19f6008404380c716ea059c5ce40878d121a2c3468c8518222d843d18229111a029484b406f9786005c2fb8c75002e31f435b816706d22e5438580411042312a023c68b0136011a031c06300de2c9c12f8c0480df09941184063802e2cc4606825b1861018635c8687021a2c0a025cc0d00631a24343868d0935005e00b801f06d2) (q (ReplayFast.packedGroup 6 0xc402d87630dc2025a041c85700b6020c018859701aa180c08980010ad615d400981c907be297c554409794922aa2041c6030c5a167442b84a30add020631680910c9101fe01f894c80930c443b28ac1007f279c04a8aa8805f270404a8a60801b043438b8fdd0246025c04180b7015200fc46080ad0a9201240bd808110ae00bc1c985c7018a24d454886bd013212ac05083c7059601fc002800c81430efc32e800c805f215c0918549009205ec2e3871710fa03147ee8097010602dc01f893513f2260c0108a65002641bc0c680a1165a2c741df820d021200bc083404990ae3f74041803f0162043438b80ad016e2db4062816b0246025c0418fdd007e24d408480cf01d2012406140c5815a171c2a48fdd010600fc4c180210e2e24d4091817d030621f45b78117104502de2e385491fba020c01f898300421c5c49a812306d224340be818310f621f46a940ad9fba020c01f80cb0e2e24d409180970b8e046408480c5015a030c0d38abe8163001455f407f93f2260c4e28109132e325201fc0b1007e0edc0628e4c807f1c5c08c80831fba047c058890d00fe246c13185c71266043c0548c95021a004c25f86bd0ebe3d84173882b10ae15ac408853d088600c405b80990aea12ac01f8bc108c502de38b8083023201fc0678791129901fe0418fdd0e2e047c05885c70232098c09280e510f203e403f81eb01d6043407e8081013101fe38b8119023e020c7ee80b1024a03e443c82630b8e039406783930a92048c0bd808100fe043424280fd0132079c3c380b70936030a04cc09901c503f62a48485010612ac49785c701060b2c66685fd020217dc004849b0d3a016a04cc3b5013103e604180fc81d7047c04181191fba1c5c05880cf121a0e4c087812303d60434074816314ce00d448e882f107903a60f58549024613bc289815920362ca45e380eb179a14a433488ee819f171c2a4871702461dcc056886502f6215c06580cf206a1102062c1e710ad02c638b8fdd023e020c08c85490b8e043c01080b1018a020c7ee871706d202a409289f1075203f42b586350025031638b812302fa040c43d8b6e81633f7438b8083023e043c01085c70a920464131891b126624a410880e90ebe3d84058813906d224dc4a68103097a17f442b82290ad63a2c0098d6508d2154a058c717010604647ee811f021e02a4131891b125203a43af90770ed2398407c894d0162031208fc123012d046604181230232037404bc019065a1524354809706de289c0f4817c823714f40184119810600147ee871712ad043e08c8912821327e44e282111305041e004821501ba126a082c0a516ca064a080c5fd00123f744eb40ff801226d4064896481fb03744da891b179227d450f85fd0012162c2c680130aba14944fc89d7182e1f0436e86df18da110c224842d0bb6016c5a4896481e3007c078402d8c3e00b207dc01f12dd03ce01080f28053007c01440f980420f62077c021199103a60108de081cb09f407240dd800a287a06cc20d1f76126a055c9f501f62d8a050ca3307522992025cb110381010617482e71455005e3f48e930b6e1f143308c66800b0014018839d00c22d6416f85fd07b60a8402c82cf002e016423b8c5b0201001649586050bee24b4002885705be14dc1b485fd001218c41ce862900b63d343f78691022a172a018cb17006201044a54031806218a416f80a11516004c1ce81a9031a2c0432e85f701ba2e947ea8749060e012a050c041160203e421680310d5e012c55380a1135603a40a9800881431abc018839d1602111c58b40418e2e2c02018c0ef15162794018842d02a6002410b80a120fe1d8c36e8041162d02860558031873603bc07f80d902a600ac1b789ab004224147dd823f003200c435283510456059422680a081b3054c00480fd06de26ac1cd80ef13ca241402d80651692296c58087e101b2215c7b0856b025903fe4b48b0081fb054c40f40ef81de03e617a8b010726071a077c153162e1ea44d58009085a2c041c986af00c62a9c7ee80e9957a245c03a40878abe021a070c5fd0e85011e2af804681b308ec7d7409b8bfa05b2022c6ad008a026a062c2630fca37740928897122d02de05b89d280cf03140108067135903161af801f0e41002607080e900122a044a280ef156e0494009818d097e036406286cb0dc503a600488f714260e6c4d180e906de0d445288065084e14ec1b7839b012e146c53740e9942603a4528801902460d943fa8ad10026268c0108009150200ac2298ab7128a1cf40c68e351eb215e42a387d30b8e0a0c3df8a9f1a7a23342368e3281d31fd40098a1300122a041d4802b156e18d440f894480cb0c8c010812b00b500261c9800905ea34b4456832c80132be450980e9072623dc0328b0f00120f1c425885681d30e4c357806513be03a44868a5115f22c3c03080630ac22a7c4a289a307de284c2378c9500121d8c08d83c681d3019407487a9128903a607780e914261fd41c986af156e049457c8b0f121a03640318a5103122d8a077cfdd15f103a60328d2d0d31010e313804281c31c5c57c40d98042268a063c39f00c101963578af9161e01944a280c7156e2c3c4d1890d125a0b3c0108a51074e284c34a8125026608e404540c787261abc57c8447161d00261d98a5105ce0c1434a83a70726) (ReplayFast.packedGroup 6 0x1c404a81870099002e2fe853b000a003c1cd80a30a02002c19b8719083e052a005c005001e028c28080090a76002c1cd820d0e860074341867d05ca19dc34085f7062a133c028805b00b23a0c348879100a6104421183c501c617241d385cf13b6267c6cd80bd006100761cd881f131a20dc09d81230a76007406f815d078a060428d84310822109c02d8691002600143a1820d0012009430e88d50c621722012c03112ee120455a80b9153900761cd80050146003c537401b86de0e6c00080050bfa007400d80a312d1006e000836f003a0e6c00d832312d100762fe800505ea113c13987711942043200dc305009e0e6c4b485c7000200142fe8fbb0e8608fc00c8f6b040a04bc018836f123e000c03481f910ae2cd41d380d9003a0024207801b139a29b4549826f07da3afa00dc031000217f4004800d097a236c25e80010bfa0024018859506de00142078cf5138603045308ebf1d821a4c76183f107d6123425787b500360bc417b401d8bfa0e6c00289830042007451981ff1f76006411f80e11ed6215c102812f0fca3b0c62980631522103c67a8ebf08ce3b0200ec983073617dc03240019606171c581801d004a000404d8b03003a0094000839b1216003c0478968804b00745818025000317cc0004025805a198432f89e7143e0074581800d157e26b407787650dfe136c1f48717004a042c2f980810061009663b8024805b279c50f8085143e2c0c006802d05d20b9c5468a5d19d2007c632894d030a0122016caa9157e279c50f801d16060034187875f0eca3d84373802d15b2003c0098a8d097e0a5c474894d0d8a26dc08d402d897a1a4c30d401d9606003455f8aa90012226c00e802d143e2a5c01d87e9138d00b60098009003a2aa455f8b03001a00b454c87c50e0605b44f3800d001e28245468297129900765818009001a2aa455f802d15321f043de86e11ec2004c00e80310b2a1124579853c803b2c0c3018aa9001a002455f89ad00ea287c38b894d005a2a643de8f61002600cc56c90770f821b7444d890b003a29742dc820d013a0a5454640339afa2fcc01884430b4602ca016c4bf0025007611f82f3008a04f4037401180fe00b40a0400f801e00e403f81410d7a2a22007c01d0066003c3138046801f007401985fd00120174007830500220e4c0068013007e28bc54880ab097e1d7c644808a807f00342fe8009002200fc4e2807512bd00fe00680090022085c01f82e71466005e1f68016807f002410b800d002213bc01d830f126a28cc4ba87630ebe1d9434a826d0ed21b9c634806d036a06cc16581cf01ea1f0c0c58c570f2e0cca01dc3ed061e1fa43b286ff007500ce007805d003a00be2fe80090106022a00ec05d14ba1a540088abf002612fc00782e712ae0c1400e8031011a2d8c3af861b0b2e165402d85f3001100760088abf1606004c25f839300ba2974007808715520b9c4a68abf12ae0c140468129133203cc1f4800902160a44012400f801e17dc007802f072a0bd404b86af00f2261c7a4801d01ce01f2007c02f072a1abc01989ad160625343018021001a02ec29a803f00ae001c02082d1001d01061ef8649130e0c5c6bf4033805e17f434c402f8d5e00444da891b13f20e4c50f8a0f0bfa0034031801313ea040474987c10dba1b7c636844901fe00c200ec03506023d4c65281a0802300cc2fe80110bee00ca008c02b005e00440108076802300bc019805b00220074004849b028a01041c980610107267c0988a4c80c300bc312855d001a01841f48c810061010624d8009028a010418487630dba30bc03bcfdd133d00ce44c803280e70c44187802105ce25ba019cb03005f14c4019401186da254c2f484a706d2004403b8139005e213c36080bf0afd00be2018011805e04fc008402f845e01cc114802f0106159435384c500ba41bc0d2887b0a3a0444270879a805f020c2b180730aca00bc43290310f3500be04185650aba250c041855d012200240178217141d024603989da805f020c2b1807300261b04048838b003e00bc5124091803e06341b48e1081070db40048a45024601cc00f884f07d2106402d8fdd141e04144ed40118d4e01cc26282f3148a14bc3cd86b30022029a040c59700b501fe014861f007300e4357806b160500e62fe8029810200e4040800900fe0244182890d149a020c06d88d30052063a04bc9b910f102460408d2d141d020e5818081941202042b0839900c2034448686030b46020c33b8301105e22e405a8582810702042b0839900c2180c2d180d110b222e42c187cd09561302040c02d0f5101fe01689e700fe1584016839900c21ea203fc9db005b1c5c0028b02804b0de4012400f8c06187c2ce856f001e2384048810a801f180c2ce861f136e00040168401001e3cac066893e805b180c2ce861f0ade116c0008f930c06187c2ce800f1cbe1aa2012c07f000d0006301808300020e7438b8025010200b408587d501230fec22d402d8c06004c0008717001a18b41ce808115520e74018912f07be11244ec8dc0804b180c11080dd041a0004316839d0e2e003442b8fdd00260094048802d01d90246106862d073a0b9c187802d8122025a012c56b0026180c38b839d0002020c040862d00b624340168025006244bc1ef8aa90e8a112425f8eb1130608e4519409787be))) (q (ReplayFast.packedGroup 5 0x25fc49c83ed000e21946d940158002001400185fd09360034008802907261abc0318015000e00640444015800217f40018005001608a4006801300220e4c357806300520f0405783c701ae008c37240138002003400185fd001600441c986af00c600a4002849b013e05c40038089003224e2008c0010bfa000c002800b0452126c0068011073e1584009804307fa05d45bd4013802200042b080c7073e17f40018005001608a424d800d06be004c5bd8ea7038a01ac6c88185006e196c45c803d01ae1bb402a85dd00f5004e008800b02ea27ba008c0010bfa000c002800b093600242e380110c9a017c1b4817502e2215c2208335090a17dc20884a700b60544348884b18f61722008c001000600142fe849b0452171c0068db910ae3674009906f01ee36340e781f50e6a1b4c25c84b70c2611146da85211b6d002e00085fd0002000c00580050451002e0018017141e005c0058001000a004410889da8023002c01080011826004400a839f0ace010a00ac0010022005c00580210006001455a8943215636c400a8d65003639440d68e1111fa30ac0f28e8d0d963a1a00dc00f002632dc2bc8e8c802b1dcc65e8cbb212a1a8c0e680350029004600b800b0042000c00080050022276c55a8a9d128642ac04a8a1a802300042fe8001002e2a7455a8011073e002c0108005001201d41f6812307960f1474482e10126012a00bc00b000600042fe8107002e282400c80170016000c00085fd020e0084002853907fa040c0448d64802f002c0108003000217f40838c13001a36c4004801b002e00c430e806b0c9a171c4eb805f1d11005e00b8003001600042fe81070042003400d8a03097a0014004860511b627d431380471bba39ea00dc003000217f408380198bfa0024010800d06221d8c36e8c2f0115005e0058003000217f4010800d000a00244fc89c5014a1d8c36e801716a600c200bc5fd001200144e2800d004202943b186dd0191002e00085fd133e000400280030016260c006853512ca003c4bd82e90012126c01d897f07fa267a005c00312ca000400289831316267c2fe800d0012126c00c800b0a4a0ff4009801712fd00662fe800512be1584125802900ce031c165897b004e00c2005c4bd12ca244c26c85a70f8a0b9c38380fb0621000e000836f0036000c4cf80051f7622242fe800905ca002c36385f70736016c0328a33147a26ec16a83408007006c4cf800106de006c1cd8019100a008400185f702290066106839b000a007c00c88ed01c2276c2298417120220dc4a18009123e2cd410287910006056c1d986d1023a01a453e803104de3b0c6b68e1b0db6) (q (ReplayFast.packedGroup 2 0x20a003c00100b63f7400485930006001424d85b30fd61c1c48680f0800700ac000c00b0002000c003802f141d002e1b4800a800f00042fe801100520e4c3578063000a003c00580030026001c326805f02ea215c22085f71015001e008839300021abc03185fd0052000c00282290936002400680151306) (ReplayFast.packedGroup 1 0x1a600047ee8b030bee000c2fe89cf0001000e301800700060004002849b00b600242c985b30fd61c1c0a28073001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38355 : (runProg 6 (evenMask 217) (s38355,get4 s38355 0) p38355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h63 h64 h76 h80 h84 h85 h96 h100 h104 h109 h116 h127
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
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
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have good : Claims4 f s38355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R Z5387 u56 56),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1750 100),(R Z6340 u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z7298 u80 80),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4332,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1079,(R Z5575 u60 60),Z1079,Z1079⟩,⟨(R Z1972 u104 104),Z6532,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2962 121),Z7512,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4711 u56 56),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 Z1279 121),(R (R Z5848 u48 48) u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,(R Z6823 u85 85),Z2212,Z2212⟩,⟨Z3384,(R Z7824 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5154 u56 56) u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6124 u85 85),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2452 u127 127),(R Z7017 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4064,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,Z5420,Z908,Z908⟩,⟨(R u100 Z1794 100),(R Z6382 u104 104),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2806 126),(R Z7337 u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z290,Z4406,Z290,Z290⟩,⟨(R Z1125 u85 85),(R Z5744 u56 56),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u71 Z2016 71),(R Z6584 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),Z7593,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,(R Z4963 u56 56),Z436,Z436⟩,⟨Z1340,Z5964,Z1340,Z1340⟩,⟨Z2240,(R Z6896 u104 104),Z2240,Z2240⟩,Z3443⟩,⟨⟨(R Z647 u109 109),(R Z5179 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u126 Z1544 126),Z6178,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2542 121),(R Z7072 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4176 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,(R (R Z5485 u56 56) u109 109),Z941,Z941⟩,⟨(R (R u100 Z1866 100) u104 104),Z6422,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2854,Z7380,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z315 7),(R Z4584 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R (R Z5789 u48 48) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),(R Z6636 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3209 126),(R Z7646 u85 85),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z484,(R (R Z5039 u48 48) u56 56),Z484,Z484⟩,⟨Z1376,Z6008,Z1376,Z1376⟩,⟨Z2280,Z6924,Z2280,Z2280⟩,Z3506⟩,⟨⟨(R Z699 u80 80),(R Z5233 u60 60),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u96 Z1643 96),Z6220,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2625,Z7162,Z2625,Z2625⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4228 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z978,(R Z5540 u60 60),Z978,Z978⟩,⟨(R Z1922 u109 109),(R Z6480 u85 85),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u57 Z2946 57),(R Z7462 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4651 u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1228 96),(R (R (R Z5820 u48 48) u56 56) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2173,Z6708,Z2173,Z2173⟩,⟨Z3326,Z7740,Z3326,Z3326⟩⟩,⟨⟨Z535,(R Z5079 u84 84),Z535,Z535⟩,⟨Z1396,Z6062,Z1396,Z1396⟩,⟨(R u126 Z2390 126),(R Z6945 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3566⟩,⟨⟨(R u7 Z725 7),(R Z5304 u56 56),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z6280,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z7245,Z2651,Z2651⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z5397 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,(R Z6354 u85 85),Z1755,Z1755⟩,⟨Z2738,(R Z7303 u80 80),Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4344 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5581 u56 56),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1976 u104 104),Z6544,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7523,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4723 u56 56) u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5855 u60 60),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2224,Z6884,Z2224,Z2224⟩,⟨Z3390,(R Z7836 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z605,(R (R Z5162 u56 56) u84 84),Z605,Z605⟩,⟨(R Z1495 u85 85),Z6142,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7030 u104 104),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4115 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z912 u84 84),(R Z5428 u56 56),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1805,Z6392,Z1805,Z1805⟩,⟨(R u126 Z2813 126),(R Z7342 u85 85),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z295,(R Z4524 u109 109),Z295,Z295⟩,⟨Z1129,(R (R Z5750 u56 56) u60 60),Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z6602,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z3117 116),Z7604,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4977 u60 60),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1349,Z5976,Z1349,Z1349⟩,⟨(R (R (R (R Z2267 u12 12) u36 36) u48 48) u60 60),Z6901,(R (R (R (R Z2267 u12 12) u36 36) u48 48) u60 60),(R (R (R (R Z2267 u12 12) u36 36) u48 48) u60 60)⟩,Z3456⟩,⟨⟨Z652,(R (R Z5187 u56 56) u84 84),Z652,Z652⟩,⟨(R u63 Z1566 63),Z6192,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2550 121),(R Z7078 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4184 u60 60) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R Z5490 u48 48),Z958,Z958⟩,⟨Z1879,Z6436,Z1879,Z1879⟩,⟨(R Z2872 u127 127),(R Z7389 u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4608,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5797 u48 48),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z6652,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u63 Z3220 63) 64),(R Z7669 u85 85),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨Z493,(R Z5049 u60 60),Z493,Z493⟩,⟨Z1381,Z6020,Z1381,Z1381⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6928,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3522⟩,⟨⟨Z703,(R Z5278 u48 48),Z703,Z703⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z6236 u80 80),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R Z2634 u52 52),Z7179,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4240,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z987,(R Z5552 u48 48),Z987,Z987⟩,⟨Z1928,Z6500,Z1928,Z1928⟩,⟨(R u121 Z2950 121),(R Z7473 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4666 u48 48) u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R (R Z5829 u56 56) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,Z6732,Z2186,Z2186⟩,⟨Z3351,(R Z7754 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5095 u48 48) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z6080,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R Z2396 u109 109),Z6961,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3572⟩,⟨⟨(R u71 Z748 71),Z5323,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R Z6296 u80 80),Z1712,Z1712⟩,⟨Z2658,Z7265,Z2658,Z2658⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z875,(R Z5405 u56 56),Z875,Z875⟩,⟨Z1765,Z6362,Z1765,Z1765⟩,⟨Z2757,Z7310,Z2757,Z2757⟩⟩,⟨⟨Z247,(R Z4363 u60 60),Z247,Z247⟩,⟨Z1113,(R Z5715 u60 60),Z1113,Z1113⟩,⟨(R u7 Z1986 7),Z6554,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7568 u85 85),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4918 u56 56) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5863 u56 56),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2232,Z6888,Z2232,Z2232⟩,Z3417⟩,⟨⟨Z618,(R (R Z5168 u84 84) u109 109),Z618,Z618⟩,⟨(R Z1499 u85 85),(R Z6152 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2507,Z7058,Z2507,Z2507⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4123 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z5470 u56 56),Z917,Z917⟩,⟨(R u100 Z1848 100),Z6406,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2825,Z7355,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),(R Z4544 u56 56),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R Z5768 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z6612 u104 104),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u126 Z3197 126),Z7622,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z472,Z5008,Z472,Z472⟩,⟨Z1363,Z5986,Z1363,Z1363⟩,⟨Z2271,Z6911,Z2271,Z2271⟩,Z3471⟩,⟨⟨Z663,Z5199,Z663,Z663⟩,⟨(R Z1574 u32 32),Z6202,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7085,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4192,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R Z5497 u60 60),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,(R Z6452 u85 85),Z1894,Z1894⟩,⟨(R Z2876 u127 127),(R Z7401 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4624 u48 48) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u56 56),(R Z5805 u60 60),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2136,Z6672,Z2136,Z2136⟩,⟨Z3317,(R Z7713 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z517 u12 12),(R Z5059 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1387,Z6036,Z1387,Z1387⟩,⟨Z2313,(R Z6933 u80 80),Z2313,Z2313⟩,Z3531⟩,⟨⟨(R u7 Z710 7),(R Z5287 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z6252,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2642 116),(R Z7193 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4291,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R Z5561 u109 109),Z1038,Z1038⟩,⟨(R (R Z1949 u46 46) u54 54),Z6508,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),(R (R Z7482 u80 80) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4683 u56 56),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1254 57),(R (R (R Z5835 u56 56) u60 60) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,Z6737,Z2194,Z2194⟩,⟨Z3357,Z7802,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z586 76),(R Z5106 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u96 Z1433 96),Z6104,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u63 Z2418 63),(R Z6976 u85 85),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3589⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5338 u60 60),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1732,(R Z6310 u80 80),Z1732,Z1732⟩,⟨(R u116 Z2694 116),(R Z7273 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,(R Z5410 u60 60),Z895,Z895⟩,⟨(R Z1790 u36 36),Z6370,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2770 u85 85),Z7329,(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨Z269,(R Z4393 u48 48),Z269,Z269⟩,⟨Z1119,(R Z5734 u48 48),Z1119,Z1119⟩,⟨(R u7 Z1993 7),Z6568,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),Z7589,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4949 u56 56),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1331,Z5956,Z1331,Z1331⟩,⟨Z2236,Z6892,Z2236,Z2236⟩,Z3427⟩,⟨⟨Z625,(R (R Z5173 u48 48) u84 84),Z625,Z625⟩,⟨(R u126 Z1536 126),Z6168,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2522 57),Z7064,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4154 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z5477,Z926,Z926⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6414,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u63 Z2840 63),(R Z7372 u104 104),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4564 u48 48),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R Z5780 u56 56),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2056 u36 36) u48 48) u56 56),Z6626,(R (R (R Z2056 u36 36) u48 48) u56 56),(R (R (R Z2056 u36 36) u48 48) u56 56)⟩,⟨(R u126 Z3205 126),(R Z7636 u85 85),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5031 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1370,Z5998,Z1370,Z1370⟩,⟨(R u76 Z2275 76),Z6919,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3500⟩,⟨⟨Z685,Z5218,Z685,Z685⟩,⟨(R u96 Z1584 96),Z6212,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7090 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4211,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z972,(R Z5503 u56 56),Z972,Z972⟩,⟨Z1903,(R Z6464 u85 85),Z1903,Z1903⟩,⟨(R u116 Z2911 116),(R Z7437 u80 80),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4636 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1212,(R (R Z5814 u56 56) u60 60),Z1212,Z1212⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6680 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3321,(R Z7726 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5066 u48 48) u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1391,Z6048,Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6939 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3547⟩,⟨⟨(R u7 Z719 7),(R (R Z5295 u48 48) u56 56),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z6264,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2646 116),Z7217,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4308 u60 60),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1047,(R Z5568 u48 48),Z1047,Z1047⟩,⟨Z1960,Z6518,Z1960,Z1960⟩,⟨(R u121 Z2958 121),(R Z7501 u85 85),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4699 u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R (R Z5841 u48 48) u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2204,Z6795,Z2204,Z2204⟩,⟨Z3375,(R Z7811 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5112 u56 56) u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1458,Z6114,Z1458,Z1458⟩,⟨(R (R Z2448 u109 109) u127 127),Z6995,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3595⟩,⟨⟨Z811,(R Z5380 u60 60),Z811,Z811⟩,⟨(R u100 Z1740 100),(R Z6320 u80 80),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z7293 u80 80),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z5388 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1752 100),(R Z6348 u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z7299 u80 80),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4334,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5577,Z1082,Z1082⟩,⟨(R Z1973 u104 104),Z6536,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2963 121),Z7513,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R Z4715 u60 60),Z387,Z387⟩,⟨(R u121 Z1280 121),(R (R (R Z5850 u48 48) u56 56) u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,Z6829,Z2216,Z2216⟩,⟨Z3385,(R Z7826 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5155 u60 60) u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6126,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7021,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,(R Z5423 u109 109),Z909,Z909⟩,⟨(R u100 Z1796 100),(R Z6384 u104 104),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u126 Z2807 126),(R (R Z7338 u85 85) u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z291,Z4408,Z291,Z291⟩,⟨(R Z1126 u85 85),(R Z5745 u60 60),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u71 Z2018 71),Z6588,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3058 121),Z7594,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,(R Z4964 u60 60),Z440,Z440⟩,⟨Z1341,Z5968,Z1341,Z1341⟩,⟨Z2241,Z6897,Z2241,Z2241⟩,Z3445⟩,⟨⟨(R Z649 u109 109),(R (R Z5181 u60 60) u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u126 Z1545 126),Z6180,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2544 121),(R Z7073 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4179 u56 56) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,(R (R Z5486 u60 60) u109 109),Z942,Z942⟩,⟨Z1871,Z6424,Z1871,Z1871⟩,⟨Z2855,Z7382,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z316 7),(R Z4595 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R Z5792 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z6638,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z7647 u85 85) u104 104),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z485,(R (R Z5040 u48 48) u60 60),Z485,Z485⟩,⟨Z1377,(R Z6012 u104 104),Z1377,Z1377⟩,⟨(R u76 Z2281 76),Z6925,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3517⟩,⟨⟨(R Z700 u80 80),(R Z5266 u60 60),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6222,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2629,(R Z7173 u80 80),Z2629,Z2629⟩,Z3713⟩⟩,⟨⟨⟨Z87,Z4231,Z87,Z87⟩,⟨Z981,Z5547,Z981,Z981⟩,⟨(R Z1923 u109 109),(R Z6484 u85 85),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u57 Z2947 57),(R (R Z7463 u80 80) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4659 u48 48),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1231 u84 84),(R (R (R Z5821 u48 48) u60 60) u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2180,Z6713,Z2180,Z2180⟩,⟨Z3328,Z7742,Z3328,Z3328⟩⟩,⟨⟨Z545,(R Z5084 u84 84),Z545,Z545⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),Z6064,(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,⟨(R u126 Z2391 126),(R Z6947 u85 85),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3568⟩,⟨⟨(R u71 Z742 71),(R Z5305 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z6284,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z7254,Z2655,Z2655⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z859 u85 85),(R Z5399 u48 48),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1757,(R Z6356 u85 85),Z1757,Z1757⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7304 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4348,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1099 u54 54),(R Z5582 u60 60),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1977,Z6548,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7526 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4724 u56 56) u60 60),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5857 u56 56),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2226,Z6885,Z2226,Z2226⟩,⟨Z3412,Z7839,Z3412,Z3412⟩⟩,⟨⟨Z606,(R (R Z5163 u60 60) u84 84),Z606,Z606⟩,⟨Z1496,Z6144,Z1496,Z1496⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z7033,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4116 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R Z5429 u60 60),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1817,Z6400,Z1817,Z1817⟩,⟨(R u126 Z2815 126),Z7346,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,Z4531,Z296,Z296⟩,⟨(R u7 Z1132 7),(R Z5754 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z6604,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3120 u128 128),Z7609,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5004 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1352,Z5978,Z1352,Z1352⟩,⟨(R (R (R (R Z2268 u12 12) u36 36) u48 48) u60 60),(R Z6902 u80 80),(R (R (R (R Z2268 u12 12) u36 36) u48 48) u60 60),(R (R (R (R Z2268 u12 12) u36 36) u48 48) u60 60)⟩,Z3458⟩,⟨⟨Z653,(R (R Z5188 u60 60) u84 84),Z653,Z653⟩,⟨(R u63 Z1568 63),Z6194,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2551 121),(R Z7081 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4189,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,(R (R Z5491 u48 48) u56 56),Z961,Z961⟩,⟨Z1885,Z6438,Z1885,Z1885⟩,⟨(R Z2873 u127 127),(R Z7391 u104 104),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4611 u56 56),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z5798 u48 48),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R Z6656 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u63 Z3221 63) 64),(R Z7672 u85 85),(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨Z506,(R Z5052 u60 60),Z506,Z506⟩,⟨Z1384,Z6028,Z1384,Z1384⟩,⟨(R u76 Z2287 76),Z6929,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3524⟩,⟨⟨(R Z704 u80 80),Z5279,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6240,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2635 u52 52),(R Z7183 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3726⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4243 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,Z5555,Z1025,Z1025⟩,⟨Z1931,Z6502,Z1931,Z1931⟩,⟨(R u121 Z2951 121),(R (R Z7474 u80 80) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4667 u48 48) u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),(R (R Z5830 u60 60) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2187,(R Z6733 u80 80),Z2187,Z2187⟩,⟨Z3352,Z7763,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z580 76),(R Z5098 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u96 Z1427 96),(R Z6084 u104 104),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2401,Z6968,Z2401,Z2401⟩,Z3574⟩,⟨⟨(R u71 Z749 71),(R Z5324 u56 56),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1720,(R Z6300 u80 80),Z1720,Z1720⟩,⟨Z2659,Z7266,Z2659,Z2659⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,(R Z5406 u60 60),Z877,Z877⟩,⟨(R Z1787 u36 36),Z6364,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2766,Z7312,Z2766,Z2766⟩⟩,⟨⟨Z259,(R Z4364 u60 60),Z259,Z259⟩,⟨Z1114,(R Z5723 u60 60),Z1114,Z1114⟩,⟨(R u7 Z1987 7),Z6558,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7569 u85 85),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4919 u60 60) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,(R Z5864 u60 60),Z1316,Z1316⟩,⟨Z2233,(R Z6889 u85 85),Z2233,Z2233⟩,Z3422⟩,⟨⟨Z620,(R (R (R Z5169 u56 56) u84 84) u109 109),Z620,Z620⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6154,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u57 Z2509 57),Z7059,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4124 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z919,(R Z5471 u60 60),Z919,Z919⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6408,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u63 Z2836 63),(R Z7357 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4547 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R Z5771 u48 48) u56 56),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6614,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u126 Z3198 126),(R Z7624 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z476,(R Z5010 u60 60),Z476,Z476⟩,⟨Z1364,Z5988,Z1364,Z1364⟩,⟨(R u76 Z2272 76),(R Z6912 u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3472⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5204,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1580 96),Z6204,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7087,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4195,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),Z5499,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1895,(R Z6456 u85 85),Z1895,Z1895⟩,⟨(R Z2877 u127 127),(R Z7413 u80 80),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4630 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5808 u56 56),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2145,(R Z6674 u104 104),Z2145,Z2145⟩,⟨Z3318,Z7714,Z3318,Z3318⟩⟩,⟨⟨(R Z518 u12 12),(R Z5063 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1388,Z6040,Z1388,Z1388⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6936 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3533⟩,⟨⟨(R u7 Z713 7),(R Z5288 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z6256,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2643 116),(R (R Z7197 u80 80) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4299,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R Z5562 u109 109),Z1041,Z1041⟩,⟨Z1955,Z6512,Z1955,Z1955⟩,⟨(R u121 Z2955 121),(R Z7485 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4685 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),(R Z5838 u48 48),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,(R Z6764 u80 80),Z2196,Z2196⟩,⟨Z3359,Z7804,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5107 u84 84) u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1436 76),Z6108,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2423 u48 48),Z6985,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3591⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5370 u56 56),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1734 u36 36),(R Z6312 u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z7278 u104 104),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R Z5412 u56 56),Z897,Z897⟩,⟨Z1791,Z6374,Z1791,Z1791⟩,⟨(R Z2771 u85 85),(R Z7333 u85 85),(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨Z270,(R Z4396 u48 48),Z270,Z270⟩,⟨Z1121,(R (R Z5735 u48 48) u56 56),Z1121,Z1121⟩,⟨(R u7 Z1995 7),Z6572,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),Z7590,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4950 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,Z5958,Z1336,Z1336⟩,⟨Z2237,Z6893,Z2237,Z2237⟩,Z3428⟩,⟨⟨Z626,(R (R Z5174 u48 48) u84 84),Z626,Z626⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6172,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u121 Z2535 121),Z7067,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4162 u48 48) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R Z5478 u56 56),Z935,Z935⟩,⟨(R u100 Z1859 100),Z6416,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z2842 63),Z7376,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4575,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R Z5781 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6628,Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R Z7637 u85 85),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5034 u60 60) u109 109),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1372,Z6000,Z1372,Z1372⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6920 u85 85),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3501⟩,⟨⟨Z686,(R Z5220 u60 60),Z686,Z686⟩,⟨(R u96 Z1585 96),(R Z6214 u104 104),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u116 Z2602 116),Z7096,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4221 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,(R Z5504 u60 60),Z973,Z973⟩,⟨(R Z1919 u109 109),(R Z6468 u85 85),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2917 116),(R Z7441 u80 80),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4639 u56 56) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 Z1217 96),(R (R Z5817 u48 48) u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6688 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3322,Z7727,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z525 76),(R Z5068 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1392,Z6052,Z1392,Z1392⟩,⟨(R Z2321 u61 61),(R Z6940 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3550⟩,⟨⟨(R u7 Z720 7),(R (R Z5296 u48 48) u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z6268,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2647 116),(R Z7229 u85 85),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3754⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4313,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1049,(R (R Z5569 u48 48) u56 56),Z1049,Z1049⟩,⟨Z1968,Z6520,Z1968,Z1968⟩,⟨(R u121 Z2959 121),(R Z7502 u85 85),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4700 u56 56),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R (R Z5844 u48 48) u56 56),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2206,Z6796,Z2206,Z2206⟩,⟨Z3376,Z7814,Z3376,Z3376⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5113 u60 60) u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1461,Z6116,Z1461,Z1461⟩,⟨(R Z2449 u109 109),(R Z6996 u104 104),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3596⟩,⟨⟨(R u1 Z814 1),(R Z5383 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1741 100),(R Z6324 u80 80),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u116 Z2703 116),(R Z7294 u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5393 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1753 100),Z6350,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2719,(R Z7300 u80 80),Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4336,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5578 u56 56),Z1088,Z1088⟩,⟨(R Z1974 u104 104),Z6538,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2964 121),(R Z7517 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4716 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z5853,Z1288,Z1288⟩,⟨Z2220,Z6842,Z2220,Z2220⟩,⟨Z3386,Z7829,Z3386,Z3386⟩⟩,⟨⟨Z599,(R (R Z5157 u84 84) u109 109),Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),Z6128,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2481,(R Z7027 u104 104),Z2481,Z2481⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4092 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z910,Z5426,Z910,Z910⟩,⟨(R u100 Z1797 100),Z6386,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2809 126),(R Z7339 u85 85),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z293,(R Z4415 u60 60),Z293,Z293⟩,⟨(R Z1127 u85 85),(R Z5747 u56 56),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u71 Z2019 71),Z6592,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z7596,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z459,(R Z4971 u109 109),Z459,Z459⟩,⟨Z1346,(R Z5972 u80 80),Z1346,Z1346⟩,⟨Z2242,Z6898,Z2242,Z2242⟩,Z3446⟩,⟨⟨(R Z650 u109 109),(R (R Z5184 u56 56) u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u126 Z1546 126),Z6184,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),(R Z7074 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4180 u56 56) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z5488 u48 48),Z943,Z943⟩,⟨Z1873,Z6428,Z1873,Z1873⟩,⟨Z2863,(R Z7383 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z317 7),(R Z4596 u48 48),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z5794 u60 60) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),Z6642,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u63 Z3217 63) 64),(R Z7660 u85 85),(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩⟩,⟨⟨Z486,(R Z5045 u60 60),Z486,Z486⟩,⟨Z1378,Z6014,Z1378,Z1378⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6926,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3519⟩,⟨⟨(R Z701 u80 80),(R Z5275 u60 60),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z6224,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2630,Z7174,Z2630,Z2630⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4236,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R Z5549 u60 60),Z982,Z982⟩,⟨Z1924,(R Z6492 u85 85),Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7467 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z334,(R (R Z4662 u48 48) u56 56),Z334,Z334⟩,⟨Z1235,(R (R Z5826 u60 60) u109 109),Z1235,Z1235⟩,⟨Z2183,Z6715,Z2183,Z2183⟩,⟨Z3331,(R Z7743 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5086 u60 60) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 Z1421 96),Z6068,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 Z2393 126),Z6949,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3569⟩,⟨⟨(R u71 Z745 71),(R Z5308 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z6292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z7262,Z2656,Z2656⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z864,(R (R Z5400 u48 48) u56 56),Z864,Z864⟩,⟨Z1758,Z6358,Z1758,Z1758⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7306 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4356,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5584 u56 56) u60 60),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z6550 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7528,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4904 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1312 u58 58),(R Z5858 u60 60),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2228,(R Z6886 u80 80),Z2228,Z2228⟩,⟨Z3413,(R Z7843 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z609,(R (R (R Z5165 u48 48) u84 84) u109 109),Z609,Z609⟩,⟨(R Z1497 u85 85),Z6148,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7054,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4121 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z914 u84 84),(R Z5461 u56 56),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1846 100),(R Z6402 u85 85),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 Z2816 126),Z7349,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z297,Z4539,Z297,Z297⟩,⟨(R u7 Z1135 7),(R Z5759 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2024 u104 104),Z6608,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7615,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5005 u48 48),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1358,Z5980,Z1358,Z1358⟩,⟨Z2269,Z6909,Z2269,Z2269⟩,Z3469⟩,⟨⟨Z654,(R (R (R Z5190 u56 56) u60 60) u84 84),Z654,Z654⟩,⟨(R u63 Z1569 63),Z6196,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2556,Z7082,Z2556,Z2556⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4190,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z964 u84 84),(R (R Z5492 u48 48) u60 60),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1888,Z6440,Z1888,Z1888⟩,⟨Z2874,Z7392,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z321 71),(R Z4614 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1194,(R (R Z5799 u48 48) u56 56),Z1194,Z1194⟩,⟨(R u121 Z2125 121),Z6660,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z3231 63),(R (R Z7678 u85 85) u104 104),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5054 u56 56) u60 60),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1385,Z6030,Z1385,Z1385⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6931,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3527⟩,⟨⟨Z705,(R Z5283 u60 60),Z705,Z705⟩,⟨Z1659,Z6244,Z1659,Z1659⟩,⟨(R Z2637 u52 52),Z7185,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4247 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1027,(R Z5557 u60 60),Z1027,Z1027⟩,⟨Z1937,Z6504,Z1937,Z1937⟩,⟨(R u121 Z2952 121),(R Z7478 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4668 u48 48) u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R (R Z5832 u56 56) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2188,Z6734,Z2188,Z2188⟩,⟨Z3353,Z7793,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5099 u56 56) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1430 76),Z6092,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2413 63),(R Z6972 u85 85),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3575⟩,⟨⟨(R u71 Z751 71),(R Z5325 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R (R Z6304 u80 80) u85 85),Z1729,Z1729⟩,⟨Z2665,(R Z7267 u104 104),Z2665,Z2665⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z879,Z5408,Z879,Z879⟩,⟨(R Z1788 u36 36),Z6366,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2767 u85 85),(R Z7320 u85 85),(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨Z267,Z4380,Z267,Z267⟩,⟨Z1115,(R (R Z5730 u60 60) u109 109),Z1115,Z1115⟩,⟨(R u7 Z1990 7),Z6560,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7578,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4929 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R (R Z5866 u56 56) u60 60),Z1322,Z1322⟩,⟨Z2234,Z6890,Z2234,Z2234⟩,Z3424⟩,⟨⟨Z621,(R (R (R Z5170 u60 60) u84 84) u109 109),Z621,Z621⟩,⟨(R u126 Z1533 126),Z6158,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2512 57),Z7060,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4127 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,(R Z5473 u109 109),Z922,Z922⟩,⟨(R u100 Z1853 100),Z6410,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2837,Z7359,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z305 7),(R Z4548 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R Z5772 u48 48) u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6618,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u126 Z3199 126),Z7627,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z5019 u60 60),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1367,Z5992,Z1367,Z1367⟩,⟨(R u100 Z2273 100),Z6914,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3475⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5206 u60 60),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u96 Z1581 96),Z6206,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7088,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4196,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z5500 u56 56),Z969,Z969⟩,⟨Z1897,(R Z6460 u85 85),Z1897,Z1897⟩,⟨(R u116 Z2905 116),(R (R Z7418 u80 80) u104 104),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4632 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5809 u60 60),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2151,(R Z6676 u104 104),Z2151,Z2151⟩,⟨Z3319,Z7715,Z3319,Z3319⟩⟩,⟨⟨Z519,(R Z5064 u84 84),Z519,Z519⟩,⟨Z1389,(R Z6044 u80 80),Z1389,Z1389⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6937 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3534⟩,⟨⟨(R u7 Z714 7),(R (R Z5290 u60 60) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z6260,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2644 116),(R Z7199 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3738⟩⟩,⟨⟨⟨Z141,(R Z4303 u56 56),Z141,Z141⟩,⟨Z1044,(R (R Z5563 u56 56) u109 109),Z1044,Z1044⟩,⟨Z1957,(R Z6514 u104 104),Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z7490,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4687 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),(R Z5839 u48 48),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6770,Z2198,Z2198⟩,⟨Z3372,(R Z7808 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5108 u48 48) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z6110 u80 80),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2432,Z6992,Z2432,Z2432⟩,Z3593⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),(R Z5371 u60 60),(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨(R Z1735 u36 36),(R Z6316 u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 Z2697 116),Z7280,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,(R Z5413 u60 60),Z899,Z899⟩,⟨(R u100 Z1792 100),Z6376,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 Z2800 126),(R Z7334 u85 85),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z287,Z4404,Z287,Z287⟩,⟨(R Z1123 u85 85),(R (R Z5736 u48 48) u60 60),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u7 Z1996 7),Z6576,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z7591,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4955,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,Z5960,Z1337,Z1337⟩,⟨Z2238,Z6894,Z2238,Z2238⟩,Z3430⟩,⟨⟨Z628,(R (R (R Z5175 u48 48) u56 56) u84 84),Z628,Z628⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6174 u80 80),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u121 Z2538 121),(R Z7068 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3651⟩⟩,⟨⟨⟨Z35,(R Z4167 u84 84),Z35,Z35⟩,⟨Z938,(R Z5479 u60 60),Z938,Z938⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6418,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2848 u56 56),Z7377,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4579 u56 56),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),(R Z5784 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z6632,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),(R Z7643 u85 85),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5037 u48 48),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1373,Z6002,Z1373,Z1373⟩,⟨(R u76 Z2278 76),Z6922,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3503⟩,⟨⟨Z687,(R Z5227 u109 109),Z687,Z687⟩,⟨(R Z1605 u127 127),(R Z6216 u104 104),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2611,Z7097,Z2611,Z2611⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4224 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z975,(R (R Z5506 u56 56) u60 60),Z975,Z975⟩,⟨Z1920,(R Z6472 u85 85),Z1920,Z1920⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7443 u80 80),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4643 u60 60) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1222 96),(R (R Z5818 u48 48) u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6690,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3323,Z7729,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z526 76),(R Z5069 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1393,(R Z6056 u85 85),Z1393,Z1393⟩,⟨(R u126 Z2386 126),(R (R Z6941 u80 80) u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3551⟩,⟨⟨(R u7 Z722 7),(R Z5300 u56 56),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z6272,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2648 116),(R Z7235 u85 85),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4316,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1076,(R (R Z5570 u48 48) u60 60),Z1076,Z1076⟩,⟨Z1969,Z6522,Z1969,Z1969⟩,⟨(R u121 Z2960 121),(R Z7503 u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4703 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R (R Z5845 u48 48) u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6807,Z2207,Z2207⟩,⟨Z3380,(R Z7818 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5145 u56 56) u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1464,Z6118,Z1464,Z1464⟩,⟨(R (R Z2450 u109 109) u127 127),Z6998,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3606⟩,⟨⟨(R u1 Z817 1),Z5384,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R Z6328 u80 80),Z1746,Z1746⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z7296 u80 80),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z5395 u60 60) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1754 100),Z6352,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2735,(R (R Z7302 u80 80) u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4340 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5579 u60 60),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1975,Z6542,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7522,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4722 u56 56) u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,(R Z5854 u56 56),Z1302,Z1302⟩,⟨Z2222,Z6878,Z2222,Z2222⟩,⟨Z3388,(R Z7833 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z602,(R (R Z5158 u48 48) u84 84),Z602,Z602⟩,⟨Z1485,Z6136,Z1485,Z1485⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7028 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4108,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z911 u84 84),Z5427,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1799 100),Z6390,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2812 126),(R Z7340 u85 85),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z294,(R Z4416 u60 60),Z294,Z294⟩,⟨Z1128,(R Z5748 u60 60),Z1128,Z1128⟩,⟨(R u71 Z2021 71),Z6600,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3060 121),Z7602,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z460,Z4975,Z460,Z460⟩,⟨Z1347,Z5974,Z1347,Z1347⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6900,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,Z3451⟩,⟨⟨(R Z651 u109 109),(R (R Z5185 u60 60) u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1553,(R Z6188 u85 85),Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R (R Z7077 u80 80) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4183 u60 60) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z956,(R Z5489 u48 48),Z956,Z956⟩,⟨Z1877,(R Z6432 u104 104),Z1877,Z1877⟩,⟨Z2864,(R Z7388 u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z318 71),Z4602,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5796 u48 48),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6644,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u63 Z3219 63) 64),(R (R Z7668 u85 85) u104 104),(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨Z491,Z5047,Z491,Z491⟩,⟨Z1379,Z6018,Z1379,Z1379⟩,⟨(R u76 Z2284 76),(R Z6927 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3521⟩,⟨⟨(R Z702 u80 80),(R Z5277 u109 109),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z6232,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2632,(R Z7176 u85 85),Z2632,Z2632⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4239,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z984,(R Z5551 u109 109),Z984,Z984⟩,⟨Z1925,Z6496,Z1925,Z1925⟩,⟨(R u121 Z2949 121),(R (R Z7469 u80 80) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4663 u48 48) u56 56),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R Z5828 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2185,(R Z6716 u80 80),Z2185,Z2185⟩,⟨Z3341,Z7751,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5094 u84 84) u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1423 76),Z6076,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2394 126),Z6951,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3570⟩,⟨⟨(R u71 Z746 71),(R (R Z5310 u56 56) u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,(R Z6294 u80 80),Z1706,Z1706⟩,⟨Z2657,Z7264,Z2657,Z2657⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,(R (R Z5401 u48 48) u60 60),Z873,Z873⟩,⟨Z1763,Z6360,Z1763,Z1763⟩,⟨(R (R Z2744 u54 54) u61 61),Z7307,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4360 u56 56),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5710 u48 48),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z6552 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z7561,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R Z4905 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5860 u56 56) u60 60),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2230,Z6887,Z2230,Z2230⟩,⟨Z3415,(R Z7845 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z615,(R (R Z5167 u84 84) u109 109),Z615,Z615⟩,⟨(R Z1498 u85 85),(R Z6150 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z7055,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4122 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z916 u84 84),(R Z5462 u60 60),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6404 u85 85),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u126 Z2818 126),Z7353,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,(R Z4543 u56 56),Z298,Z298⟩,⟨(R u7 Z1137 7),(R (R Z5766 u60 60) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2051 u36 36) u48 48) u56 56),(R Z6610 u104 104),(R (R (R Z2051 u36 36) u48 48) u56 56),(R (R (R Z2051 u36 36) u48 48) u56 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7620,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),Z5007,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1359,(R Z5984 u85 85),Z1359,Z1359⟩,⟨(R u100 Z2270 100),Z6910,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3470⟩,⟨⟨Z657,Z5194,Z657,Z657⟩,⟨(R u63 Z1571 63),Z6200,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2560,Z7084,Z2560,Z2560⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4191,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R Z5496 u56 56),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z6448,Z1893,Z1893⟩,⟨(R Z2875 u127 127),Z7394,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4623 u48 48) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u32 32),(R (R Z5800 u48 48) u60 60),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2131 u109 109),Z6664,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7684 u85 85),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z515 u12 12),(R Z5057 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1386,Z6032,Z1386,Z1386⟩,⟨Z2310,(R Z6932 u80 80),Z2310,Z2310⟩,Z3530⟩,⟨⟨(R u7 Z707 7),(R (R Z5285 u48 48) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z6248 u85 85),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2640 116),Z7187,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4248 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R Z5559 u48 48) u109 109),Z1032,Z1032⟩,⟨(R (R Z1948 u46 46) u54 54),Z6506,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R (R Z7480 u80 80) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4679,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1250 57),(R (R Z5833 u60 60) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2189,Z6735,Z2189,Z2189⟩,⟨Z3355,(R Z7798 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5100 u60 60) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z6100,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u63 Z2417 63),(R Z6975 u85 85),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3581⟩,⟨⟨(R Z754 u80 80),Z5336,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1730,(R Z6308 u80 80),Z1730,Z1730⟩,⟨(R u116 Z2693 116),Z7272,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R Z5409 u56 56),Z882,Z882⟩,⟨(R Z1789 u36 36),Z6368,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2769 u85 85),Z7322,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨Z268,(R Z4392 u109 109),Z268,Z268⟩,⟨Z1118,(R Z5732 u48 48),Z1118,Z1118⟩,⟨(R u7 Z1992 7),Z6566,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z7588,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4935 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,(R (R Z5869 u56 56) u60 60),Z1328,Z1328⟩,⟨Z2235,Z6891,Z2235,Z2235⟩,Z3425⟩,⟨⟨Z623,(R (R Z5172 u48 48) u84 84),Z623,Z623⟩,⟨(R u126 Z1535 126),Z6160,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2518 57),(R Z7063 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4136 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,(R Z5474 u48 48),Z924,Z924⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6412,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u63 Z2839 63),Z7370,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4563 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z5777 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2055 u36 36) u48 48) u56 56),Z6620,(R (R (R Z2055 u36 36) u48 48) u56 56),(R (R (R Z2055 u36 36) u48 48) u56 56)⟩,⟨(R u126 Z3204 126),Z7631,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z478 76),(R Z5027 u60 60),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1369,Z5996,Z1369,Z1369⟩,⟨Z2274,Z6918,Z2274,Z2274⟩,Z3498⟩,⟨⟨Z683,(R Z5214 u109 109),Z683,Z683⟩,⟨(R u96 Z1582 96),Z6208,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7089,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4200,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R Z5501 u60 60),Z971,Z971⟩,⟨Z1900,(R Z6462 u85 85),Z1900,Z1900⟩,⟨Z2908,(R (R Z7428 u80 80) u85 85),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z327 71),(R Z4635 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1210 96),(R Z5812 u60 60),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6678 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3320,Z7717,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5065 u84 84) u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1390,Z6046,Z1390,Z1390⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6938 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3545⟩,⟨⟨(R u7 Z716 7),(R Z5292 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z6262,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2645 116),(R Z7201 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3739⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4307 u60 60),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1046,(R (R Z5564 u60 60) u109 109),Z1046,Z1046⟩,⟨Z1959,(R Z6516 u104 104),Z1959,Z1959⟩,⟨(R u121 Z2957 121),Z7491,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4688 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R (R Z5840 u48 48) u56 56),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2200,Z6793,Z2200,Z2200⟩,⟨Z3373,(R Z7809 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z592 76),(R Z5111 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1447,(R Z6112 u80 80),Z1447,Z1447⟩,⟨Z2434,Z6993,Z2434,Z2434⟩,Z3594⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),(R Z5379 u56 56),(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨(R u100 Z1739 100),(R Z6318 u80 80),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z7286 u104 104),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4056,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,(R (R Z5415 u56 56) u60 60),Z907,Z907⟩,⟨(R u100 Z1793 100),Z6380,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 Z2803 126),(R Z7336 u85 85),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z289,Z4405,Z289,Z289⟩,⟨(R Z1124 u85 85),(R Z5741 u60 60),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u7 Z1997 7),Z6580,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3047 121),(R Z7592 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4962,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,Z5962,Z1339,Z1339⟩,⟨Z2239,Z6895,Z2239,Z2239⟩,Z3441⟩,⟨⟨Z646,(R (R (R Z5176 u48 48) u60 60) u84 84),Z646,Z646⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z6176 u80 80),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u121 Z2541 121),(R Z7069 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4172 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,(R Z5484 u109 109),Z940,Z940⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6420,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2852,(R Z7378 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z314 7),(R Z4583 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R Z5786 u56 56) u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R Z6634 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),(R Z7644 u85 85),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z482 76),(R Z5038 u48 48),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1375,Z6004,Z1375,Z1375⟩,⟨(R u100 Z2279 100),Z6923,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3505⟩,⟨⟨Z695,Z5231,Z695,Z695⟩,⟨(R u96 Z1637 96),Z6218,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2613,(R Z7158 u104 104),Z2613,Z2613⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4227 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,Z5533,Z976,Z976⟩,⟨(R Z1921 u109 109),(R (R Z6476 u85 85) u104 104),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u57 Z2945 57),(R Z7444 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4644 u60 60) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1223 96),(R (R Z5819 u48 48) u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2171,Z6700,Z2171,Z2171⟩,⟨Z3324,Z7738,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5071 u60 60) u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1394,Z6060,Z1394,Z1394⟩,⟨(R u126 Z2388 126),(R Z6942 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3563⟩,⟨⟨(R u7 Z723 7),(R Z5301 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z6276 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2649 116),(R Z7243 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4328,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1077,Z5573,Z1077,Z1077⟩,⟨(R Z1971 u104 104),Z6524,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2961 121),(R Z7506 u85 85),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4704 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R (R Z5847 u48 48) u56 56),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2209,Z6808,Z2209,Z2209⟩,⟨Z3382,Z7822,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5146 u60 60) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6120,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7000,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3609⟩,⟨⟨(R u1 Z823 1),Z5386,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1749 100),(R (R Z6332 u80 80) u104 104),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z7297 u80 80),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38355 ok38355)
