import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s26579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1143997876692008984) (lf 57349) (lf 57349)) (node (lf 15369281699) (lf 1080987070501748826) (lf 15369281699) (lf 15369281699)) (node (lf 14698569923) (lf 1044957170078826528) (lf 14698569923) (lf 14698569923)) (lf 140204243271870)) (node (node (lf 352267) (lf 1117009263874179100) (lf 352267) (lf 352267)) (node (lf 1351829) (lf 6125039683181291503624) (lf 1351829) (lf 1351829)) (node (lf 69825498701915) (lf 8191237178713918963774) (lf 69825498701915) (lf 69825498701915)) (lf 3375425)) (node (node (lf 12013756563) (lf 1144039661892517942) (lf 12013756563) (lf 12013756563)) (node (lf 14161633475) (lf 7305631306099873546252) (lf 14161633475) (lf 14161633475)) (lf 13208400242012120989734) (lf 3383707)) (node (node (lf 85231410240267290920763402) (lf 1144037464345657440) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8634058124478226456714) (lf 8191102048734865047574) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 9372022478413690945710) (lf 15705145483))) (node (node (node (lf 1597573) (lf 1053959970750119960) (lf 1597573) (lf 1597573)) (node (lf 162730271342600) (lf 1117018066946818144) (lf 162730271342600) (lf 162730271342600)) (node (lf 52232775721031) (lf 855785095410728998) (lf 52232775721031) (lf 52232775721031)) (lf 3326217)) (node (node (lf 647185) (lf 131956831207452) (lf 647185) (lf 647185)) (node (lf 100617327796375) (lf 101166882029576) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245099679) (lf 127556637098054) (lf 122610245099679) (lf 122610245099679)) (lf 3342663)) (node (node (lf 47832447000599) (lf 1008922871206674490) (lf 47832447000599) (lf 47832447000599)) (node (lf 13758931077) (lf 7010438369321756573716) (lf 13758931077) (lf 13758931077)) (lf 9076870068535266394310) (lf 1035911486239457304)) (node (node (lf 2214846487) (lf 1080981572540874836) (lf 2214846487) (lf 2214846487)) (node (lf 7449747535) (lf 1044946174291296278) (lf 7449747535) (lf 7449747535)) (lf 2023635) (lf 1117010364661170262))) (node (node (node (lf 1409392645) (lf 1080990364607496216) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 139654084722814) (lf 4228243499) (lf 4228243499)) (node (lf 1108003719927611542) (lf 855785095679164458) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211543)) (node (node (lf 1695903) (lf 981896881167351862) (lf 1695903) (lf 1695903)) (node (lf 34638576050203) (lf 1044939576281907208) (lf 34638576050203) (lf 34638576050203)) (lf 1585320401457315920) (lf 3178841)) (node (node (lf 7896026205551489900678) (lf 15705342010) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 15503909063) (lf 1044923084412551188) (lf 15503909063) (lf 15503909063)) (lf 131407411962059) (lf 139647037456412)) (node (node (lf 12819095703) (lf 9371981933915436531796) (lf 12819095703) (lf 12819095703)) (node (lf 16040845519) (lf 127555161243674) (lf 16040845519) (lf 16040845519)) (lf 7986667575) (lf 1144040758518464614))) (node (node (node (lf 319495) (lf 1144014369366392860) (lf 319495) (lf 319495)) (node (lf 16107577518) (lf 792714907404632072) (lf 16107577518) (lf 16107577518)) (node (lf 12691900407449987481624) (lf 1071965574777389126) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3260711)) (node (node (lf 14026940553) (lf 1053959972763385910) (lf 14026940553) (lf 14026940553)) (node (lf 139650795946142) (lf 7453151215494289850380) (lf 139650795946142) (lf 139650795946142)) (lf 15504007331) (lf 3309935)) (node (node (lf 88520954929289) (lf 1117009269511618644) (lf 88520954929289) (lf 88520954929289)) (node (lf 127557309087880) (lf 127553281654804) (lf 127557309087880) (lf 127557309087880)) (lf 132507192058063) (lf 1144014369970962486)) (node (node (lf 123156108083344) (lf 1035953272982913110) (lf 123156108083344) (lf 123156108083344)) (node (lf 16175079633) (lf 855785095008075808) (lf 16175079633) (lf 16175079633)) (lf 25233924184) (lf 819738698957897752)))) (node (node (node (node (lf 155655) (lf 1117004867975446552) (lf 155655) (lf 155655)) (node (lf 6912663591) (lf 1144039664308437082) (lf 6912663591) (lf 6912663591)) (node (lf 48933972254741) (lf 891809494249029668) (lf 48933972254741) (lf 48933972254741)) (lf 3195139)) (node (node (lf 1400971) (lf 1035945568885194780) (lf 1400971) (lf 1400971)) (node (lf 11437260579116744491030) (lf 7674566185375712411656) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 105785658228184424395685918) (lf 1044943977952362558) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3522881)) (node (node (lf 46731190542357) (lf 131957100298294) (lf 46731190542357) (lf 46731190542357)) (node (lf 178126521409602) (lf 101166882062348) (lf 178126521409602) (lf 178126521409602)) (lf 135805726957799) (lf 3539327)) (node (node (lf 86871821664394) (lf 139653279219838) (lf 86871821664394) (lf 86871821664394)) (node (lf 114912724082829) (lf 96767090294806) (lf 114912724082829) (lf 114912724082829)) (lf 132506789224625) (lf 963886877818667092))) (node (node (node (lf 1204363) (lf 9150566928849641881624) (lf 1204363) (lf 1204363)) (node (lf 129204361715875) (lf 131957100642400) (lf 129204361715875) (lf 129204361715875)) (node (lf 103367511432038939215151174) (lf 936849888703545382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162383)) (node (node (lf 1187979) (lf 136355146301468) (lf 1187979) (lf 1187979)) (node (lf 135801968320663) (lf 999895883427069960) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202699579551) (lf 999913472794493008) (lf 140202699579551) (lf 140202699579551)) (lf 3342667)) (node (node (lf 84023517546408279848181766) (lf 1144030862041055290) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 125908377247941) (lf 6125012668180596998164) (lf 125908377247941) (lf 125908377247941)) (lf 9076870068535266164902) (lf 131951597019160)) (node (node (lf 4228112411) (lf 1026943874570649684) (lf 4228112411) (lf 4228112411)) (node (lf 6375989319) (lf 127553415872534) (lf 6375989319) (lf 6375989319)) (lf 1728691) (lf 1117012563415990362))) (node (node (node (lf 9463472261) (lf 1144042958414135320) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 1144046262183510118) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882133) (lf 108864000622662) (lf 66526426882133) (lf 66526426882133)) (lf 3326231)) (node (node (lf 1140957193) (lf 131955087032374) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 127552476348424) (lf 1564735) (lf 1564735)) (lf 15101313232) (lf 3490139)) (node (node (lf 13745439023113) (lf 1117019159478976570) (lf 13745439023113) (lf 13745439023113)) (node (lf 13356277897) (lf 792727002838024212) (lf 13356277897) (lf 13356277897)) (lf 130857656139978) (lf 954863185889493046)) (node (node (lf 2214830105) (lf 1144046260975550548) (lf 2214830105) (lf 2214830105)) (node (lf 1513262256791076880) (lf 127553684307994) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16712130743) (lf 136355549110392))) (node (node (node (lf 1368199) (lf 16106602524) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 1044916486537379848) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275482) (lf 15570698328) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195179)) (node (node (lf 7674638256168252833928) (lf 1053962171786674230) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 21475344416) (lf 1044916486805815308) (lf 21475344416) (lf 21475344416)) (lf 128108474425541) (lf 3252619)) (node (node (lf 101715631349909) (lf 1035945575730430038) (lf 101715631349909) (lf 101715631349909)) (node (lf 12175256455500754599946) (lf 792721505414021142) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 140203773485287) (lf 116557561364538)) (node (node (lf 2886000675) (lf 1144039664040001622) (lf 2886000675) (lf 2886000675)) (node (lf 8855446076609906966672) (lf 999900283084193824) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16712122552) (lf 1026920780799590424)))) (node (node (node (node (lf 286739) (lf 8486457120597125791768) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 131957100593242) (lf 127005875364007) (lf 127005875364007)) (node (lf 1531272257522401300) (lf 127555698196516) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3449251)) (node (node (lf 112709673787525) (lf 128657893621788) (lf 112709673787525) (lf 112709673787525)) (node (lf 101717107957927) (lf 738665111585325064) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025195679) (lf 999903577189843006) (lf 123710025195679) (lf 123710025195679)) (lf 3227973)) (node (node (lf 117108257235091) (lf 1144046258962284598) (lf 117108257235091) (lf 117108257235091)) (node (lf 13758931139) (lf 855785093665898508) (lf 13758931139) (lf 13758931139)) (lf 128108608413863) (lf 819738704125280280)) (node (node (lf 981871590588432522) (lf 136355146989688) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 936861435992506508) (lf 101165136805910) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507124760752) (lf 1117009265149542484))) (node (node (node (lf 1597587) (lf 1080987066072563736) (lf 1597587) (lf 1597587)) (node (lf 128654337392778) (lf 9372063005305799114848) (lf 128654337392778) (lf 128654337392778)) (node (lf 118211661586583) (lf 1071957877524906022) (lf 118211661586583) (lf 118211661586583)) (lf 3293455)) (node (node (lf 1695889) (lf 963870381587251254) (lf 1695889) (lf 1695889)) (node (lf 9076626847213796245654) (lf 101164197281800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9371954918371161129118) (lf 1071984269562069086) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260753)) (node (node (lf 100615985504407) (lf 1144031961552699450) (lf 100615985504407) (lf 100615985504407)) (node (lf 8412670172895966150788) (lf 1044919785877618708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136905372803303) (lf 100064618266652)) (node (node (lf 6375858207) (lf 9150593983432754987092) (lf 6375858207) (lf 6375858207)) (node (lf 14027448519) (lf 792721505682456602) (lf 14027448519) (lf 14027448519)) (lf 8121147495) (lf 1035951068658057312))) (node (node (node (lf 10000375941) (lf 100059450884124) (lf 10000375941) (lf 10000375941)) (node (lf 16040468655) (lf 1144050660901109880) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882073) (lf 909831590145245246) (lf 66526426882073) (lf 66526426882073)) (lf 3375389)) (node (node (lf 5435957257) (lf 1026937275487518774) (lf 5435957257) (lf 5435957257)) (node (lf 8523341879) (lf 6051198665889813790732) (lf 8523341879) (lf 8523341879)) (lf 15101198496) (lf 3318163)) (node (node (lf 48929945346057) (lf 139653681233978) (lf 48929945346057) (lf 48929945346057)) (node (lf 15638077637) (lf 101165002588180) (lf 15638077637) (lf 15638077637)) (lf 1957999) (lf 1008906381149601846)) (node (node (lf 87046200935750735069642768) (lf 1080983771698380886) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15101206735) (lf 792724804620042272) (lf 15101206735) (lf 15101206735)) (lf 16577781975) (lf 963853888912588824))) (node (node (node (lf 1677860873) (lf 15705145372) (lf 1677860873) (lf 1677860873)) (node (lf 12282388643) (lf 828744803935240200) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 999907981276201030) (lf 120410684874907) (lf 120410684874907)) (lf 3408183)) (node (node (lf 1812127763) (lf 1053965470321606710) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 828747003226963980) (lf 5033746499) (lf 5033746499)) (lf 127558718603460) (lf 3449251)) (node (node (lf 720660063086346376) (lf 128657491853402) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 120410282221763) (lf 8191075027137100775446) (lf 120410282221763) (lf 120410282221763)) (lf 140203773485231) (lf 15301926970)) (node (node (lf 15235063971) (lf 9371981935014948159574) (lf 15235063971) (lf 15235063971)) (node (lf 6107619411) (lf 8191210140623480274976) (lf 6107619411) (lf 6107619411)) (lf 69826438225983) (lf 112160387055640)))) (node (node (node (node (lf 1106053) (lf 9371900836136794882072) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 1144046261378203738) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117112082825364) (lf 855780697364217894) (lf 117112082825364) (lf 117112082825364)) (lf 3178761)) (node (node (lf 112159649513604) (lf 126459138850844) (lf 112159649513604) (lf 112159649513604)) (node (lf 101717107859607) (lf 7010510420318724866056) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862863) (lf 999906875724726340) (lf 140202833862863) (lf 140202833862863)) (lf 3211591)) (node (node (lf 14295441557) (lf 15705145402) (lf 14295441557) (lf 14295441557)) (node (lf 125907840311491) (lf 1044943974596919308) (lf 125907840311491) (lf 125907840311491)) (lf 135805726941383) (lf 954846692946640920)) (node (node (lf 18143888187405) (lf 1144050658485190776) (lf 18143888187405) (lf 18143888187405)) (node (lf 1695823) (lf 855766398478565398) (lf 1695823) (lf 1695823)) (lf 811059) (lf 1035945571099918422))) (node (node (node (lf 872488965) (lf 128658162515992) (lf 872488965) (lf 872488965)) (node (lf 303117) (lf 16108044516) (lf 303117) (lf 303117)) (node (lf 135804116066455) (lf 127554489614374) (lf 135804116066455) (lf 135804116066455)) (lf 3227925)) (node (node (lf 1302663) (lf 1035927976698921014) (lf 1302663) (lf 1302663)) (node (lf 16711622839) (lf 7305766411889671651336) (lf 16711622839) (lf 16711622839)) (lf 53332690018385) (lf 3490133)) (node (node (lf 118209782210711) (lf 128657893621818) (lf 118209782210711) (lf 118209782210711)) (node (lf 12027736550504854511622) (lf 7010483405318030360596) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16175145189) (lf 116557561364508)) (node (node (lf 14966595743) (lf 131956697890900) (lf 14966595743) (lf 14966595743)) (node (lf 14966972619) (lf 720660608680460314) (lf 14966972619) (lf 14966972619)) (lf 8523800663) (lf 136354743771256))) (node (node (node (lf 13221666949) (lf 1035927976698888220) (lf 13221666949) (lf 13221666949)) (node (lf 12819226791) (lf 630578720528236552) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769369) (lf 936856486444400708) (lf 66526963769369) (lf 66526963769369)) (lf 3244321)) (node (node (lf 11879456909) (lf 9371900852629469298742) (lf 11879456909) (lf 11879456909)) (node (lf 140200551833759) (lf 828743704692031500) (lf 140200551833759) (lf 140200551833759)) (lf 15369789635) (lf 3490145)) (node (node (lf 48930482233353) (lf 1008922878454530132) (lf 48930482233353) (lf 48930482233353)) (node (lf 127557309087940) (lf 1044943975133790228) (lf 127557309087940) (lf 127557309087940)) (lf 140203907735787) (lf 128655075401782)) (node (node (lf 1008894837821472912) (lf 1053965472469090390) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027432081) (lf 1044926383752790048) (lf 14027432081) (lf 14027432081)) (lf 2039929) (lf 128653061226520))) (node (node (node (lf 684626317392527492) (lf 1008922871206674460) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12013838485) (lf 8191029983444245594120) (lf 12013838485) (lf 12013838485)) (node (lf 120410617757850) (lf 122058139484248) (lf 120410617757850) (lf 120410617757850)) (lf 3391803)) (node (node (lf 14161191059) (lf 1035953270835429430) (lf 14161191059) (lf 14161191059)) (node (lf 15235326147) (lf 6051252709085342334988) (lf 15235326147) (lf 15235326147)) (lf 127558718357668) (lf 3187075)) (node (node (lf 828750302635262088) (lf 125359359623264) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 129207314800843) (lf 1044925283570057238) (lf 129207314800843) (lf 129207314800843)) (lf 9372026984762366017710) (lf 139647037456442)) (node (node (lf 12013887651) (lf 1144046261109768278) (lf 12013887651) (lf 12013887651)) (node (lf 14295916691) (lf 8191237162221244547104) (lf 14295916691) (lf 14295916691)) (lf 1720444884026638398) (lf 1035911484024504344))))) (node (node (node (node (node (lf 90117) (lf 125358017019928) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 9150593986731289870426) (lf 15369281669) (lf 15369281669)) (node (lf 14698569875) (lf 828753601907441700) (lf 14698569875) (lf 14698569875)) (lf 140204243140798)) (node (node (lf 614411) (lf 1144030862041055260) (lf 614411) (lf 614411)) (node (lf 101167016476820) (lf 792721504474497032) (lf 101167016476820) (lf 101167016476820)) (node (lf 69825498701911) (lf 1044942878440718398) (lf 69825498701911) (lf 69825498701911)) (lf 3408193)) (node (node (lf 14161240211) (lf 1053968768856539190) (lf 14161240211) (lf 14161240211)) (node (lf 15235375299) (lf 720652912099065868) (lf 15235375299) (lf 15235375299)) (lf 131407277777123) (lf 3408255)) (node (node (lf 85232590831888008332066826) (lf 15705342156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8634058123378647646346) (lf 1044926383081701398) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132507192074449) (lf 136353133158520))) (node (node (node (lf 1204359) (lf 1080981568514342936) (lf 1204359) (lf 1204359)) (node (lf 19864518664) (lf 1144039664711090272) (lf 19864518664) (lf 19864518664)) (node (lf 52232775720983) (lf 882806693175001126) (lf 52232775720983) (lf 52232775720983)) (lf 3195149)) (node (node (lf 647199) (lf 1117019159478976540) (lf 647199) (lf 647199)) (node (lf 105015642742935) (lf 855780695350951944) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202699612367) (lf 1044957172628963398) (lf 140202699612367) (lf 140202699612367)) (lf 3162443)) (node (node (lf 84022336846697872777953286) (lf 125358553333818) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15369674949) (lf 675621313871790100) (lf 15369674949) (lf 15369674949)) (lf 9076870068535266394278) (lf 128653062103064)) (node (node (lf 4228128799) (lf 9150548947436481200212) (lf 4228128799) (lf 4228128799)) (node (lf 5302214727) (lf 8191291199919214952470) (lf 5302214727) (lf 5302214727)) (lf 2023603) (lf 1144031962157006934))) (node (node (node (lf 4630618117) (lf 9371981900930087698456) (lf 4630618117) (lf 4630618117)) (node (lf 7449468971) (lf 1144050660095803512) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568553853078) (lf 127555698245674) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227927)) (node (node (lf 1695919) (lf 1008918478931623990) (lf 1695919) (lf 1695919)) (node (lf 1414164371814629418) (lf 936823495189987336) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1585320401457315872) (lf 3277145)) (node (node (lf 7896026205551422750854) (lf 16107995194) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8486466157489704943750) (lf 792723704303091732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407411962027) (lf 100064618299446)) (node (node (lf 14966579351) (lf 131957100544084) (lf 14966579351) (lf 14966579351)) (node (lf 1712209) (lf 855785094605422618) (lf 1712209) (lf 1712209)) (lf 17114800375) (lf 16108044427))) (node (node (node (lf 581639) (lf 13690683420) (lf 581639) (lf 581639)) (node (lf 131953275027600) (lf 828743704423596040) (lf 131953275027600) (lf 131953275027600)) (node (lf 1794139) (lf 127556906254410) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 11879587985) (lf 1080981570527608886) (lf 11879587985) (lf 11879587985)) (node (lf 1144019320927797406) (lf 7674512144379207122956) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15772442819) (lf 3342703)) (node (node (lf 101715631349911) (lf 981902380201885782) (lf 101715631349911) (lf 101715631349911)) (node (lf 127557309071496) (lf 1044957169273520148) (lf 127557309071496) (lf 127557309071496)) (lf 132507192058031) (lf 1144014370239397942)) (node (node (lf 1335331) (lf 128658163023958) (lf 1335331) (lf 1335331)) (node (lf 15101206673) (lf 891813892027105312) (lf 15101206673) (lf 15101206673)) (lf 136905775456441) (lf 7822239225953552613400)))) (node (node (node (node (lf 155659) (lf 7896161310237346398232) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 1080990369036681306) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1531272257522516036) (lf 96768029818916) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227907)) (node (node (lf 1663115) (lf 1117010363385823260) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578662) (lf 720650713075810312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105785658223678075989245982) (lf 936853182003937342) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3547567)) (node (node (lf 83418980732527781374738436) (lf 1117021362663129142) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1459212463387459588) (lf 882802293383659532) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 131407277777095) (lf 9328607239)) (node (node (lf 981871590588432522) (lf 131956832043110) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 112713566560397) (lf 999895884366594070) (lf 112713566560397) (lf 112713566560397)) (lf 132507124957392) (lf 1008922874092453972))) (node (node (node (lf 1335435) (lf 1026943870544117784) (lf 1335435) (lf 1335435)) (node (lf 95668988559498) (lf 1117021365481701472) (lf 95668988559498) (lf 95668988559498)) (node (lf 103367511432038939215151126) (lf 101166210547750) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211535)) (node (node (lf 1187975) (lf 136355548954652) (lf 1187975) (lf 1187975)) (node (lf 7010591510958326464662) (lf 127555161096200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9371954918371161194702) (lf 127557308186704) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178833)) (node (node (lf 84023517546408279781031942) (lf 125358687567930) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111747289221) (lf 828747003763834900) (lf 117111747289221) (lf 117111747289221)) (lf 9076870067985174806694) (lf 1116976279532273688)) (node (node (lf 6375596059) (lf 8486511196778003169364) (lf 6375596059) (lf 6375596059)) (node (lf 7449731143) (lf 1044957169407737878) (lf 7449731143) (lf 7449731143)) (lf 135255098540210) (lf 1117012563684425818))) (node (node (node (lf 10000343173) (lf 1117024659184746520) (lf 10000343173) (lf 10000343173)) (node (lf 11879702699) (lf 9372063008604333998182) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603545) (lf 12349472856) (lf 48934106603545) (lf 48934106603545)) (lf 3195163)) (node (node (lf 2214731789) (lf 1117004869988712502) (lf 2214731789) (lf 2214731789)) (node (lf 4228341815) (lf 5534689831825006821388) (lf 4228341815) (lf 4228341815)) (lf 15101313184) (lf 3539291)) (node (node (lf 48929945346069) (lf 1144040757645852730) (lf 48929945346069) (lf 48929945346069)) (node (lf 15638077639) (lf 855780696156258324) (lf 15638077639) (lf 15638077639)) (lf 130857656139946) (lf 963870384875814966)) (node (node (lf 53328528777241) (lf 9372062998708729348180) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027448525) (lf 792723705108398112) (lf 14027448525) (lf 14027448525)) (lf 17114783975) (lf 139654083960958))) (node (node (node (lf 1630343) (lf 136347495383068) (lf 1630343) (lf 1630343)) (node (lf 1499315) (lf 5903633718300100444168) (lf 1499315) (lf 1499315)) (node (lf 122610245066955) (lf 891817192172601406) (lf 122610245066955) (lf 122610245066955)) (lf 3260715)) (node (node (lf 1204243) (lf 1080983769550897206) (lf 1204243) (lf 1204243)) (node (lf 2621472) (lf 8781316788803793485836) (lf 2621472) (lf 2621472)) (lf 128108474425509) (lf 3375481)) (node (node (lf 101715094446217) (lf 131955758301270) (lf 101715094446217) (lf 101715094446217)) (node (lf 113813212455107) (lf 828750302432985110) (lf 113813212455107) (lf 113813212455107)) (lf 131407411994831) (lf 117656804573242)) (node (node (lf 11208532131) (lf 1053968771004022870) (lf 11208532131) (lf 11208532131)) (node (lf 1728595) (lf 127555698163744) (lf 1728595) (lf 1728595)) (lf 136905708339384) (lf 1053942378563813400)))) (node (node (node (node (lf 548883) (lf 1053958871238475800) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 1117021365079048282) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117112149942421) (lf 828755801064947750) (lf 117112149942421) (lf 117112149942421)) (lf 3514795)) (node (node (lf 79174300680324) (lf 131956428505116) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107957911) (lf 1044925282630533128) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025162959) (lf 127556100227134) (lf 123710025162959) (lf 123710025162959)) (lf 3260741)) (node (node (lf 14295408787) (lf 119860458373178) (lf 14295408787) (lf 14295408787)) (node (lf 14295802051) (lf 101164465717260) (lf 14295802051) (lf 14295802051)) (lf 131407143526599) (lf 83571943882776)) (node (node (lf 18143888236565) (lf 139653681873022) (lf 18143888236565) (lf 18143888236565)) (node (lf 114362968260748) (lf 999900282413105174) (lf 114362968260748) (lf 114362968260748)) (lf 132506722107568) (lf 1144030862645379156))) (node (node (node (lf 1597603) (lf 9150593950447406153752) (lf 1597603) (lf 1597603)) (node (lf 2885984269) (lf 131956832239718) (lf 2885984269) (lf 2885984269)) (node (lf 135804653068487) (lf 8191210143922015158310) (lf 135804653068487) (lf 135804653068487)) (lf 3326223)) (node (node (lf 1302667) (lf 981884780365168694) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651826838) (lf 999900281473581064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9371954918370892693662) (lf 3342673)) (node (node (lf 118208171548823) (lf 125358956036154) (lf 118208171548823) (lf 118208171548823)) (node (lf 1630279) (lf 6051252713483388846100) (lf 1630279) (lf 1630279)) (lf 16175145191) (lf 100064886702108)) (node (node (lf 10805829787) (lf 9371954912317672259668) (lf 10805829787) (lf 10805829787)) (node (lf 14966989007) (lf 828750302701420570) (lf 14966989007) (lf 14966989007)) (lf 8121147479) (lf 131956428824672))) (node (node (node (lf 11074117765) (lf 112162400288796) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 5460866824533992112136) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 104465416519742) (lf 66526963769429) (lf 66526963769429)) (lf 3440925)) (node (node (lf 5436088337) (lf 1053958873251741750) (lf 5436088337) (lf 5436088337)) (node (lf 69823216705591) (lf 6124985642184786214924) (lf 69823216705591) (lf 69823216705591)) (lf 1859683) (lf 3342687)) (node (node (lf 18143619751945) (lf 136355548954682) (lf 18143619751945) (lf 18143619751945)) (node (lf 14027366537) (lf 855765298966937620) (lf 14027366537) (lf 14027366537)) (lf 1648378493358686254) (lf 1008906381418037302)) (node (node (lf 123705863954585) (lf 9150566962934502342742) (lf 123705863954585) (lf 123705863954585)) (node (lf 16174948559) (lf 828753601639006240) (lf 16174948559) (lf 16174948559)) (lf 16577781943) (lf 1008889885857382424))) (node (node (node (lf 9739988966106397196292) (lf 136353133035548) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388627) (lf 7010438362724686807048) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244874) (lf 127556637884486) (lf 122060489244874) (lf 122060489244874)) (lf 3424567)) (node (node (lf 10134659219) (lf 1080987068085829686) (lf 10134659219) (lf 10134659219)) (node (lf 13356277955) (lf 7010456379322219577356) (lf 13356277955) (lf 13356277955)) (lf 127558718603428) (lf 3473785)) (node (node (lf 828750302635278484) (lf 131956026736730) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 129206375243971) (lf 1044923084546768918) (lf 129206375243971) (lf 129206375243971)) (lf 140203773452495) (lf 126453166161978)) (node (node (lf 11476983971) (lf 131957100560470) (lf 11476983971) (lf 11476983971)) (node (lf 14430150867) (lf 1044939577892519968) (lf 14430150867) (lf 14430150867)) (lf 1720444884563640414) (lf 963853888912834584)))) (node (node (node (node (lf 1138821) (lf 8265105198911463276568) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 9372063002007264231514) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117112082825364) (lf 891809494383247398) (lf 117112082825364) (lf 117112082825364)) (lf 3211529)) (node (node (lf 139275) (lf 16107995164) (lf 139275) (lf 139275)) (node (lf 135802102669479) (lf 747672310840082440) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862815) (lf 1044946177512521798) (lf 140202833862815) (lf 140202833862815)) (lf 3227975)) (node (node (lf 14295408773) (lf 16107798586) (lf 14295408773) (lf 14295408773)) (node (lf 125908377182403) (lf 5903633724897170210836) (lf 125908377182403) (lf 125908377182403)) (lf 135805726941351) (lf 963853892201398296)) (node (node (lf 1279039888305635348) (lf 8265105231896812109908) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5436465227) (lf 8191210135125922136086) (lf 5436465227) (lf 5436465227)) (lf 679987) (lf 128657222885462))) (node (node (node (lf 1409359877) (lf 131956697399320) (lf 1409359877) (lf 1409359877)) (node (lf 164929563033612) (lf 136355147186296) (lf 164929563033612) (lf 164929563033612)) (node (lf 1108007568553951430) (lf 1044957170481479718) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3277077)) (node (node (lf 1433735) (lf 128655074738230) (lf 1433735) (lf 1433735)) (node (lf 136901614297241) (lf 7674701293364533772296) (lf 136901614297241) (lf 136901614297241)) (lf 53332690018337) (lf 3539285)) (node (node (lf 6715326495144419672198) (lf 131956428505146) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 98531217821735768159698950) (lf 7674566191972782178324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712016101) (lf 119856096296988)) (node (node (lf 10671579287) (lf 1117018066141511764) (lf 10671579287) (lf 10671579287)) (node (lf 16040714443) (lf 1044923084815204378) (lf 16040714443) (lf 16040714443)) (lf 8523800631) (lf 128658296627302))) (node (node (node (lf 13221798021) (lf 128655074705436) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 5534689829625983565832) (lf 16040452263) (lf 16040452263)) (node (lf 12691792317210438565912) (lf 1071964475265761348) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3277089)) (node (node (lf 14026940557) (lf 8265105215404137693238) (lf 14026940557) (lf 14026940557)) (node (lf 105015575691422) (lf 7010429357724455305228) (lf 105015575691422) (lf 105015575691422)) (lf 15369789603) (lf 3514795)) (node (node (lf 88520954929301) (lf 125358554316884) (lf 88520954929301) (lf 88520954929301)) (node (lf 114362498449544) (lf 8191291198819703324692) (lf 114362498449544) (lf 114362498449544)) (lf 132507192090831) (lf 131953610252342)) (node (node (lf 123156108132504) (lf 1080987070233313366) (lf 123156108132504) (lf 123156108132504)) (node (lf 132506252353741) (lf 765699903489130528) (lf 132506252353741) (lf 132506252353741)) (lf 206716307161176) (lf 131951596109848))) (node (node (node (lf 1138699) (lf 1035944469373550620) (lf 1138699) (lf 1138699)) (node (lf 1515685) (lf 1044917586049024008) (lf 1515685) (lf 1515685)) (node (lf 999919527894007962) (lf 15570763864) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506491)) (node (node (lf 10403111059) (lf 128658162761782) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 6125039685380314759180) (lf 13624729795) (lf 13624729795)) (lf 1892455) (lf 3219847)) (node (node (lf 1269787) (lf 128657894506592) (lf 1269787) (lf 1269787)) (node (lf 129207314768067) (lf 792724803948953622) (lf 129207314768067) (lf 129207314768067)) (lf 8855513644349823500462) (lf 139647305891898)) (node (node (lf 15235113123) (lf 9372062999808240975958) (lf 15235113123) (lf 15235113123)) (node (lf 14698602707) (lf 1044943975939096608) (lf 14698602707) (lf 14698602707)) (lf 140204310388959) (lf 128653061472280))))) (node (node (node (node (node (lf 155653) (lf 128656551903256) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 131956697940058) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043744303020015894674) (lf 747687704002871332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140203706269886)) (node (node (lf 1155211) (lf 1008923970718318620) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 828750301493461000) (lf 1499191) (lf 1499191)) (node (lf 69825364451415) (lf 891817185730150462) (lf 69825364451415) (lf 69825364451415)) (lf 3440961)) (node (node (lf 7748434236364146507923) (lf 1080990366620762166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8338874188302428700867) (lf 828753600296828940) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 128108608643271) (lf 3441023)) (node (node (lf 85232590957989897410068490) (lf 16107995340) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8634058124478159274122) (lf 101166882144278) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192074417) (lf 136353133191288))) (node (node (node (lf 1335431) (lf 9150548914451132366872) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 9150621011627589025888) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 891813892429758502) (lf 48934106488855) (lf 48934106488855)) (lf 3244301)) (node (node (lf 647215) (lf 1144040757645852700) (lf 647215) (lf 647215)) (node (lf 135802505322663) (lf 891809492369981448) (lf 135802505322663) (lf 135802505322663)) (node (lf 140202699612319) (lf 1044949476315889738) (lf 140202699612319) (lf 140202699612319)) (lf 3195211)) (node (node (lf 84023517438318590189256710) (lf 131955623100474) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14295801989) (lf 1044917586854330388) (lf 14295801989) (lf 14295801989)) (lf 8781695141208057757862) (lf 128653062135832)) (node (node (lf 6375612447) (lf 9371909876321398472788) (lf 6375612447) (lf 6375612447)) (node (lf 6375989323) (lf 1044949472826228758) (lf 6375989323) (lf 6375989323)) (lf 1859795) (lf 1144031961552699403))) (node (node (node (lf 4630683653) (lf 131957100052504) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 1117021365884354662) (lf 4228243495) (lf 4228243495)) (node (lf 9076798001593970114710) (lf 1044943976610185258) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079)) (node (node (lf 7600842271574581133446) (lf 125358017265718) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1414164371814629402) (lf 8191291192222633558024) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1585320401054597152) (lf 3342681)) (node (node (lf 1253401) (lf 136354743648314) (lf 1253401) (lf 1253401)) (node (lf 14027382981) (lf 828753600833699860) (lf 14027382981) (lf 14027382981)) (lf 131407411765419) (lf 100064886734902)) (node (node (lf 14966841503) (lf 1144042962440667220) (lf 14966841503) (lf 14966841503)) (node (lf 1513262256791076880) (lf 127555698114586) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16712130791) (lf 136355146457208))) (node (node (node (lf 1122439) (lf 15301296156) (lf 1122439) (lf 1122439)) (node (lf 131953275027600) (lf 7010429355525432049672) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232909840411) (lf 127557308907600) (lf 52232909840411) (lf 52232909840411)) (lf 3424553)) (node (node (lf 14027071633) (lf 9371909859828724056118) (lf 14027071633) (lf 14027071633)) (node (lf 1144019320927797406) (lf 666609716570521612) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15772442787) (lf 3482023)) (node (node (lf 101715094462601) (lf 1008923977966157910) (lf 101715094462601) (lf 101715094462601)) (node (lf 1663051) (lf 6051252714582900473878) (lf 1663051) (lf 1663051)) (lf 140203907735759) (lf 13691347002)) (node (node (lf 2617548835) (lf 131956697907286) (lf 2617548835) (lf 2617548835)) (node (lf 16174948497) (lf 909828290536620064) (lf 16174948497) (lf 16174948497)) (lf 16712122600) (lf 7896026202248525037592)))) (node (node (node (node (lf 286731) (lf 8265096191712208519192) (lf 286731) (lf 286731)) (node (lf 100617059360931) (lf 9150621008329054142554) (lf 100617059360931) (lf 100617059360931)) (node (lf 1531272257522515988) (lf 127555161325604) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3318163)) (node (node (lf 1155085) (lf 125359358738460) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 8191075019440519381000) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195735) (lf 8191291221909447508030) (lf 123710025195735) (lf 123710025195735)) (lf 3178821)) (node (node (lf 10182981044251920580612) (lf 1144042960427401270) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 178125514752004) (lf 96766419206156) (lf 178125514752004) (lf 178125514752004)) (lf 131407277777063) (lf 83571943637016)) (node (node (lf 119857371897994) (lf 1117019165116268646) (lf 119857371897994) (lf 119857371897994)) (node (lf 114912724033677) (lf 127555161210902) (lf 114912724033677) (lf 114912724033677)) (lf 132507124957360) (lf 131955623518292))) (node (node (node (lf 1597579) (lf 8486511163792654336024) (lf 1597579) (lf 1597579)) (node (lf 1053937981793255562) (lf 1117024664016584800) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 122609976631495) (lf 999900283486847014) (lf 122609976631495) (lf 122609976631495)) (lf 3244303)) (node (node (lf 1302673) (lf 112162400321590) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925158) (lf 855785093397463048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8265145767599913156766) (lf 1071984268622544976) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211601)) (node (node (lf 100615582834835) (lf 1035945568885194810) (lf 100615582834835) (lf 100615582834835)) (node (lf 125907840311429) (lf 7010456383720266088468) (lf 125907840311429) (lf 125907840311429)) (lf 132506789404901) (lf 1116976279800709144)) (node (node (lf 4228112407) (lf 1053965472334872660) (lf 4228112407) (lf 4228112407)) (node (lf 7449862223) (lf 6051252716781923729434) (lf 7449862223) (lf 7449862223)) (lf 2023543) (lf 1144034161180262490))) (node (node (node (lf 11074084997) (lf 1144046256949018648) (lf 11074084997) (lf 11074084997)) (node (lf 11879702695) (lf 136355549888632) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 15570763952) (lf 66526963769431) (lf 66526963769431)) (lf 3244315)) (node (node (lf 5435957261) (lf 1144026467752984630) (lf 5435957261) (lf 5435957261)) (node (lf 8523341883) (lf 5682263784414951669772) (lf 8523341883) (lf 8523341883)) (lf 123709957996704) (lf 3244383)) (node (node (lf 18143619768329) (lf 16108044346) (lf 18143619768329) (lf 18143619768329)) (node (lf 14027382921) (lf 127555161194516) (lf 14027382921) (lf 14027382921)) (lf 130857655943338) (lf 981884783385329718)) (node (node (lf 6509830173) (lf 1026940576169934934) (lf 6509830173) (lf 6509830173)) (node (lf 123709085573325) (lf 738678305724858400) (lf 123709085573325) (lf 123709085573325)) (lf 17114783959) (lf 1144050654123114616))) (node (node (node (lf 1122313) (lf 139646432919580) (lf 1122313) (lf 1122313)) (node (lf 1466531) (lf 6124994647185017716744) (lf 1466531) (lf 1466531)) (node (lf 122610245066907) (lf 104465953390654) (lf 122610245066907) (lf 122610245066907)) (lf 3391789)) (node (node (lf 1543675923) (lf 1026943872557383734) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 6051225687487578062860) (lf 4765294659) (lf 4765294659)) (lf 125909316706469) (lf 3408249)) (node (node (lf 101715631349897) (lf 1117010369023246422) (lf 101715631349897) (lf 101715631349897)) (node (lf 120410416455883) (lf 7010483406417541988374) (lf 120410416455883) (lf 120410416455883)) (lf 131407411994799) (lf 119856096297018)) (node (node (lf 11476967587) (lf 1080990368768245846) (lf 11476967587) (lf 11476967587)) (node (lf 5839167571) (lf 7674701306558673305632) (lf 5839167571) (lf 5839167571)) (lf 16712007864) (lf 1080963976328036376)))) (node (node (node (node (lf 548899) (lf 1080980469002698776) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 1144042962843320410) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295908548) (lf 765703202024013862) (lf 14295908548) (lf 14295908548)) (lf 3547567)) (node (node (lf 918813498284261508) (lf 1117015860944044060) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015777091751) (lf 792724803009429512) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202833862871) (lf 1044957172092092478) (lf 140202833862871) (lf 140202833862871)) (lf 3342661)) (node (node (lf 10268876933) (lf 123158993305658) (lf 10268876933) (lf 10268876933)) (node (lf 15369543875) (lf 127555697999884) (lf 15369543875) (lf 15369543875)) (lf 131407143526567) (lf 83572212318232)) (node (node (lf 18143888236557) (lf 136355549642872) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713499443340) (lf 127555698081814) (lf 112713499443340) (lf 112713499443340)) (lf 974931) (lf 1008923973335646294))) (node (node (node (lf 7158066364012550996100) (lf 9371954879332323426328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352293) (lf 1117019166726881382) (lf 352293) (lf 352293)) (node (lf 122609976533143) (lf 1044939578295173158) (lf 122609976533143) (lf 122609976533143)) (lf 3178773)) (node (node (lf 1433739) (lf 1008906378532044854) (lf 1433739) (lf 1433739)) (node (lf 9076653868811560468630) (lf 127555697967112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9371950412022486253726) (lf 3391829)) (node (node (lf 118209782161559) (lf 131956025802810) (lf 118209782161559) (lf 118209782161559)) (node (lf 12027664488512300269574) (lf 6125039689778361270292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16712016103) (lf 9328607260)) (node (node (lf 10805829783) (lf 1035953272848695380) (lf 10805829783) (lf 10805829783)) (node (lf 16040730831) (lf 7010483408616565243930) (lf 16040730831) (lf 16040730831)) (lf 8121147447) (lf 1117015862219309152))) (node (node (node (lf 13221601413) (lf 1008906378532012060) (lf 13221601413) (lf 13221601413)) (node (lf 12819226795) (lf 5682227753418909384712) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332377) (lf 999903582692819006) (lf 53332287332377) (lf 53332287332377)) (lf 3490077)) (node (node (lf 9731940489) (lf 1080980471015964726) (lf 9731940489) (lf 9731940489)) (node (lf 69823216672815) (lf 6272559594774731063308) (lf 69823216672815) (lf 69823216672815)) (lf 15504023779) (lf 3408225)) (node (node (lf 48930482233365) (lf 963886882180743252) (lf 48930482233365) (lf 48930482233365)) (node (lf 15637979273) (lf 1044939577087213588) (lf 15637979273) (lf 15637979273)) (lf 13503584176538181550126) (lf 125356540485686)) (node (node (lf 123705863905425) (lf 1026943874704867414) (lf 123705863905425) (lf 123705863905425)) (node (lf 15101206733) (lf 7231871362397781671968) (lf 15101206733) (lf 15101206733)) (lf 16577650871) (lf 125354526343192))) (node (node (node (lf 10268778629) (lf 139651667968028) (lf 10268778629) (lf 10268778629)) (node (lf 1515699) (lf 7674521149379438624776) (lf 1515699) (lf 1515699)) (node (lf 122060489244826) (lf 127556906319946) (lf 122060489244826) (lf 122060489244826)) (lf 3522871)) (node (node (lf 10403094675) (lf 9150593966940080570422) (lf 10403094675) (lf 10403094675)) (node (lf 13624713411) (lf 7305604284502109274124) (lf 13624713411) (lf 13624713411)) (lf 1044961022799544484) (lf 3506553)) (node (node (lf 828746454143238280) (lf 1117012568046501978) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 129207314784459) (lf 792723704437309462) (lf 129207314784459) (lf 129207314784459)) (lf 140203773452463) (lf 136348502523962)) (node (node (lf 12013854883) (lf 1117021364810612822) (lf 12013854883) (lf 12013854883)) (node (lf 14698586323) (lf 7674728328156437577760) (lf 14698586323) (lf 14698586323)) (lf 1720444884563640382) (lf 981868287690752024)))) (node (node (node (node (lf 1204357) (lf 1026938372985896984) (lf 1204357) (lf 1204357)) (node (lf 2617548809) (lf 1035953273654001760) (lf 2617548809) (lf 2617548809)) (node (lf 14295793812) (lf 96768164036646) (lf 14295793812) (lf 14295793812)) (lf 3227913)) (node (node (lf 253969) (lf 136354743648284) (lf 253969) (lf 253969)) (node (lf 135802102669463) (lf 8191102041038283653128) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245099727) (lf 8191291226307494019142) (lf 122610245099727) (lf 122610245099727)) (lf 3260743)) (node (node (lf 954846693886673028) (lf 136353133035578) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14295867589) (lf 6124994653782087483412) (lf 14295867589) (lf 14295867589)) (lf 131407143297191) (lf 1008889888475185176)) (node (node (lf 1302559) (lf 1026938377012428884) (lf 1302559) (lf 1302559)) (node (lf 5436465223) (lf 1044939577221431318) (lf 5436465223) (lf 5436465223)) (lf 1666396739890462770) (lf 131955757768790))) (node (node (node (lf 2483101701) (lf 1117018062114979864) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 139653682069630) (lf 1433647) (lf 1433647)) (node (lf 999917328870719638) (lf 96768432472106) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326229)) (node (node (lf 1695879) (lf 131953609621558) (lf 1695879) (lf 1695879)) (node (lf 16711622809) (lf 855758701897170952) (lf 16711622809) (lf 16711622809)) (lf 53332689952801) (lf 3424599)) (node (node (lf 7895918115861830975622) (lf 1117015860944044090) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14430036163) (lf 720657310145576980) (lf 14430036163) (lf 14430036163)) (lf 16712081641) (lf 15704612892)) (node (node (lf 12819095707) (lf 1144039663905783892) (lf 12819095707) (lf 12819095707)) (node (lf 14966972615) (lf 828753601236353050) (lf 14966972615) (lf 14966972615)) (lf 7986798679) (lf 131956831477862))) (node (node (node (lf 73735) (lf 131953609588764) (lf 73735) (lf 73735)) (node (lf 16040583343) (lf 5682263782215928414216) (lf 16040583343) (lf 16040583343)) (node (lf 12691900403601495457816) (lf 999907980739330118) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3162407)) (node (node (lf 10805715081) (lf 1026938374999162934) (lf 10805715081) (lf 10805715081)) (node (lf 139650796011694) (lf 7231790286609372577804) (lf 139650796011694) (lf 139650796011694)) (lf 15772475619) (lf 3424615)) (node (node (lf 84122774184073) (lf 128657089200212) (lf 84122774184073) (lf 84122774184073)) (node (lf 1044949476048404616) (lf 1044949472692011028) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 132507192090799) (lf 1116992772206690358)) (node (node (lf 123156108132496) (lf 9150593984532266614870) (lf 123156108132496) (lf 123156108132496)) (node (lf 123709085556881) (lf 96767761383456) (lf 123709085556881) (lf 123709085556881)) (lf 25233924214) (lf 1116976278524887064))) (node (node (node (lf 106507) (lf 128657088217116) (lf 106507) (lf 106507)) (node (lf 1515669) (lf 5903651732698609958920) (lf 1515669) (lf 1515669)) (node (lf 1826911) (lf 127558248497246) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 12013723795) (lf 131956697645110) (lf 12013723795) (lf 12013723795)) (node (lf 14161600707) (lf 828750301761896460) (lf 14161600707) (lf 14161600707)) (lf 61029808136231) (lf 3416479)) (node (node (lf 50029859676187) (lf 131956429389920) (lf 50029859676187) (lf 50029859676187)) (node (lf 8043708269824413548682) (lf 828753600967917590) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9372026984762365821102) (lf 123158993625184)) (node (node (lf 8338730055520019054755) (lf 1026943874973302874) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430134467) (lf 999887084515426336) (lf 14430134467) (lf 14430134467)) (lf 140203773386943) (lf 131951596355608))))) (node (node (node (node (node (lf 548869) (lf 131955086786584) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1117018066544164954) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 101166882258980) (lf 1744981) (lf 1744981)) (lf 1148553160883421374)) (node (node (lf 1269899) (lf 125358687567900) (lf 1269899) (lf 1269899)) (node (lf 34638307581975) (lf 7010483398720960593928) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 8191246185913173721150) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506497)) (node (node (lf 1220629) (lf 9371981917422762115126) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 747674509863337996) (lf 1613893) (lf 1613893)) (lf 128108608643239) (lf 3506559)) (node (node (lf 120407194820755) (lf 136354744336504) (lf 120407194820755) (lf 120407194820755)) (node (lf 114912724082885) (lf 936845489583292438) (lf 114912724082885) (lf 114912724082885)) (lf 132507191877809) (lf 963886877550231636))) (node (node (node (lf 1597575) (lf 9371909843336049639448) (lf 1597575) (lf 1597575)) (node (lf 10994520702000933650442) (lf 9371981940512506298464) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 52232641372183) (lf 909828290939273254) (lf 52232641372183) (lf 52232641372183)) (lf 3326221)) (node (node (lf 81605370723245044590002182) (lf 16108044316) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505322647) (lf 96766150770696) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202699579599) (lf 127556905533514) (lf 140202699579599) (lf 140202699579599)) (lf 3244363)) (node (node (lf 84023517546404981246148614) (lf 1117009263874179130) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15369543813) (lf 6051225691885624573972) (lf 15369543813) (lf 15369543813)) (lf 9076843046387410583718) (lf 131951596986392)) (node (node (lf 2080595991) (lf 9150566961834990714964) (lf 2080595991) (lf 2080595991)) (node (lf 7449731147) (lf 999881586957287446) (lf 7449731147) (lf 7449731147)) (lf 1859763) (lf 1144031962425442390))) (node (node (node (lf 4630814725) (lf 1117021360649863192) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 1117024664419237990) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 104465954111550) (lf 53332287348821) (lf 53332287348821)) (lf 3293463)) (node (node (lf 1187857) (lf 128656552149046) (lf 1187857) (lf 1187857)) (node (lf 1414164371814563866) (lf 999873890375893000) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 123710025113761) (lf 3391835)) (node (node (lf 18143619768341) (lf 139653278580794) (lf 18143619768341) (lf 18143619768341)) (node (lf 15637995717) (lf 1044926382947483668) (lf 15637995717) (lf 15637995717)) (lf 129207851638955) (lf 954863185621057590)) (node (node (lf 1318945) (lf 1117024663211278420) (lf 1318945) (lf 1318945)) (node (lf 184723389923344) (lf 1044943975536443418) (lf 184723389923344) (lf 184723389923344)) (lf 16712130775) (lf 136355549077624))) (node (node (node (lf 1237127) (lf 15703949340) (lf 1237127) (lf 1237127)) (node (lf 16107577488) (lf 666607517547266056) (lf 16107577488) (lf 16107577488)) (node (lf 1558297154224275530) (lf 122057602613336) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457321)) (node (node (lf 14027202705) (lf 1026940574022451254) (lf 14027202705) (lf 14027202705)) (node (lf 2621502) (lf 8191020978444014092300) (lf 2621502) (lf 2621502)) (lf 8634112179769926238370) (lf 3391859)) (node (node (lf 88520954912905) (lf 125358688534614) (lf 88520954912905) (lf 88520954912905)) (node (lf 1486230763019452426) (lf 6125039690877872898070) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 140203907735727) (lf 116557292929082)) (node (node (lf 2885984291) (lf 1117018066275729494) (lf 2885984291) (lf 2885984291)) (node (lf 132506252353681) (lf 101165807894560) (lf 132506252353681) (lf 132506252353681)) (lf 136905708339384) (lf 8264961083723387158552)))) (node (node (node (node (lf 548875) (lf 1026937273474252824) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 9371981937213971415130) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531270608053633044) (lf 101166076330020) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3350935)) (node (node (lf 9887580933094851559428) (lf 1035951066443415580) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11437512784544503480342) (lf 1044923083607244808) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140202833862875) (lf 1044949475510583358) (lf 140202833862875) (lf 140202833862875)) (lf 3195205)) (node (node (lf 10268876947) (lf 1117024661198012470) (lf 10268876947) (lf 10268876947)) (node (lf 1459212463387459588) (lf 127555161128972) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 135805324288199) (lf 83572212072472)) (node (node (lf 119857170497674) (lf 16108044492) (lf 119857170497674) (lf 119857170497674)) (node (lf 114362968260804) (lf 855785094336987158) (lf 114362968260804) (lf 114362968260804)) (lf 1085498367650955440) (lf 1117009264881107028))) (node (node (node (lf 1335443) (lf 1053965468308340760) (lf 1335443) (lf 1335443)) (node (lf 128654538793098) (lf 1144046261780856928) (lf 128654538793098) (lf 128654538793098)) (node (lf 122609976631447) (lf 127555698212902) (lf 122609976631447) (lf 122609976631447)) (lf 3260687)) (node (node (lf 1433745) (lf 954863182198292534) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925142) (lf 891813890416492552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9371954918371161194654) (lf 127558247759960) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3244369)) (node (node (lf 118207768879251) (lf 128657222451258) (lf 118207768879251) (lf 118207768879251)) (node (lf 125908377182341) (lf 693635712381304852) (lf 125908377182341) (lf 125908377182341)) (lf 15638257893) (lf 1143997877296545816)) (node (node (lf 6375596055) (lf 1080987070099095636) (lf 6375596055) (lf 6375596055)) (node (lf 14027448523) (lf 6125039693076896153626) (lf 14027448523) (lf 14027448523)) (lf 8523817079) (lf 125359359058016))) (node (node (node (lf 13221568645) (lf 9372062965723380514840) (lf 13221568645) (lf 13221568645)) (node (lf 12819243183) (lf 139654084771966) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348761) (lf 882809992380973118) (lf 53332287348761) (lf 53332287348761)) (lf 3277083)) (node (node (lf 2214731785) (lf 8265096208204882935862) (lf 2214731785) (lf 2214731785)) (node (lf 4228309039) (lf 5903624713299868942348) (lf 4228309039) (lf 4228309039)) (lf 123709957996704) (lf 3277151)) (node (node (lf 48930482233367) (lf 136355146301498) (lf 48930482233367) (lf 48930482233367)) (node (lf 15637995657) (lf 855785094202769428) (lf 15637995657) (lf 15637995657)) (lf 129207784521898) (lf 981884783653765174)) (node (node (lf 6509830169) (lf 8486484176279750525014) (lf 6509830169) (lf 6509830169)) (node (lf 132505178595533) (lf 1044925284241145888) (lf 132505178595533) (lf 132505178595533)) (lf 17114783927) (lf 819738698689249304))) (node (node (node (lf 1140924421) (lf 15302492188) (lf 1140924421) (lf 1140924421)) (node (lf 1466515) (lf 792716006916276232) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 127556101013566) (lf 122610245001371) (lf 122610245001371)) (lf 3359031)) (node (node (lf 1812111379) (lf 8486511180285328752694) (lf 1812111379) (lf 1812111379)) (node (lf 5033730115) (lf 6125012663782550487052) (lf 5033730115) (lf 5033730115)) (lf 128108474179749) (lf 3424633)) (node (node (lf 6789122479188201341064) (lf 125358956970074) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 129206509478091) (lf 720658409657204758) (lf 129206509478091) (lf 129206509478091)) (lf 140203773485263) (lf 123154631229498)) (node (node (lf 12013838499) (lf 9150621006130030886998) (lf 12013838499) (lf 12013838499)) (node (lf 6107603027) (lf 855771896036704288) (lf 6107603027) (lf 6107603027)) (lf 2089087) (lf 9371765728147973521432)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150539907251877609496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1117024663613931610) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295908500) (lf 101166882275366) (lf 14295908500) (lf 14295908500)) (lf 3383707)) (node (node (lf 112159850864778) (lf 1144037459110920220) (lf 112159850864778) (lf 112159850864778)) (node (lf 105015777091735) (lf 828753600028393480) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025162911) (lf 8191291225207982391364) (lf 123710025162911) (lf 123710025162911)) (lf 3162439)) (node (node (lf 117108257235077) (lf 15302492218) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111747289283) (lf 7674737324360576057356) (lf 117111747289283) (lf 117111747289283)) (lf 127008828350631) (lf 112160387719192)) (node (node (lf 15944730714125) (lf 139654084526206) (lf 15944730714125) (lf 15944730714125)) (node (lf 114362968211596) (lf 7305766419586253045782) (lf 114362968211596) (lf 114362968211596)) (lf 974899) (lf 1008923973604081750))) (node (node (node (lf 1089541) (lf 1035953268822163480) (lf 1089541) (lf 1089541)) (node (lf 352269) (lf 1144040764491153510) (lf 352269) (lf 352269)) (node (lf 135804653068439) (lf 999890383050309670) (lf 135804653068439) (lf 135804653068439)) (lf 3195157)) (node (node (lf 1695883) (lf 125356539854902) (lf 1695883) (lf 1695883)) (node (lf 12416639129) (lf 7231979435594699227144) (lf 12416639129) (lf 12416639129)) (lf 1843297) (lf 3424597)) (node (node (lf 118209782145171) (lf 125359358738490) (lf 118209782145171) (lf 118209782145171)) (node (lf 12027736546106338197510) (lf 828750302298767380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 136905372803301) (lf 116557292929052)) (node (node (lf 12819112095) (lf 128658163007572) (lf 12819112095) (lf 12819112095)) (node (lf 13893198023) (lf 7305631313796454940698) (lf 13893198023) (lf 13893198023)) (lf 8523800679) (lf 126459139121254))) (node (node (node (lf 11074183301) (lf 125356539822108) (lf 11074183301) (lf 11074183301)) (node (lf 16040452267) (lf 5903588682303826657288) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865689) (lf 127556100948030) (lf 66526426865689) (lf 66526426865689)) (lf 3211553)) (node (node (lf 10805715085) (lf 9150539923744552026166) (lf 10805715085) (lf 10805715085)) (node (lf 140200551833775) (lf 792714907673067532) (lf 140200551833775) (lf 140200551833775)) (lf 15772459235) (lf 3440993)) (node (node (lf 48929945329673) (lf 981901280690258004) (lf 48929945329673) (lf 48929945329673)) (node (lf 15638077577) (lf 8781505944386189901844) (lf 15638077577) (lf 15638077577)) (lf 132507192090855) (lf 125356540518454)) (node (node (lf 88521290481808) (lf 8486511197877514797142) (lf 88521290481808) (lf 88521290481808)) (node (lf 16174948557) (lf 747685504979615776) (lf 16174948557) (lf 16174948557)) (lf 9372063017957162926262) (lf 1035911484024258584))) (node (node (node (lf 10268844169) (lf 963886874261880860) (lf 10268844169) (lf 10268844169)) (node (lf 1466533) (lf 675614716802023432) (lf 1466533) (lf 1466533)) (node (lf 122060489179290) (lf 127557308973136) (lf 122060489179290) (lf 122060489179290)) (lf 3359035)) (node (node (lf 12013707411) (lf 9371954895824997842998) (lf 12013707411) (lf 12013707411)) (node (lf 14161584323) (lf 693631314334793740) (lf 14161584323) (lf 14161584323)) (lf 125909249589412) (lf 3539321)) (node (node (lf 828750302635278472) (lf 1144034165810774106) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 129206509461699) (lf 738672808166719510) (lf 129206509461699) (lf 129206509461699)) (lf 9372026984762366017742) (lf 136348770959418)) (node (node (lf 15235080355) (lf 1117024663345496150) (lf 15235080355) (lf 15235080355)) (node (lf 14295916739) (lf 882793493800976416) (lf 14295916739) (lf 14295916739)) (lf 1720444884563509310) (lf 125354526588952)))) (node (node (node (node (lf 1335429) (lf 8486466127796380549144) (lf 1335429) (lf 1335429)) (node (lf 19864535076) (lf 131956697989216) (lf 19864535076) (lf 19864535076)) (node (lf 1761367) (lf 127555161341990) (lf 1761367) (lf 1761367)) (lf 3260681)) (node (node (lf 385041) (lf 139653278580764) (lf 385041) (lf 385041)) (node (lf 105015642841239) (lf 765686709349597192) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202699612375) (lf 1044949476047454278) (lf 140202699612375) (lf 140202699612375)) (lf 3293511)) (node (node (lf 1237015) (lf 139651667968058) (lf 1237015) (lf 1237015)) (node (lf 15369609413) (lf 828744804740546580) (lf 15369609413) (lf 15369609413)) (lf 135805189808295) (lf 125354527219736)) (node (node (lf 2214846491) (lf 1053959974776651860) (lf 2214846491) (lf 2214846491)) (node (lf 6376005711) (lf 1044943975268007958) (lf 6376005711) (lf 6376005711)) (lf 2023651) (lf 1117010364392734806))) (node (node (node (lf 4630585349) (lf 1144039659879251992) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 136355549839480) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951382) (lf 127555161374762) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162391)) (node (node (lf 1433759) (lf 1116992771199549494) (lf 1433759) (lf 1433759)) (node (lf 136351858475160) (lf 8191210127429340741640) (lf 136351858475160) (lf 136351858475160)) (lf 53332287299617) (lf 3490135)) (node (node (lf 7896026202252887867526) (lf 1144037459110920250) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14430101703) (lf 8191075026037589147668) (lf 14430101703) (lf 14430101703)) (lf 1117024664621465828) (lf 136348770959388)) (node (node (lf 14966579355) (lf 9150621005030519259220) (lf 14966579355) (lf 14966579355)) (node (lf 16040714439) (lf 855780696558911514) (lf 16040714439) (lf 16040714439)) (lf 7986798647) (lf 1117019160485757030))) (node (node (node (lf 188423) (lf 1116992771199516700) (lf 188423) (lf 188423)) (node (lf 11879694480) (lf 5903624711100845686792) (lf 11879694480) (lf 11879694480)) (node (lf 12691900407449987498008) (lf 127556637818950) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3227943)) (node (node (lf 11879456905) (lf 8486466144289054965814) (lf 11879456905) (lf 11879456905)) (node (lf 139650796011678) (lf 7305577262904345001996) (lf 139650796011678) (lf 139650796011678)) (lf 15504007363) (lf 3285391)) (node (node (lf 101715094462613) (lf 131955624083540) (lf 101715094462613) (lf 101715094462613)) (node (lf 127556637982856) (lf 8781587009179482718228) (lf 127556637982856) (lf 127556637982856)) (lf 140203907735783) (lf 1116992772475125814)) (node (node (lf 1008894837821472912) (lf 9371954913417183887446) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 132505178579089) (lf 127555161292832) (lf 132505178579089) (lf 132505178579089)) (lf 206716307161176) (lf 1143997876691763224))) (node (node (node (lf 221195) (lf 131955623100444) (lf 221195) (lf 221195)) (node (lf 12416491669) (lf 7010456377123196321800) (lf 12416491669) (lf 12416491669)) (node (lf 53332690034775) (lf 130857454469230) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 14161207443) (lf 1117018064128245814) (lf 14161207443) (lf 14161207443)) (node (lf 15235342531) (lf 7010483400919983849484) (lf 15235342531) (lf 15235342531)) (lf 13208400238163494748198) (lf 3359103)) (node (node (lf 50031738724379) (lf 1117015866581385312) (lf 50031738724379) (lf 50031738724379)) (node (lf 8634004080183119200394) (lf 747680007421476886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372026984762097385646) (lf 15302492299)) (node (node (lf 1351717) (lf 8486511200076538052698) (lf 1351717) (lf 1351717)) (node (lf 14430134419) (lf 127554086961184) (lf 14430134419) (lf 14430134419)) (lf 140204243271902) (lf 1116976278525132824))))))
set_option maxRecDepth 524288 in
private def p26579 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ae636d86b88cab1b6c32a467f8cfe1b8a368c67f0da51b1633f86c48d6719fc35946958cfe1a52367c6d10dc11b0e36f86ce8d1f1b7c361465b8dbe196a304c6fb0c11182e37d868e802f182c00b46098c12005a6a7c0f100be353a0c0c19f0301376606a80491a9935d60328d749a6317146984dd78b8e17a2685c0891a1534360448d0c9a0b0224682437d81160df204cc0850131084e034821286ff022c1bf438381160e0a10dc0690435085e0348216842b01a410a421980d20862115c089045508b6044822c845f02241174ccd81123332118c089046104ee033813a8283019c0a0414380ce050a04ac0850129025e0428096827f019c09f413d80ce04f20c5c087031506260438188831f021c0c745318b8a14c26b9c25d1ae5375603381b502c604ea330c1b500ce056c330418180fe03bc0c981809ba7138c01a4dd1836a075a049c0850125373e2e385e49b5f019c0da81611b5d33962638ce49b9b014c6e5c08501ae024a1a1c06b068537260dc84b49b8f0fec23c4dc58ab21812354c67f0d5134060268d0080f3012c03c4dc387ae0e3a6e0c0ed028e048a6dfc031066136f604381bf1b6536ee0da80c49b7307ac1024ccf86821102334c669044d18be0448cce814f18bc0534db7809a33726dac0e7076203126d9c0e707660312428c2d110a136be6d7813a9b630584033813d1b5f00746ba407982ba01e231dc6df0c7536b60408d6a9b571a5c30c4da98d321a9637d86a49ab3022412580c48703022c1c0469b81c60762245c5f1091518b60538d59024918a605386290c5a1be437486190d3601cc0038334870b022c1c24da780d209340624da58736017417883369b47017419b46338c66029a6d0c27f055d367e02e814d0249367630e86ae8dcf18a4053459d8dfa1b9c2ce4d9b856e0aba6ccc05d007e01ca6cbc4bd079136562c482629b2709442c046918dd21a426c8c58519a91a8633f86a09b1f1614132462b8c56029a6c6c2510b15362e37282ea9aa307ac6a84d898c3a18926c3c3f108fe11a26c2c47f144534ee0348d3a9b07087c33386f29b030b3417346798dfa19e26bfc6b30cfe189a6bec0d904bd359e04280d91acd1b9637786848ccf1b943334d41814e350403945df87de115c2ef46138c261ae269dc24d1a7535ee68384c29a5f16bc2ee47018e061b1e37e86c68cef19dc3808d2e8ddf1bc437746318c62029a35fc6bf0db61c1a35ac6fd0d69185e17386170ced35e62dc84830bed35de06b8d548dff1c0437f8d2a8c6f18dc37d861a9aeb03740b080789ae70ed40624d71878212c26b7c0d51ac534fe05680b31a7d352e03381c1052e04ea334c0a71a9619a26b6c1e909fa082a32fc6e90cbd1876374861c9ad7017c0538d59025535a638086768c471bec3114d6780a6024a6b2c6fb0cd1358e04280490125183e35080a70c1e18ca6b0c62d014d357e374869a8cc7198c368869e9abb0bc4213833a9ab7022c1d780c49aaf355c05346438dd2190a6acc6430dd218b26abc62f0a1e048a6aac0851a7d18fe37c863e9aa7029c6a0cd410c31354612c8069052a084a327c6df0c9d353e0d381228cbb1be432e4d4d80ca01e2325c6fb0c951a5e37c86969a971bec315418d810e06326a4c0ad04bd1986079813a8c8b191436f86609a8f18fc37c86189a8b1bec31b4d438112350a679c08b19e5183630686629a8709541174191810e03ec0c84d418df218a269fc05101250b9605680af05c934f603482591a7707ac1094d3980d209640f582149a6f16bc2fa8cc5998a176a69ac3230829331e043819085bf16bc66342dd85be02fc16e4d338abe180233ac31d0829185630a867483eb07d40fb85aa9a6314d42f245df881a1ae42ef86138c261bd2697c68105d134b609a82b0833705fc0cd4d2b8b5e17da308c6ef0c221a141734d29818612ca693c5c9057217a2692c68705d1185e30b86809a4716ec2fb4d2185d20a3468fc6810cdf1c043374d1d8a7a162a68dc6b50dfa1b5235bc1210519194e32986f10d6d34662e186008a6314c42f24d1781c6097a68ac53d0bc9344e3088673051934462d58d0f805e00c42734d0d84aa08aa685c253045934261ba838e9a0f1bbc37886d69a0b07b41154d03886a10b40824d0180ca037c03c444385f6110a67fc08b076e0bec1c24cfd877a070c21a84ac99f702c406081d899ef338c67b84408003001c0028001073a109419a812519f31a74287c6df0c891416282850f0b5533de0dc8ce30b9a12c267ac0b7017a00d20f7c1ef03e216aa679c3b9070933c603585e50b8a171c1a14cef81ba06d40b081d699db162c2c9825119d70f040624ce981f21012673c59f0b4a10fa672c3b319c706e42564ce18b8a17aa66fc2790b55337606e806502da01e266dc15b01e604720f0c0ab017207720edc1e1015a076a66cc5c30bd1335e05f81dc99ab038c1324cd384a215fa221c08b076e0df221ec4430b4210f2257c08b05ea334a255c4af018212aa669c387075e0df2668c203040200d2667c257045d33360f9822a999716a42d081bb037a0aba664c3d107c60312663c5dd0bea33163758cc38e021bfa660c5b308a2177a0c5c103031532fe65f89af0892276a65fc44d08a6268265ec5b50bbd32ee1fb83f9006932e613482cb058532de23f8cb587e2119a659c209043d) (q (ReplayFast.packedGroup 6 0xb3e309840c82fb1cd40be8029016604ec0af81630e8a050c05a80850056021c15e877704260b6c16781cd0ede38dc3bd82d10c1e1986596819915e5183e0c9819515b50b3e04280870c1e1dbc71b877b05a20b3a307c0850c1e198459e870b832e2c0a330c4530ed23a9c18e87648c1f02d40548087175e08245d88bbb0ee614cc13242cf95fe2ed40cb8b3882fb1d1401480b30276050c05a82db01160214043860f1e2605f416783fb08f60b4424f877a8c1f1d140598029028602d416d80a9010a021c33081dd1c6e1dec1688bc31622065c5a7417d810a3c4c16782cb02fa1db2167cb11032a2f820becf1302fa1c2c20f808b010a01ec16782d10ef638dc3b781cd15fa2f940cb8465166e2fa40ae8435150a2f8c06482f10746183c19a4f13810e2ecc5e181cd05960b443b78e370ef53c4612981f304293c3e1268f0c83f307e40fd85aa9e1b07ac10a4f0b896602b41f44f09874e0bc427e833a9e0f13f419c4f0581e218b2781cecb0709326604183a50d452fe625c848897ef2fdc25c84bf17f12fde64c84bd17ed3c060718eff836e031277ec58904c13bee0718ef98372031277bc24b1a093bd60188ed9197604726f4c0dd1bd11bfe37f86ea9de70cf401a4ee980ce3ba26cfc2bf0b8e367a778ce6f06693bbe572815115951c0638084689ddb117c775c6c50c413ba6035843c851f039406b8ae285130a242cb828e9b3f06dc16d8d9f015e077a773c25905b537ce0228df29dcb152c67f4ee38812116a31bc4090c6e01ca770c101198e127c16e46378c6e042a76fc1b705b53b7605782da8c5b017c3164edb80b600d26cfc2db05ba09746cf4ed989be3b5e2e985aa9dab06ec07d814284cf06f412a82da84c3099c05782609da708246104ed187da111c2064ecf89863b3636987068bcf172429b85e69d970fec23a4ec9863a1072763c3230a7610542d284f09d8b0fd433a4ec387ea1052760c2571a093afe13e85e89d7b171c75b4ebb8bca3ae62cf84f29d6f0af42f44eb58902130a759c3f5082d3ac61fa841a858f0b341634eaf8a7213c2750c5af09ae0dd42398ea10a913ab609a84458baa1112755c5d5055d3aa61918ea787e61062752c32308393a8e1f084d09d43154423e85f29d3f0fcc20b4e9d8652107274dc26b05053a6619484f69d2f03d40c44e9587b61342749c5d5026a0aba748c4d70a913a3e1ba84728daf136c01a46d58b5e176a2cac6d50dae1ad4377840d0b2a176a746c4db09b200d2745c56701893a262d985db1d0f1b941744e8587b61322741c3e109913a0612e857a9cff11dc2d08603037a39826b4c345082919466b486509cfb135c2794e7b8dde176a73cc3bb0af539de2e686069ceb021406b80c487030e041c282f5072d37960728de48dc7017c21386e319f204aa739c4dd0a9139c601f83371cdf36ac0394e6d849e3652735c0490129127624e83fb08e511b60dd80fb0311062e236818a9cd304040c44e6782f204ea732c0f51cc706cc0c44e618312063408184729cbf06840768425024a117436286489bf3038c6fc4e5d836a077a72dc0e704c9374e2728dd29cb309447254e57806203dc07c83430a33144c28c85aa9cab06dc7274e5389ce16aa728c1451c9f038c0eb4e4d817e075a725c58704c939262e785fe9c8f12542644e4581c6075c05f825e85ff0bfc17e85aa8cd3020412082c10cd1390e1f984149c8315942ff4e3f87de119a6a4c0bf1a9138f606f825e9b2b039c6ca4e3b877a0d0a71cc03900e538de2e684950c0538d60398d899b12023a6fcc1b51bf138ce00280729c63070c09d4e2f9a3e0b9a716c56f0bfd38ae2a7873c9c5305946a58e27803a3532712c4d709e1388e0e0824f1bdd38862ac854c9be3012c6f84e1f84a2097a70ec2511b1d36ee0338dba9c37093c68b4e198c3201ca70bc03d00e538560e282da9c27093c0e28db29c2307146754e0f8afe15f426e854e9c1b0fcc33a4e0b897e0f12704c2ed0669381e2ad80c49c0b093c12f4e0381e6050a6b9c1c100ce35ca153c1d1011e188c32b4015802a0cda14fc2a7053e16aa675c25d19d5380626b854e9bff18e43124dfd897e07426fdc50b068537e60b181d69bef07bc1024df5884e04aa6f9c409021537c60b58d4c9bdf0a5c16d4de79bce0b6a6f6c5fd05b90bce17983429bd7107c27d83429bd301346a64de784ba17fa6f2c4c703b9378e1d883429bc317342ff4ddf81e604ea6eec3e10b25376e1eb85929b831aac1e24db58c3a01ca1c6c0db071a025217cc2f905ee16aa6d1c5cd1b3f12542ff4d9781ba35b60b38d5d8096353237ec14d1a9d1bee06d80928567014c04942ab8556168c15946638cc60cda37cc0d703ad1bc606883c48dd30e7c6cb448b875a122a373c0631ad91b8e1d28d5c8dc306846e046df80d636d236ec1a11b3d1b6e1ce8da280e70174039418380fe060a0c2c07f03090cde031833686cf020c1b3433580c60cd219dc06306750ce6031833884170184105412b80be04aa092c05f0249049e02f81268253017c094412380be048a047c07d011d089e040822686d3020c1b4407980ce01e236cc6f10db91af637886bc8ce71bc433946658de21992336c6fd0cd9005e37480168c731ba431c46a38df21b9a345c6f90d451a2634586888cfb1a2c33e46d38db61b62364c6db0d91) (ReplayFast.packedGroup 6 0xc34305861a8b8b2a4405c871d0156077c3a885c515021e542f280bb0156019c29e853504ca1c845c4814d17b91c8605580bb04ca01a43908c1c95032a4405c871d0156077c3a885c500d2019c5d38c3717fa053465785350e411d462e280bb0156019456387950bca14f41328aa68e3b1c743a84a6d87da102a3a8c5c5057a31e238ec2bd1e6d171603380650b8a0af40f081768b8b29b43a885c515220f0c03580650e3a2a040a88a9d0e412a462e482b91e392a0605c80ab03be02ec0338b7116d21e5468a82648e3b12fc0ac871c8ea329b42e283c3017202ac035806700ca2a4415e82b903be2a0453584bf0ea22a7629a83609523019479b8ab2950329b42e280b9015601940ef8a810e3a12fc54282b90e4214d47924a81817202ac0ef85c5078602ec0358065029e0d8429e8265150529b62e283c3017202ac035806900ce019454882bd03be0d8429e8a9d155229b40a78a80955301a4033815102b22d9a54ec0ab0176099405c81df00d21c7425f8bd0952301a479b8c2c8bd30bb473845c58b8a0af42f44a75843a2a9a2f4c5e90f2a29d468a8726951302f405c806b00ce12cc79c84b094eb02e405581df0b8a019c03282b914ea2a345448a7715862a2c7938287157a2a9c7368ac8951302e405581df14ea2a340338a89029a054c10e8b2304fe2a42544ca8d00ce2dbc0a48b3d04fe08745484a7580d2019c53a815102ae056458d8b6704fe08745b24a758176019c0328a89029e29d453d8d9514dd2a2605d806515122a3c6ca8a829523019c0328b77152205345e64a9b82ae2d0a530ca6f02962982546c06900ce019454d8b7f029a2f5a53cc06b00ce0fcc2204795817a02e42e38f348bd317a465480bb195e365463345e980ce17a43ca8ba28f63182c185479580ce02ec5d58d9517151d463a882090f611c8639087108bd301ac2f48425193a01ac05d8ca31b2a31722f4c06700d610f42e280bb01721e542f48a9d15522a3438d82bb05c629e43a54a8d817202ac0328145039e077c5464aa980ce01ac21e85e90f461e542e280bb01722aa4562871b05760b8c3a582d117352b1605c80ab00ce05140e781df16e12aa6033806b087a17143ca80b901560af40ef871b039e05445fe4a9d80ce01ac21e87a3017602e40348065186e2a745c081510e360aec171874b05a230ca2f4c5c30bd217942ff80bb0156363c033806b087a17146338b8b02a20af438d45e98b8617943018065158a39b455445c59e6e019c035843d00d231e46388b93185a10942f485c50b921e64104874a9e730fec2204f37817a02e42f48dd71e6b170c2594f339562053c5384f31828e29c2797cf2f029a054c58f4f2f966e05245b54cb1841619140954a7980ce019453c8287157d30ee61d8ca309fa32c2796c0bb017201a403382e105553cae1688d231e530b9c384c6890e113c9e0e787509e4b01945474f2380d601a42af85288e4308243904f2185961c4a725c0bb0156392a78fc21d180d3c76034806704d60ac278dc4d50a4d3c6630f869d066a001c0394f178a8a151c2904d1f9a3e0ba278ac5a50b5207f2789c887089a2232760c021004e00b40198ebd99761062753c2f506f938ae2e786009bc707d41094dc788ca06126dfc1a701e204aa6b4c3030b5534ce0ad813c9a4308fc1054d1381fe10c40a14ccf835a04aa620ce870bc12f961dd854106060dfa5f1c46d087d2f0e24a84c907e635a421d467b8cf61b242344bbb827a0ad25dac069042a00ac0624bb18abe2d3e2e585fe965b0fcc595c5d50b552c461af8de306c52bfe26b8e011d821522579c37507291db626a876c8f9b175421d47ab8902119a3c0c315064e00d23bfc01d1b7d1dee16882e88ee7015404c476f8212183a3b6c52f09e11da62e58d328ec70f542684749811602143a447538aae16323a7cb371656065456c474987aa0e4a3a2c59509851cfe2e88cce8e772ccc0ca8ad08e73022c04283db07251cd60458087091e11da399c08b01121cd235bc3ef0819134e045808709a517062e086b68c1f0fb4225840c89a70fd423c417d8e72134c0be8029016604ec0a180b505b61ccc39d860f057a1cfa281c5030b551cee6eb873f04d2022c043873b0cfa0b140bf8dc70f551cee04387090e761eac0bf8bc28e77022c04383fb0ce211ec3e6847d1a451cce01480b30276050c399875f1bae183e0b1815f0c1d1ce6269817d005202cc09d81431d7a0b2c3af47358f0238043bf46718116021c1fd849f08f5198604580891c41183e04280870c1e1982269c0b30052050c3a9874909a619c2307c60f1672065c57f467182fa1cec3a785b504d2047c05a80b3010a0b6c1658735051a183c162859d8cf219c2269c0b30052050c3a48e9f02fa02d4042808705b6134c399817f0b3a38dc3b182cd165a2bcc0cc8bb51baa2f0a2cec0b3015207743a244d38596047c269817f010a021c5968af303321cd2269c5b504d2022c044873907de0b2c14686710b3a134c71547659a261c12330c66117691d16399874502fe02140438765165d185630a86f68ecb2ee40cc8af68e9302cc05a82db0e911d6624a84ca8e931d9404580890e921d623b2c029016604ec0af817d010a02241658c41046e2c423abc48108d11d4e04580871b8d1d2670087568e8b1d2422987528e6b16d413482cb1a41))) (q (q (ReplayFast.packedGroup 6 0x40e4224845710410e06228881486d70e4c1c0836b19e540e64cf8451102540de76a8170a06b168420a50339b2e0d6a818c3e106c140be1f08533201540b612782e2a057174c291502985a20b9a813c495176140962e48d14885716e421585f2a0471c242fa50218d4a1ab280fc3dd079a031280ec82b08a2275240ec44d08b2207280dc44d133940662e885ab1c93137c7244dc3863a370a80bc44913bd40567dd8034a027114441a46bf8b720484691842b8d7e10aa808c59b08d11bfe2d786fe9cf735e473d8704a01f016c6fb50038a66400a806c145057d402e1a08358a013157c5d8858d1c26162a167c2cf0bc1401e22b84491035401605386c3090d400e1a085248e0316e41f884850e0217da767cecf0bed40062e38d1493a3120424189d09fff128c1b68476867f129c19f843c9ffb0ee42564ffb877635a41c243d987960f627fcc0330809104608384109fef0bfc1a14ff5816212ca7f9c53b16c93fc61fe8cd09fdf14ec6e74fed8b9618027f5c0c107d13fa61fe8f769fcf051c2614fe587fa16aa7f1c78109e117ae15d85ea9fc30ee41bf4fdf89aa3e027eec56507a6162a7edc25b04253f661a083609faf135427a4f8186823e0276bc4d51dad1d5e1f787569fab33fc21d4fd39366116440c4fd187be0e4a7e7c5af0b6a16c44834fcd87e63dda7e5c0b10959323623f89f697db2fb464684bf17e12fb625d84b917d9322e5f78c8b097a32427b8cf7107293f2606184ac9f8f0bd41bf4fc58b421792794cf290be93cf62428f3c9f873da41688f289f83120c2268c5c9f7f0c0c2784e6d8b9639b27dec2f50705273624089cc9f77174c7dcc4e10b553ede242848113b93ed624289d49f67135429684f09a4b17442d546558caa34927d8c3f500b6015c20d4faf8c2217727bacf750bb53eb61f0858e9f5714f42f64fa9890617ca36bc4f909e60cb436b4d8d9b1a164a6c9cd930b253e9e2e982b09f4b0f6c2664fa387b6162a7d0c5d1068210ea7cfc3d70a66162a68ec3d71a393e760e482ea9f37170c2ff4f998b6217727c7cf8f06fd3e5e02980989ad30c046b44f958892114c4ea4f8f818602c47c74f9381ce097a7c8c3e10b153e3e12f8f869f1b14e42794f8b89aa14b42794f89839a3db27c3c3af077616427c2c3af06fd3e0e510844713cd3e062e885209eff0bec1db837e9efb0d6402783609ef7112444249d9889227627bcc25d0b213dde2e685aa9eeb1bb43638cb69ee707340e4882a9d9b174429544c19d9a13027b8c385075e0e5a7b7c1cd0fb1273624189cc9cf716bc73d4bf785962fda343c68705d50f661ec80c49edb362c2ed4f6b826a10f27b4c5bb05a217d27b3c30307093d861dd82571ec13d962e5852a9ec70c0c17a84f09ec308b401983849ebf0ffc01a4f5d863e1db20c8c1bb03213d6e67485aa9eb30ffc2d54f57890a275a7aac48116cd3d4e37285dc8bbf04242ef4f51817e077a683cd070bc11bfe37f85da9e9f0b344a24f4d87aa13227a5c31f09ed325e1ec8321072d2fde7438cbc97eb0f5c29c831f06b92d6e12b8590967f06cc062480b889a202a59dcb3b097212fc5fb8409167d2cee59d8c9709762fd259dc40916b612ec59d4e678386399a72fc1551cbd19a60d48668821b01140864f1981a23c62785c3b31e152fe61cf8bf89dc3071477046e3835e1b8a72bc3bf1cad3d2607181dc81ab021406a460980c218226e3c1ab1b8d3c1e1d58f069e8f03340474f01849e3c02374c0d30dd1122e0d8848a8dcf090c3734f2580b63c926f7c39b1bdd363e0df8d8e9e8b06fc2944b9380822e4a6c8c2511b2134ce0da8d32978717345e14d2385a2348a6f2c1b91bc938a606f8e288dc3017c3704f4384aa34120c5c1bf031533361298ccc9e83030c1bf4cc18782095c06246138c26330279fc1eb04253cf62dc85f29e77093410c410d88120432314c6290006003c7784f3983d6085a79bc5a905613cd606d80969a430eec12b85450af52ee60f48d2095ef127c765470b95ee1c2c5dc45bd8b7a16cc2dc8a4a99d7174c26a852084cb037c13240d580ca03546754e6b81aa39aa793c04b01e6057408e4f2589de3c8e0f682049e0b0fd423a4e71837e3a5a736c5ab05f23926270803498bb16bc62e4def85de0da2685c1f31a15306e0de82551bdd2e8e5d18c1a9bff0b8472482da9b1f0ee423784b0998b03ec6a5457989c60dcc2a445778aee030c2bc4ca9849a085264ec055012531e6225844f08a226c2638c27b09ed319e1f7840a98bb33142f94c378c221782604c46309592f7620285aa95ef06640c98af68d0f1b4c3434bb78b4216a415a4ba7835e109c0924ba3843a30225c9c1991725182604081e90c112e4e065808e9703168420b47518082032c3a84b7f8b4a106a368c4870da219225bbc5b30bb52dc605d80b905b52d9e37f8d2e96cb170c2f24b01817602ac1324af58a8a08b2563c69d1abe143c6b0800b02492b1626a84f2958716942cf8440956702ec055825e9553135427b452988de331a292c5290b3e14923a8c1990ea12a7654e8bb7032e2c0254ec19903262bd2540c5af0be529f61ba854894f3172c7914a5d85e20da252bc1a71e0929562e68a788f2b1e5452f8a53032a29723cac79514ae065c53e47958332064c52a4751811e37fc08547218bfa0ad238ec03f00e6) (ReplayFast.packedGroup 6 0x458607a8f44a2bf0714256515d84b2378a8adc2d902794566180846b0709455e23c8e7108e545562b48520a2a7014404c515184c231328a7c3290829416e82d80349d6f157c2968eb70b1543061e090c0a29b173425486028c2b0b4c2da90d50c2a34ba8a5c3c1077239ca8a4c5cb0ad2148a86ac20921a9307e5558c1f043a30325d5c1a703562eaa8a3c3f3228b175409a8440a2871204540513d85a609a416151338b6a17722bec3c10af9426626e909895e344f48998af0a2831614690513f8aae39ca89ec19915e12bbe0cc819315dd412e2d0904a9de31094778513b8346034c31951398aee15ec1e08602a26f095c11647af8b7e08243d7513599720b2c30b4b3d8e121dea597c4c901ca132a57ecafd15a52ca65728b2f032a2cf257ecb29032a2cd2578cafd03262bc2899c197176515f612e857c9e673ccc0ac814d172144c68988159029a2e22898ca6f029e2a9a897c219042a0a6c0fa512d81e20492895c1f9045544a61dc8ea6a24f2d8c2138b58a24b07e46865123884a116a890c2f107460cda88fc0ff02853f1e1d78fc6a23b09a4162511b837e06226fec1c302812c5e1d083ab162d31ae1a984d08d2b30941438c6a8c4f1a5431347d7911e073c3eb4c8b81a637f25f6cbed1915446642a8209111d445e0f982530425445679f804d015e3532879d0f3043203fc05f813aa11303ec844511381ba077a44bc3b705f60d0a3efc7df112e072441a47df839e07343ef44f5a1fe11e423a84f505ea3f82888c3ad0aa9443e1ba8478a21b123c23a415f82be442e079813ea213096c10c510783820502882c13502ed440e23f84c29cf7113473d50a1856e09ac8509074a203046420c50ff8b4a11d423c83031fc143f61dc837ca1f724dc16988ec9f0f1374291455b9f0e156c2a450f987fe11027eaccf31fa943de02d8a76a0eb0adc83a50cb8892432c36a50f589fa31ca879c1f5042d429e01d80ef0326033c0c190a700e543c60d7842320fd43be1d48e08a1db0e742128e08a1d7037426850e987460bc419a41fb845e08ac0fd8548a1cf03ec7a24637807618da6fac1af1be9439617690e388120c2a870c4d70a95437e2ac858ca1bb15642a550d38c3e01ca3b2c5b90eca35e2262ca6d21a6131286dc06b00ce10f43a54743859a1d0a3d1c5d50b9e1e8a86cc3650a91435e2a2837e9b0f05fc6c350d584d20a2a214c3ed0851434e18390d187860d6a867c72f09061c6a866c3231d5d05260a48147151d1ece03480670b4e167c15847af84d20b2c145477d8f661ebc035806517ea1df2865c6ed21931ad45364b7f96fe13da6a0c03f1a81431628e85f89e330e7478c4ef1828e3bc27b0c5451ec103560e280d49a6703cc6994ef580663bd26dac14b1b69355e02f8d56958f017c5634a9b843a2a6a778c1a120fd1b760a68f190a1e1b7400980051de10fc686283f0a18f072432945758b9615d430050c587aa231a75bcbb10abe1da42968e130b19240e2e18eb687e3134448183f11dbd23a60db8de687e31254470848f11d20fc423e81c710b60bac34186c708d205fc45d4edf8bfe180c12e8ede9207172c48185c31216071c6c58f98a1873a1c2ee4e8b8aca3a2a329c3ef02121034329819aa183094477d50bf891e133285ec1cd0985364e6c9858a95632d445588149172142ee2a58ccd0a5542e6042808b072942de043808b08f142d609b8ac2a16704dc158505ba0a2416a858c12d056142be16582e6a15b16842d18104a157136418d84f0a153169c2cf82aea14f192c30d451b8a3616aa852c2cd0fc1149e2e98526a1470fd41fc8cc69ea302bc7a84fb78366331a4e9cfb713a6280a81fc4db1f193f962ea8fe48b7b16f481f50a183d634b284fc26b1db142762ae908f0b213cc66088b150466310a797cf2f150a3cc4531509b86363b0284cc5570a95425e2cb85f69eb317447ac4c3da0a6163a53bc08b14ed2c3661e8b0d0466302a84ac2cd0589424e8288b2aa12302a405a825e96570fec595508581864212847c24b04a2152a846c4d71f16155c77b854aa117092c1155089837604f2843c05b09e11d4e29687529c3f414c70f50858162097a7a3c0431e8d420e0f68230964706ec07d813a94ef0bd401a4a6794ee2cf4533814d16454206092800b0d4541fe076812496df08241444a77a0fa29dc0a98b6ea0fb051c0a48a8aa0f70c041be507985620ab40e0813ca0ef41b47f8d05b1fe141d609a8d2d1d5641ce12c821494af109c52b5071859a0ba2837c4d71d22153c0f69058a0db09ac595506b825e05c278fcf1f16a541a62e990510b55419e82b85aa92a30b2c4a85065859a249a831c2b120c303fc2d5505f815e02b4170505da0a20ab282dc5d51eb141662a7855d0455415e136826f006941461389050871b01541c65055838605da829c0af01621602828c273006917e612d82148be717cc2fc85b7059a25224e9c48313a5413e2ea83ff04e616aa459c5f5116617ca826c13102e122ce7b482cd116a12044594d2d8baa34b2825c5a9055922c616682d111613c7e78f8b98a0930b2c4004f1f82922af2550cc171e3e2a82314c0630c51411e339870481ef03dc07c85aaa08b06e42595043836e0b82820c0fd088119a60f48668a07f16c44f840198032009c032806b06620d6a81ec40106fd40ee1de8360a073)) (q (ReplayFast.packedGroup 6 0x22c90291fb07724874575921f159e434403280df23c2369c6ac824f15a62b5456d84fd0346466c82e521f87861a7c1ad521d87720f0c8fd825123c20d6a90dd20515c248661cd83c4a42f417456a5215819e056403952138aa20ccc77e8524958f2b1c19a52118c1a2ee2907cd9915b948362118ae4a41736641a38adca40b03440699204a4132b741a38ae8a40f01cc003833695eb2bd45705205959e1a7c5294daf9b5e2b6a901c511042947de1d491f6a4033bdc56a51ff8c921a8419c51fd829e2b928fdc0ad017e097c56b51f98d861a728fbc427067147d60078ad5067613ec78851f3850a084a8f8c51115d1476e8ed8ae2a3df3b8456551eb877e0d0a8dcc24915ae2bac07383b51b4d079e06991c9238e1acc324404781be46e200bc04705da034c1ce80630d5e1acc6af90ed1c120cdc565841f084213ec5738f1103862b5404081e70486005c31980eb23d6050a6c8c2f1066d1a7e574834f15be1a7c5758d9115ad32c61608184802306b402f8287001a35846b5865f0022082a006c00b001a32c28f6c23d049a093c5698adb03d20a1c10586451b7d47ae0d081a315960a8c56d50618a1a2ba276dc0fd20c11b9e06f8a5301ce2b8c056839b073a0e7c1d08ae115be2b9c5758435112e3b6c3734d479a8e472a8f4c43515cd47668ec8ae2a3cf0d3c57450818d5e1aac3219080a3cb022c5708ae906ae2b8c1a78e0b15bd478e27d857f0b0a2ba28f0c06501be03128efcacf1f8e051402e806d018e05e414c829715a62b6c12281a30d46000c1e451dd81ce2b8c0718acf018e02c40568add1b321864310868b0d6637bc1e28463096e12f42568ae6a2bb0624566505d810209046b04fc79f8e47740b18ad89f8f3f1c8ae8ae29f8f059409a8067073a0e6c1d08adf15c22bac04582fb112e3f1c2e9851d00ea41728eec135073205e414e829322ba2b8c574839d07422b7c575850b1fed45768ae91db81ce2b5a8aec13100ce457456f91d986962ba28aec39907460eac5708aeb011603148acc25115ad3f1e045839f07422b9c57580771c213b6e10e8ad905322b4a737c2f91db5382e57280d305e20e6c3568e0a9cab070c09e4db188422b9234fcfc715962b5c737835515ba0eac6d88e090d3e183406e8d011a9a2b4400f8e55049a08542998cd49cab2b4c12384fd03ca082c1438e5515b53f1e0b081b51c9e2b5a6d8c41f1dc22b2c0da8db09dc310945724e6f82da2b62714c29915b137e61dc91589bab04c41574daf852a2b62689c28515aa099c5664cc5870e3f1a60dccc515b12c5e07f90688dcf050c68980fd0a3118267888ad480df06740378acf1baa058c07d8141159a06a46cf8ada80df067c0d281a3159a2b9c56d8ed5085e10dc037915d15a501be76a843518362b5456f8b2302ca294c20f814500de37b4575406f80de3c1c0038e6e80df0eac27e8081048e019c0308337043a1a6434f8d5f0d422b5c568860d0c421b9c142806f1ac22c5c0a281630bd201cc5678add006e067c0d281a3159a2b9c56d808701f63b5421b842f03de3b8417c803480df033c0378acf0c1203ac6ea4b1796462b340cf86639bf22b3a284cae906aa2b741a7835715be2c5c27e82ed0cc60d5456e8081048e018427e86e707560bb41428daf159e2b647148adb06ae0cdc8cc8ae28a07142428151d7818a3a2c72083b30b212bc622b845913511d3e578874e92470b34491494b92960b2c48351d592020b2c4a351b585a20b3445b50a585a246d2219c42d086607d2824d0490fdf42943f74a8597ce2a140a88b6aa3a732f44804b1b82a2055c0ac8b1aa3a310e42d551cf827247362ea843ea397053409450c5877e431428e8033068547260d084250251471e1ce8e0a97c302045f051c5893239028e1c05b06611ab635691c18d4a0d9a1e4c0d1079236740394d7f9afe0f1a7c3c5571f0d46fe3168ac7237b004c19a4c11982230bc10e8ab4a377074c26548b5859a0b4445a51b9849a097a498c8d9059624a2472c931059623928dbd08f0bd715742c645c98b9217aa343c1cf0d0e130a8dac2cd117146ce13d8e7c9c1f13542af85cb1c1e1482692c3f31a4946c63448d808f2f0c7c27c478b856e3a6a3c4c7890892114c3cb47898f1211343c5440d87da11242064b29811602141eb83928e171c2c59451af865242e28d6c3231c8546ae08c8ea4a353046474f51a78af617fa707cfb3068a162a5f0c2411aad2d0e1198b42975b157c7c84b339c1e1532593cbe1029a2e3a39dc73b164d2be657c8bad032e2cca8d2c31f2171468e81881dc95f7065c57d51a1819a0f1a8cfc08b0112153a8cec19503a1466e6af8336a3331a8489d5197816a02cc16d51558b9613748aa5195816a02cc170519387ae0c7c29c839709f2359c6ed4fb98b963ee28c8c0310802446e23c911b08e541c6044808b1c01378624f8de0a0470b348119070a31f1234264518d81da049a8c5c6970d8136ae6d590e8a3131b947cc51878d2e1a328c2c1ad20fd460e0688d98a303074c8bfc497099545f62da90c2894f129c720517b87ce45b24d5c9ab08b220428bcc45308ae20b28bbc45308ae20c28bad0fb144545ce1df8360a2e343042c5516f87c645b60ea84d0a1cb0114872516b86823b328b4c4dd0a95459e8848f3b0b19179e15c85e6a2cb13748b1c5690a95) (ReplayFast.packedGroup 6 0x1c45658f0301d60e641de83b707622b9c5708ae3035e020c90281630c5a029e0538aca82c701c456583bd241a2b9a001c07115963c0c075800307320ef41db83b115ce2b8457181af010648149068d6a814336649044003a3ce294c0b1850f0c3e07a456b80a1000507a60388ae9068e3bbc907416382c6028c0018ad682c701c456580eb0246029e0538eef14a5029e34f91fd159d000e0388acb00be3c0c075803100060934127824b15a62b6c56a81ad0102029c1138d6081fb19145dc400380e22b2c78180eb004600a48fd80c523c2031c0718a53159e05340d081231aae143c00190d281f7093401791f2814f190c32f812b1bd62ee2038c0a700e2456457540718916029c07d8acd00fe03fc07e8f0315ae09340f4807115d2058c2828ade82c72b4c03083ab0c5648149098ae280e307a40538ad7049a2b4c03080fb159a093c56d824b15aa0b04245807f1e060eb4315851915be13f42848ad914a6033c0388acf02c61fe228cc0a715ae09345698061091603ec566807f1e0607a41d6862b044f48148ec41e981f62b340538ad7049e2b6c1258ad50582093456981e91e063594113448b814e030c07d8acd004600a40cf81a908732b3c3558ada87cf0a5c56c40a7814e2b6c56c8e2315ad061614b806e814f147c569806101f62b3403f8f03035206140f280a707320efc1e083bb0c662b7c5738ae10d52119452e40a7830a03fc07e80a70a062ba2053c029004647ec06280a70c9e06140f280fb159a06a428f8ad301fe03f40758031005e0f9c21c848b15c215541168cf315aa118c658448b8062061421c848b15be079407d8acd00fe3c0c0d4851f15a6018407e80ff0052008c8fd80c507ce18cc354802f05e2150c11685188a8701848fd836908c619a42d585430a3119a62fd8437096910e60c281e501f62b3403f8f030352147c5698061006203f407f8029004647ec06283e70c661aa4053864f01d600bc573866915c211946e382c115aa08b42a185ab06d20bc456f843923d519a6566855508ea0e122aac0610a8a14663348ad487cf0f9c57383a9074a2b7c57091eb1dca47421f3d1fb09162b7c1ce8ae307ce0e8c57043e78aaa0f7c1f38fe117ca15642d584370965122e21a91ea814f06140f280fb159a06a428f8ad300c201fc07f80fd1e06029c2458ae70cd60e741cd8adf15c210d428c88968cd7061407d8acd035201fc781851f15a601840f280a70052008c8fd848b15ce2b8c6d98ad68aab15ec2bf85410bf616aa245c39f0752476456f41e5804600a48fd80c7240a03141da8ae2830b03ec566851f15a6008c01491fb15d606140639205018a2b8c1d883b3075e2b7c5738ae108ca36c478491f90915061657580fb159a06a428f8ad300c201fc7818185075a029c6b086c31abe079420f85551e0e2b7a2aac41f01f62b340d48023005247ec21a8ae715ca17c42458bf908c611945718ae107b2110a0f2c0fb159a01fc78181a90a3e2b4c03083ad0c661aa431886cf03ca2b9c2aa84fd15be2ba444b834b15c20d1c57184651bde2b722aac5f11e0644420f2c3ad006238ec56f8ad90a3e2b4c27e806101f62b3403f8f030352358430e8d5f03ca37f40a28165240e294a0f2c51f15a613f403080fb159a01fc78181a90c6218341428bb904162b540f28ad11dee2b5a1d6c0fd01f60eb41d583a715ce2b7c5708d03112d0616575851f15a6018407d8023005247ec83085d10b9619ac0c28399075a0e845738ae3199212ca0c2c4fb15d62b340d4807f1e0618c405386cf0c9e15542f88ae7229606a407591fb096a118c16681848cd703ec56681a90a3e2b4c0308f03005e19aa830caeb01f62b340d4851f15a6018407f80fd1e0600bc2d584dd0cd708b456a81e90582089c03f8f0301d619ac6b2864f0c5606141d583a708c62b7c67f8ae08a3f38a483045178a2e147c2d5519b805e0852830c02f04253c0e781823d005e084c781906115d609246d750619e0608f401790610429146e28a851a9e072b4c1228adb047e2b540178d0c9e0317fc2cf85489dcb0eec2a08f02836306c4037829715b5350652984b9073e4814574834715ba366460dc6210d661bc232ec06b097248140d781ab034a06c45658acd159e2b6c043865d1b321884359921b076e1aae7808ad68cbb051460d443380ba12e41cf92050d461aac37842438cba10cc57381f715ca12e457581f315aa090c04083a1240a0d1c1a78add14a601743568ee507f607d421c8acb1dde06bc6a046ad87422b8490d82ef0d5919760198343112e0e641de8ae115ce2ba41a7834715ca294c56e84b905de1ab437841e38aa2078c01791fb09f613848cd828504e23eec2e9820f0862148c569813d069e091c105814514a6197430c834b15c64814905519b805e47ec1a08142a18b14fc57446df87420eac1d38ae315be2b8404586de8c1306b402f9205029a487490f86190c3a1a5c31f91cb0246107c005801323362bac8628adf073a1b6c82e84fb0c11487e9028072a43b06b402f92050006001c002803d02462b4432486431e1e1a8427d86db15be1474575919b874209246b0466380c22b5404086190d462b6419bcadb035a2b2c0d18662802f2b7c19b84fb09fa2b4c7878ae515a2005c374433795be0bb41ce83371abe1abc37450d195ba2b7c176839d00c6)))) (q (q (ReplayFast.packedGroup 6 0xcec57181b115a60934288816283630cec5718ad7049601ac8fd81b104360e841cd8aeb15c2094404580c484372b5c574821b1c3a2baa10dcad70436089c56a823f06762b8c902801714a601741b38ad9054a2b5a0d8c22715aa08fc00b8a5315b20cec571920515ae092c10d805d07320ef41df8ae715d60d9c0d881af15950d9e04086330cfe154a113c22715ad0cee19d8ad68497092c19dcefd15d1092e56f821b002e294c5719205073a092c5708da51abe1abc1e342a59c0a0cda129d05d0cbe2ee2125d08523f6022c6d38ad3002e294c56c821d04f62b42121c0a1159d089e125825e84372ba470e8aeb04362b4c27e8adf04362b4c5748e1d15d6091c8fd806b06960d1c5718add048635641298ad515ce02041134253a3f601ac6ac801714a600fc571920515ca086c56984fb0742094c0458897018a10d41278eef0cc601ca129cae30742481400b8a5323f62b8435682ef096e12fc1b38acf0d4e077c30e81451b31090e1de83b715ce2b840418227868e2b74572801714a61974219421b89f647ec12690851769082e0fa8214802f005c57441e5809e353200bc01715ad003e1ce81a1029e10940f2800f237d07960a781e4802f1a7c56791e50416005c575420b86ae2b8c34f8acf23f6479c0f48adf1c162b8200bc35515ba0d5c571869f159e0d3c56f80171c162b9c8688ae083d30eec12891e083cb06842128ac682c7058c1df8ae90486480a0b1c0fb23f62ed2080d1fb077a2b5c1268bb501f703ec79d40fd9cce2b9a07dc0e3159e039c57180a195b20a1414c82951596182456d409d852a0b6a04dc03d242a2b3c038c0e315ad008e0d691be802b135c27b4011834a3262006c00d1c962b5a006c00d23f62b5c1288db2801b022c5708ae907460d2c56f40038062000c56f8015159a0404081800d07320eac1d483a3073a2bac5738ae115c611bc1c2837d0a8216ac2fd83d51b1d00360068ae70022026c0508015159a000c56f807115963c0c075801d004600a48fd8ad71b7a2b8c04e8acf03421b7452991e101be0ee46a68ae1028a020c316409d80220034573802315ae00a48428efa8023028407d8ad300062b7c0388acb1e06027407e8aeb09fa00441138ada813b030c05080fb15a60034573800315be01c456580eb013a48145718ad702c60944125812b15d62b5432384fd242103f605080fb15a601c45658f0301d6097412b8adb15aa06b41438dac81f703ec1268ad681f702840018adf00e22b2c075802f233613ec19c869d0a1e084c1428ccf1b5d02860018adf00e247ba04dc023005247ec0639205018a0ecc571400d805e0034569809b04b247cc0068ad3013609640388acb035e000c56f8427002a2b3408181011e0603ac0178df50c921a840508d6b0102020c0078ad515c20cec27d8d0b0436151c15285aa814300bc07d409b801a2b4c017809b01422b5c12680fb891613ec10a40a195b602840018adf01d601c4565809b1bea19243508643001a2b4c0d78427002a2b34080805f1e0600bc6b5905d001e2b5419d825309f603ec10d8aeb055e3aac2e785f10f4902860018adf01d601c4565809b1bea19243508643001a2b4c0d7842700be3c0c0508d6b20ba47d2050c015159a040c56b824d225e13ec245409b801a0284569400d80e22b2c006828701362b6a006cad700062b7c0f28aeb09fa03f40388acb035e109c78180eb091600346b5409b81362b3c56b800315be079457584fd01fa11f400a8acd00e22b2c78180eb004600a48fd828515b2099c1718ad51f3602040f480c7240a033c0628ae314a60f4c13241e9835e109c806862c81372b5c0018adf03ca2bac27e80fd00e22b2c0d784271e0647ec0f4809b001a0044142820a83d32b5c0018adf03ca2bac27e80fd00e22b2c8fd83ad03d2122a07ec00315be01c456580eb0496093c56a8adb050e03f46fa43ad80062b7c56b8071159606bc2138f0301d647ec728862c83cb2b5c0388acb035e000c56f84271e0603ac8fd825103ca03ec6b581e9850a0eb207dc02f0102020c57a8ad4802b2b5c00a8aeb08722b4c0388acb034e01fc0018adf1e0603ac011802923f609440f280fb018a478407180e714a62b3c571814d073a295c6ab8ae7050a07a207dc01515d601c456581a700fe000c56f805f1e060e641dd83c10c662b8457386a105e2109c19a401595ae00540018adf08722b4c27e80711596092c56a8ee123d900560018adf08722b4c27e8071159647ec00a80fb09160eb6143820b85b62b6a07dc071159610e456980fb050e2b6c00a83ac81f7000c07d8ade802b000c56f83ab08722b4c27e80711596069c03f805f1e060a1424586310c66183435080150415122e0018adf00e22b2c0758023005247ec0639205018a2b8c1d983af15ce1b8c5704439805e10e46548ad688732ba421c920515c62b5c1268d9488732ba428680a100062b7c57580fb875601c4565807f034e03ac7818ee11ad5028607d8ad6800701c4565800301422b4c1438adb050a47ec11382da875b47ec16d4227849e2b5a050d1f1014107a61438ded15b5058e0388acb004600a48fd8162814302848ec41639c26039c56d8da7050e2b4a050c16300e22b2c0118029014206840d68438814300c40b1834300e2479c5298eef240a107c56580eb024a143c30f80a082c7) (q (ReplayFast.packedGroup 6 0x37da3d2cb2715591bf673084768df715a473946e78b9e0ab48ad82b08dc70c7c75746df86ea455c201811d00b2014457946dd8a9e152412b857e8db745c42c9420b855e0ac412c820a8583304c1608c208ca305fc0e482cb0336194488e46cf8b423afa356c26b20ed1aae1fd8e8e8c4f010c1858627011d1aa604d85a5221d1a9e22c86d48d473e4c2c5469f889a2dda33fc2cd1af119ae0d081d08cd30554645466382aa37ca32fc153214d020626b809b002a2bcc0f680530101197628691088c9f172c24c85730bfd191e8e687cd026e3bca322cd2b0e060b1633c86c720220b1231bc01f005e0472319c2591c2918c60578e4c8c57035c04b46298a7239f2306c3a90976108419a918b08b518266f386028bd307047734579875e0df22bbc0ef0c6d157606080ad0b120fa22aac1b71dba07722a9c0a9016607722a3c26b213e40522a1c0f51f6d147e06b851d80a2025228cc40308023342284c5590b9a180227ac9d31461122e019822b0462095c2bc448986ea388221ccbcb150608745e84433805e00741024431895607143b443e78ab218021e3d13f2132110c78b43ad9b0617721ccc55d1c0d0e562d28203065e13da1b3c26b056e0454141433b84d60adc749433784d60adc749918105c10aee13582b71a590a961a08f1a853b147421e429384fa3a7a147c39707260bd41c2425d83aa133a123cc79048e115c22c899a84a745e44d5425181160ee477c400d801a2c3a123cc79048e2772125c3d5072d091e63c84551345090e23f89f8844f273c24189fe843728044e88a18830b06144198817088e20920f1c1bf1ff906c655881b1163e055c53841b182a2052c5314185830a401c406418588a6202a0b1c5a10b520aba080c5f90a9503ee8e2917b0189036e7998a84814f0c8c20c85a51d5d02962a890e0814718e408540a19cfa13d204ec3531a02164a04dc3750a9d020604980af01b634241164071871e1bec1ca406f8b4e167c156403d84ba3bfa01bc0f5198d005e3f782d12091003661f82331819002e2bb857f0776153a003c36f1ce5000e001800715a6091c56b8aeb15d216141304007800e2b3c00180a502c602a400b8a5323f6002c56d91b915ae2b8c050803c800f01c40b1400395ae01bc001800715be00dc5658163016202bc00b8a5323f6039c07186df15c62b3c575839f073600340a68ae715c22b4c17d8ded15b60a1c574850b0b0a0d0c6698ae502e238dc25f87e680df000c0038adf014600dc5658163018e02c400b8a53050a01bc1d0839b15d62b8417d8ad701c62b3c0a68ae90a160d1c1a18add083e351c6cc406fa3b6058a006c00715be005c529839f07422b9c575851d0201001e1ce83ab07522b8c575800d15cd000e0038ad30006002e0b180af23f6027456c4007800600dc5658163018e005c529805d043a2b5c5748ad101ce038c5718acf029a068400586a31ac218646af8d9900de2b7400380051aae082436d834715bd002e01b8acb02c6038c56781a1002e294c0a6808100fe344c005406f82c6031c00b807314a5000e01b8acb02c6031c00b8a5300ba2b6c0d68ad701c62b3c0a6800315a60a1c04d400395ae000c56d803d802e294c69d8ad1007a058c01b8acb01c62b3c0a680e715c606b4063805d222e2b5482e861d243d000e56d806f15a6029c03f8acd000647ec0c440a7850a00dc56581ad02c6031c00b8a5300ba358432180a7006e2b2c0b1801714a6000c8fd828f159e1bf48ae40a795ae058c00b8a5301c6090a037c285006e2b2c56d81ad02c6031c00b8a5300ba01bc04dc21d15a22ba400586a31aae1864719400b82c600dc56580c7002e294c040800b15aa048c792850f15ba187c6cc406f814e00de0b1801714a62b5c0718acf006e0564572403781f62b4c03780370136058c56b80e3159e031c00b8a5300ba08745688ad9052e2b6c0d182450d460204900403782c62b5c0738ae3006e0e741cf91e915bd03f625e848881f738a4037cad7006e058c00b8a5300de2b4c07d85d1030901be0b18ad701ce2b8c01b806f15be2b9421a8ae7002e3502037c09b0d2e058c56b80e3159e039c5718037083e031c00b8a5300060e7478390e906722bac57084fb15d2450456a823f0c52069403780fc830b026c34b816315ae00dc20f80af002e294c07d8d3b09f62b446f1843115be1b9c19c409b95ca00dc0b1801714a62b5c0c28ad301f6174430c80e3159e031c05580a90006056404d8d9915a22b7469d81eb054239ba0c2c61902c62b5c0718acf01ce2b8c01b841f018e005c529821d15d22b4456c8ae502b2366456e8f2515aa0d1c11f8adf073a18a40c28336806f2b5c00191fb028600dc1f38ada806f058c0718acf006e2b7c00191fb028604f47e38145050a031c05880af002e294c02e81a303622b4c10e8ad103c613ec27e8aeb15d216148f1821b15ba47746cc8ae10c3a348490b421b89de431415d8cd883c7058c063801714a6087456880e3159e068c02e85e915ba2ba4792825315a906c600191fb1c52050a01bc16323b6000c8fd8143027a058c0588017006e2bac56b80e302f20a741498ff70a162ba201bcad7002e294c572800323f604f40a2814302c6031c05880ab0152038c5678179097e0a7414991df1fee0bfc30c81e3006a00dc0394163802e294c56b8ae90496) (ReplayFast.packedGroup 6 0x29dc5728d0b1aca33ac8708f4104290356142834903d6013403280d519523c4410a90730bf202d405780c31a9a05141028315063e43843c0837f01d6317c0958127024610940d68c92825719243508c69084a43a463140d5801e019427d821101aa0e7409586490d42329c8fb8339084a2ffc65780dd04a104ae6de8515050a003c140804d03d6019409581e71bd20514102829b231a10941328bc88537099459841e796822ffc076814b084a049a095cd4f1b7e05142128de917fd03566de8515042213ec142800f05020d2402681eb00ca2fec6508b5901ba36dc0a58205062a0c7c0f38265178e0a6c0d38d4f0c921acc3508c9b073603b4650814b00ca04ac21180d48537022c1dd837d15ca35aa095c0ed1942052c0328c9b0256035665183c101aa06e473a8be1019a2c6206ac0d523422c62095c14b0255099618a80870f02040c83441e7863e0c540a585d3023e02246ab8ae50f0241a464d82af02060e6c7088bc71756328c211812b88ca12e4368400f85020d241a9804d00ca068414d8c65050a003c78884fb1b7a145409586e10c92190c350865903ce328433481991b8d079e27d8089073a329c8fb833905ea151421290691bf232ba095cb6116b20e7456f842523fd003e1a983490536319414281c7023e0a040f5804d001e3c3427d8dbd025634040a2820502e60c5418f8d5104ca1584846837f0afa2d840f38b588afb034c0d080ed19f104ae0078f0d06a60d2414d8c651b7a14542e984fb050a06840e3811f050201340f5806515ae0c7c1358e6b188a3534054851b1cde040c0758d650a9e3784405857d0256192432186a10cb2329c6508b59153a19a2095c1a10dc2449c0954de181a606845a6814719f31b8467c8be0988b0adc0b94be1994e31146448c9b07362f82653c39d194d003e1a98349047a09340074c6583d634ec109823d001d0a6e1a9829b1a76319214dc3530692327c655842505022d7477886490d4243a465281c7023e0134032829b1a02319214dc1eb14ee09cc102817309da0c7c14d8d0b1aca16ac87084031f79371e6b78b18994f0ce46c88425194d003e62f8c65001e31a26decad719d60d243b64db182ca0a6488a46558a7619526d7c4d1037213225e8c4d717a21b726d6c41319d136a675183e1206500f630184cb007a13226d3c0c106f9369665f8a2d13ee111c4e34d99943e27942418a409af733346a182ac870311241c04d6b80d200d410a821308063b5a6b2c3bb0bf23a9c201851a9aaf0eec86b4d0ba22e3c442e98f171a153306201810490db0224660486188462a0a428c85110c221b26a3cfb51445350629e8b649687013c19840039686000a696c43506b5348667c8a829a2729746d490e89a2310842118b96993b0e4c64e838e9a070f8475186db0991334e2e7848f0c05333e1ba8e729963453c2d28e98993316dc24085f68ca70d5c1cb41cb8396194a33bc17f0ced194e22a86528f5f0b2c71787ae992f347c3d7459d963e16743d74c8b837e063233bc2cb0cee2c7a32ac31f1c49066e32a819a98f3114c35b4b27a0a200d42728b2c91d314bc56247ad859a1b923bcc4c909a211f463c475987760df2365c5cd092a180c47487588cfb1b2c364867d0e0e2c9a3a0c7790ec21e4c3a087ad059619ea63cc1c70fdd30fe24b91ce9827041c74f4b2194ca05445904c0d9636055452dc14f14b50b86170824f1ef11b9617486e51a5d2fe62d385a5026e04125f1c0e11a992f462b68e728cf705fc1f7867a97732ee432c467b8cf64472322c17f0c892f2e0b1825914e12146430885080ff01fc23283a520092ee63218a82874f0e9c6b54b2f965e075c2654bad8b2e425259ec2cd164f425c84a4b1f85964472430c2cd0596218257bcb4102922dca57ac5a704152bce7348d1103112b962d382731fc5248e27b801521fd144e49189bc888b17541fd849f1bc22bdc3018ae505ae0b6423983bb08da0c0c5f2854103121114017851309ce464c2bd4a3187f6127c57b85cd17c5091628b82b0848309141208c12906328c444881c9105d1f6e41881cd0fb52bae51681cd11552ba62d1844095cf0d1456146ff859a1bfa572c3fb093e2bdc2e686031eee2b8e0de8e6895c311b47654a85a36a475250dc5591bc1045e4e98a1a8223044408b803481cb067c542403d81ca00f232fc19f0cbd003e069800e95bf053c8e44add8b723ea2296c52d1c1d2b6e2968bac86e30dc48c84a7994f21da252ec3a314b909761f1825c95b30e7470445e9854617a256bc04d1b7107a604581e895ab039c72c457d8bfa15f2569c4dd22912b460648e38959f052c8784acd884243ba2dec5d90b79129e2e684a6959700b477a4ac784d63fc22f9ca810be52ac6139906294f329e48044aad829641f22dec5af0b7909c61388fba8123024464b46d18da241fa0f1c46f03c52a16065919c9507069c8964a718b423cda531c3d514af0c7c1c74a5384b20862518c1cf1edd1a9e37286a694030b2c2e049ff8906268a4eec5bf21a9273e6bd8b768947128c72049ab86c60bcc1b049a3839a1fba4cdc1cf08aa130a2ccc20f03f90a2e2cc828a8b8309a42e047098b720b346c087090bed203688f8e03082d1046183841088770d042e883f3087500f61da803c8c270424309840c901714e42c947ef967a348a3e6c3f51f62))) (q (q (ReplayFast.packedGroup 6 0x19c3be82e307e629547748ac320da1cbc23e871113461c32171c76d0f960784395877d0e3611342d98f890e1907860f0851502320b8c3a182870f0e1cec29442e38a2a0b8c08c82870e021d1c5b8869505961d9a171c2870dca1e4c1718f2d0e8d1d0e143876d0f1e1b9608c8514850f1f2c3b6806b00ce0194143872b0dca1d0c28a8177020e071c3a283ef07da1ea43cf848d08791d16174806b00ca1a0c35a840f060e0d6c1f087c68e871db414387cb0e5607860f089ca8dcb01a403382c905561d741658774850f1f2c0348067050e1b943a182c905563c8438847438efa1d0c38d84490c222dda3a1cee9092a11f45b3872e8dcb0a1c3be84070a2a041c3a2852908922ddc37686b5081914a6032806702ee01ac29486e5087a1d0c86d46e58dca1d2c3a1c2cb0ed51b9623e82c9038e38dc24687410fde1d0a294c1c705d21a1437785dd0dca45f429490db092a1d823a2c06500ce05dc0e3806905563c7416487450dca1e8a3a2c4491d110a1e3e582870e8a071c4e5806700d20aac16487b314e241b478e871b0b9e39ec3974745850e114c78e85ad1ed90a1e2298a91050e1d142948f6c8e8b114c0358067087a145423e81070e890a1e5488453096e1f2c05c80ab00d2019c0ef871116d62f4c65e82871d0d2a463e581c7039a1c344e5c06700ca05da171c0bb01720a1416882e30d291e9616587a48f97051405c80ab03ae019c03280da8f7b1094615469580ce1a545c7842518d91db6548876c8d2b01ac03480670d291db666c85ed0a6a14f405d80b905c601a43ad87cb0f7a0b4476946958d2a2e5a39dc06700d229c40358ead092a3cb2380c5cf1e391b861f085908da301ac032845306c20f843be46a594fa1694747457d81d62e622b0c1191d6515161fa831d083514a62d985b50e951456032806702e911062a4854f04ae44aa1d6c4db03d613ca1d5c2d922990a6e14d873a8673021c59f429b95f206640c98aec848f13c4102420781ea14a20d6c46b077241ea007c281001d03560bf870080472f7c58781951781003e19c8f39009a07ac10a80af1a9a41cc06a811f001e173c154400f83d60ce479c804d042a02bc6a68145050a41cc65480d5040e0eb422084250756003c1768e090d321a74305850f053604a40d68b4a801f0ce402681eb042a02bc6a6824706ae0eb422083ab01aa081c2128145047a41cc654800f1ade2c2c62c8c4f00fa0334011444186723ce402681eb042a02bc6a68ca9048e0d3c15b8c48875b081c0f583390bf23ce40268215015e35340a2828520e632a406a800f048e0d5c1a78c61084a11041d68c5a8883463409481ad16ad0eb617686410c92182c350829b21da2d7a123c1eb06723ce40268215015e3534102907301aa047c00783ac844317542208ac30b520612103c20706723ce402681eb042a02bc8508d4c840f07ac19c8f39009a08540578d4d040a41cc06a811f001e0eb40f583390bf23c44026820521c207fc103806d0a7614e452685bd0bb61bcc3338220830b3f9482d4127848e0612075c0eb084e108c64240eb990e109464840d5801e013407581270a2a03540f5804d00ca3ce410a812d040a02d474684f08a2b049c07583391e7207ac839800f009a08141d6c2b7215213c219cc00f009a0352180c4090c190a86839816b8bf238aa093c1eb024e0854061816b017e3ce418085cf0baa0a846548357096e12cc5c58b8709722e22187c18d02090c0615081eb024e41cc79c80eb055309ac6cd42a182d607ac0938215018602fc05a85f920e63ce465480eb06ae003c02681ff040e01946ba815d1b620aa4150812d026a081474680350a76099476080470c0e2fb46258b3b060241944e5416b83d6049c10a80c3017e02d42fc90731e223ce40758357009a07fc1038065040a14ec87084eb02d635d415482a1026a099402384cf0c0e28ac180c5bd075905ae07581271e7205ac18081c718890c0609381eb19522e146db8b6885371024022830e82d707ac0938ca901d605740b58b84824f013409342658b56084e201821284a31cfc1fe8f5e8427100401a41e7921e0b2c4a9412b8602427a093c52f1b7103ae0268d4d015e3c3400780d58eda36e2007c355001d011e30084b4801f0d4c0078047174a0d4c6d88c76808f01346dc8323062a049c02380eb0692003c06a812b171a01340548d4d0052096c79f81eb0bf213ec09a82a10a3610142318c63073a364434c86a514b904ae18a812704b63cfc0f585f90a2a011c007804d00ca1e0458b8b8c824f011c007804d03d601940938dbd042a02d40578d4d040a1e040968b8c824f011c0758349001e03546268f3909f607ac109823d1a7a0e740318db71b622dcc5d08b9d010646646c840eb83d601340758127222e084c0618db902470bd4091412785ea07ac0268dbd1e220854061820502470c7c870837e81d70bd4026806503d629dc045825b1e7e41446b2831f1b7103565cf8db118e5003e140834906a607ac00780d51a76084c88a8d3d1e72096c0a280eb17f636dc63940eb89f603ac0918127084a2d348c28bf31b6e31ba093cbff1b6e31ea091c39d0c921a846348425067103ae5ae8cab191e32b42129185075647fa06ac28106920d4c02681eb00ca0a1406a8b5d1956327c0a58425231a08143248315063e1a848748ca50116) (ReplayFast.packedGroup 6 0x3fd25afc2d905ae2d3a5aec27d05612d661fa85aa96af2be420d4419864a0d8c0258418969f0f4c1f280c4969743243814b41a03626a259fd099199a3e1a59dc43308090d766ec835c88ef1004201837f1cc611da3adc0210eb52be608d8af886570cac20b8415062e0442195c3f70e820444195841c966313842d284df0222105a593c5a5085a1482413cb2713be11644134b27889a404a58cc31300692c5e327857515152c3e07a818e961704dc1104b01892a00f2188c311071d2be6089803495172a443a18a8a8923134426584910e852bb62d2852295d30c4c0884ae584e642c2293c20f0a4d2ac6558907895bf0d048a34ad395a62b5e66691648f670ff43d94acb81ea0472563c37b0a911d96090876495672e6455e814d17dd2a760fc823094ab2ec452a87689523126c8dd452987ce14a42ff4a8da2721802545d16d01892a263a08416807b00f42ff4a7782321e2a52ac1c51f920b6a4e7c0af19ad272e0da8140934702c406081d690db126c301457585ae15d22e0c2cb039e347c2e047ef80d20ad22bdc0c10af51f2e06c80968033006475e47c7803221b219cc0190671088600c822084cb006413242138032084a01ec0190079061600c818484a3006412847bf80322c9a088c01902211ee600c8d028db7006436d4519803214623dbc0191c911ece00c90188c8f006432347a98032419a2a3c0190a8d03ee00c80fa873300641cc47a38032356a3cfc0191cdd1e6600c90f68f2700648eb478f803241a23c6c0191d191e1e00c8eb68f0700647454781803243023bec01914ed1de600c8ac68eeb006484946ad80321ab23b8c01920ad1db600c901e8ed7006482843d980320f623b3c0191cd91b5e00c86d68ec300643c0475d803235623adc01915951d5600c8efa8e9b006473a474b803236ca3a3c01919d91d1600c8cd0818b006406247438032332201ac01900691d0600c8cba8e770734175473789c63fa2398c48f221a40f423b44898ab20dd42448a7d03f6167c397c25507cd1cae2e785c48e4f15646e285ff0b42167c2e7847504ce43722a0c559091e16542a08dc50b42173c86e826722191c8e14b91068e3f05fc2ce471ba122163238cc1ed21b91c4e2d185a704da0f9c68690dc845b08b489b82550c01035e1ed8e8509a20dac06b8dcb193a0084679471189ba42ea294c52904aa07ec37291248a53388429490dc8e1b167c1f34701805e3fe237fd15508861bea372c5a120f606b471646d18ae208aa35cc05108351a7e04c877300a600522a0c48f0b4a167c23985410b291a5600c8dd28b8b00642478735007a16522dfc1d5217d165624785fe8a53138c87e41e18ad22d3a0efc48f099503ae24f843e817306cc0eb40ab841e40aa035c0f3027901a676d813c80cf0bb418540658b522ba200cc06b0032078405c80ab00ce019403480eb04fe075c53340eb80d2006405c806503be03ac55341df803202e429480eb9c9e077a034c019017202ac0eb806b03c2019c032806904fe3034075406983be01ac034806700ca130e898843883bf077c7518b0083bf01ac00c80b9015601a4032877d03be073c2ca80eb09862acc21c459580d61df40e780b9003202ac0ef806700ca2a2c5338a8d098608745e6452980d601a429481511816087460e452980d2019c5ba8515843a2dea262cb810bc9130e13f81e081772f7c0cc8b0e80d7006438f801900d61cbc05d80ab04be1c9c391853921bd01ae035877d003217bc261872b098a1c6c867844d0dfe1c4a262c1e1003201ac2f784c3057e17545448ee889871df42e2847d1dd2433a035c01900d61c9a208d18905cd0cd61ce833485c7118c1be428788c6060a075c06700ca2c6c535814b14bd02f629f8c1e80d701ac0328539206100660f082b70031009e0758b9a804b11344e740198032009420884c30f19009600c81e1017a02ec013802502d20a1c7598ec9082e0df42d2822b0a9e263a143c411050e07840e382eb0d0a1bbc89982bd0f1d0066208828703c20b8c2ca878f0032071c0b485290a72145200cc7370b6a00643be81cd098900663b180188b2b02f405d8027004a046475980a71d9208ac1be84170b4a153c4c14515a2fa0b2c3b84411850e10442da8514898b3d4c175441188220b8c3e3441180d6019417184c508221efc3c1853307ae0d82208c287098a101c208845308921b443be853307c2006474287990ef211f4365848d0e81104665e86ed0d6a104429c85330f6d104603580650a5210441af4529817202ac035806700ca1652262c2870a5213122cad1a302e114a62df851580ce01942ee86f70d1214540b881c705d5145613e81e0898b0b8c03580650f062fd43dc401987c201ac03283610a720062143c2870eb601ac03283e106c214e43aa42e3857a0782143c28700ce01940b8810705c61d1c261c06500ce04640b842e389861df40f084471da21ae437a8b7705c5130e143877d00ce019486d847d02e21714083875d02321d1c2298595217a1cc2143c77d03c2071c0b482870e96436c74f847d0e8e17143ae84531a0e130a143c1e102d2071c3be828705c70af43ae428780d6019434f844d0dda1bd435a86d322061d3475984c50e8d078603587cb050e078438c82e30a2a10746d487268a2b1f2c0f082870e320c8c38f42e38f960a1c0f0871900d6)) (q (ReplayFast.packedGroup 6 0x25d2654d0590a9126f62b7860491a70dec5b348ab9fee0d6a3dac8d31375072e0e5883a8f43114c4de47919b0a28223c4c7890f221ed422387a0801708ac005467b938e243c4558a170cf6254a60ec3730a9d283e22b883493f72ad45f5814d1729274e1138a0f08fe27c227ac227144d045e4e984f5022e11fc4fd41cb9136287c4a189b903962812592cfcf0bb91e563e38e9085370a6c3ca4af795ee054c0a68b24817702ec5a647b39eb21ecc01a4c159d4e1b72605c1b91ae12e5e26a8b96820b1c8c0824149829229ea577c4db09ed0a6e14d821d15dd301684482aa8cbb445c32e90e097eb20944148485109d2ea605a8f0c860b16841824b07802a1df47004b019e462a7a005c00b0a95095e12b822a953f152c2a6808b0d2929d61048aee94b32ffc564814d175128be60e8a751815274602c8c58938b271410e8a5904662a7a4e2cc05160e08cc60a49518bae1ea2486c0310042047247dc3b30995090e100820317e9086e121821a91e3441c6fe860291a722744a288ff0cf6281a10dc9db145e121410d424393a2090c10d48bb87c23a8c6d78e4e90cf0f547428e950a661b6a1b5ce9507b60dac37ccdaf0df1165643685cf091e165437e83bb06fe1cc4018818890b7173c2ca45bf90da193c2ba876d0b7e03121b5c3db06d63a121f8c5cf0c0509a6433826907e2243469786f70d12360445d426990ce216c13488f1039a254447d88e111a6114c6c585e091f7219c47d495190ce231a1eecd7701260f7426848678b6a177437b868912a227144338b010d962082580c5b50bba1bdc34482e705962462433c5b50bba1bdc3448867215e24e2433c5b50bba1bdc344873b0b6a177437b868910cd27162da85dd0dee1a24857894090cf42bc43340eb87f61734075495586462dfa497c52f1951238608c8e9c90fb0464764426784ce1812438c329109308041018018905f2564226895490433d7418f8a6307aa092c44b88059ade0d6a3f5c35109911b5e44b835a86330c643a286d684d333b413487eb08a2115c47088d31c1a231a134cced0b6a09a42ee86f70d122014410881308a620bc4389029109121c63928b009043201413491ad107120161348ced104240e4226882f110e2012134cced08ae1164134887110fa26b40e4917d05920b4471b89c490e309a46768459125e2f0c2da85dd0dee1a247068870925f38344bd426999da1144134892e99f311f47424887863a221a3e8c5390f2d0a363e9844d0fa109a62da85dd0dd619bc13482cb051a053c8be4ced99da1fac2f086f70d123e7442d4ced8b6a176c37b868919da0b9c16587fa99db16d42ed86f70d120b9c1658f9d10cd33ae26a8d2499af072466b431b86361dc25d7c85505d52dee1048bd290e32014438899295fb2dec08e4a0195fa02dc5d7436d86da18c43a644cd828237f40da84cc910f0f5420a838f1bf213223eac7d5110e28044324cd7839e224a657c0c9195d2c9e2e88b269603173458040fd873e03f2668c0d3238d2b8e2d18ae2999314bc7ef4c498a723122152c52f05492ba62698ae8815713840554cbd87b60e5a17bc2f71b590c6626c83189977017c8404caf808638d23bcc5a50ef1223601d8db48aef055c2bb40fd834a03f243cc26b20e921567b987d5039e22323e7c855039e1f3a43bc87908a6113443b487190e2231c0e4877a96d32d9c1bf80c11d2e2da2571c5a915c64432656c2f9195701641984325864a10524a8c2e720522542544c48f1dbe42fa192c32506262be45444be397c60d6240ec81d203910a6199842899530a947ed8fde994f0fdc3a24afd892a2ebc57e8baa994b04fc88583f9082d328e018837e99430fec2468fa087030e044d084571045327e479845311a92bf61e88afd175f38dc7408da295fb0f8c1a08e37092a368c6b9843c95f716cc2da88dc91c716cc2da88e293fb0c741cb49cd939a27f24cfc453089a267a4d2c9a508a6405a4a5d0a5129511ee20184a5030e11ea577cafd15de2bec5d74b419f2a2d0263bc5b118ed089e11384811ead326e2d3826d04de323e3b08eae990f387c7c84af19382114c513482b95e220aa576c5251efe2bb2642c1c5038210f2576c4730b422bb22b1c5630a490a962e882a496ef3cd45bb4c778b6616d446f4ae3891e2b8c3014c6d81e63952632cc3d0b9e21b407d4319863213c2631c2d91ba931866868c5fa1c2380462dc56f06f92dc65b88f1a98b303dc08e403d9516126401e4c4fa3c226aa624c32309f131162e78a8d0c02096c15a4c3d85ae159c7154c0da2ee26bc22c881497f7002c8704bf584fe0062131c0bf015a098a5f0c0c306852e5e2cf85a70b4a082c079813d017e07045cb4bc9826e2e2a5e3c0af01860fa25e0c2b715ca1d125d5c9a309992e96573858e9743135c827496588a611244b24b9fa10a364a080cf1102012e663c684f0972f136c10a806e934b26cc22689a490f33dec43c4b8f863e38941eb87971eba080c1cb80931ace30f25c2c5a70b3e2e125c5c74509b21ab236bc4f906321b5a5c2c2b1170a0aba5c4c4db02212e1e1ef83cf01892e161d69072970302c406081dc96f7343c07b486d8b9e0b644364b778ee639ac1b14b71801e0d7a574ceb315d23b0a415c82b08a6203a5b5c033004208124fecd4713f92da678283b916cf0fd48ab4b61815a) (ReplayFast.packedGroup 6 0x11de247879f086611dc1ed8fa515121f5e7318dd28f3f464c23b457b857e0a0c42f81030af6379c51c84330f3e0dd488d85a516d11e7e75987d68af70afc141885f020621c40ed879f024e1f5c4b882690af62e444238b51028e2f9a4b8c37515fd1f5e0938f391f2e1f3e0ed8b1318562d445f381990f9e08243eb487190be379c081426784ce43821f2c3e506b1217e043801b010a02a4059817d03ae353415f8f2f0e9e1c3a403c95d18ce25c22bdd1071bfa15ea337c8f5144a29d444a41b192fa25cc65b896a82070afc1418103036219bc1ae871984d227d21aec55906ee10cc5b5835d07ae0f3e2c88d671dee0e5c02d8a9e86ef156410084d721c20f3c1bb8ca88cdf098409382bf189515966ec8652870b317c87e8f431ec218120d8c2bf099a06c438c879f0866063c4038dc30cde15941c2480784d2076c7cb8ced0e9e217a3cfc20104060c8c00c4719899a15641ae866f983a0f5c6b3859086bb35643ce859f0e3106c6266835d036217ea266d09b16d50d76438866f147d06c615f81b1061f14fc8a841b18402080c57f8c5f00323d0c4de4103857e0a0c081803300622dac26c81b1191e17ea0d8c103057e0a0c5b58031027e1364245837715fe3a9c44b8e251d5e06c41ab8c6083630afc0d8880682070d742fd8d3d04d20afc1418745232614e41f08f971bba13346c6830f1a02345c0818f2f0e9e1f722fdc26914990c3e2c984cd1a920c3a1aec2bf05060d7426b84e5040a013402d80530af232f43ce45798a7e2c421aec79f057e0a0c1ae8579040a10cc02d8053080a16ac1258db48af30afc141879f06ba15e21e7c79d079e437484e8d048af32bfc44b85fb0af231861ad885ba1d60cba2bcc3d50af117ee18f8c6113790d7600f802f03da0804202873121ba153c2a585ab0a7e225c2fd885b04960f541ae485b895e13223cfc2bf0506216c2d2859f09ae139420d84330f3d216e15f828310b63a941028a2b80b6107242dc2bf0506007c01781ed0e5e1cc22dfc569158d0bf639a885b0b7e15a42ca429f89ba15a414f8f6505fa1012328c651101115161fa854509a63ee457c49f5929e211c4fa890b0b8228aa434c1cd10d136163b6839298c7173c6314bab921a18dc6c248ff97ba13da3dac8ff0f6929a641e8dc714d11dc61c28cf317551cbe764831d07ba092a196c5a70ee20cb427b45678c5e1cbc6d441b79b4638dc24a856705b606dc7d24deb8cc213943684de78b8a123c0ef85a1165e06cc23a4de3a07626aa6f0c93b059623ca0e9d16f03a537567a78a429b5315646d483e6881f103c4df48ff928a0b2c47f4b698a9e15242b88d0496cf2da46b48b6698b7173c1578e550c05218e42982cb10c51cc654f8c5b0a9d11de2a081df091e268c23b873108e6328e6518e6290bf217c445886b0b8222522bdc1410c0a02fc2bd467790aa19da6e9c5a12219371e4dd84551441352e7188d4a8c5f18bc6a186008cef281c44e89450cee23fa6dec9531096243c4fb85c1145936de1158d0d017e030c2b880470c0d35466a88a208cf7079c33d4db58042167c6c88db31e02152c6d386049b67008400f85710ade08ac1be854e9b630ffc2178d4b9a96180a6d6c18d037a06fc301426784ce11d26d3cd0d04aa0b6c0198da686ef0ddc2b785489b5338542ff4d9b8b4a42dc3c6431b86363f325eec2f917b936462fd90fd0a9126f61be91291379362e39580d69b0f0f847234d8589ce3d6a6bad19500dd2b1e54f80890d2a2b1c01a479d8ab21e746ac85910b3e422c86e43cf8ab20f6c1e78ca921ba167c1f3915f0bfd32a66828d0d017e234e2568dc48f3b35642bc8ca88e531e7422887288923234c57c41d3818a074c2484d6584d6043c6b282829ae721b424a8b2e9ad7173c2e28445024d35960968ae5001e05d26adc6950da216ac0198ce88da31a5401a8d690a921b442a74317862e35a40384d0389a6340a669c3c10db92bde57b877c9973334c436848f10b60b5c73c86fc8daf1b5c1c74ae395c6077c2e2828317ef1684732910c91cb239450f8453137123964a188e50bb61bdc58fc689215e23f2432c5db0dda1bdc3638689103a287c4a190af10ae239c6c388dc903b19e4134894311fa1aa658f86a9197119be63b881d0cdd1f5685e88648cdf176c375866f0faa1bdc3448bf71f3a1fda5fbc83b03922fdc47e45298ab2173450d85289ab315642944d578b6a0b2c7d748e58b6216d447c48b5916a23926a8c83d11fe25142e089e69a9f155c26e8f808d5308940bd86a89a8f07240e788949a7b09a451d4d2587c20cba681c69516b130761eb89fc960f135c0fe8b0697d711f45b6c5510d492d4e5a98159029e29ca5a9ca8702a22db257bc02f22351f563ea885694d320f44dd8a07128a431c44e49d39a061f720a4caf7029229a249fc15316a51e7e3cf8282901b06d440648f787c61342197cdaf03ae1342192c11b06490c6e197831a915b0b4416688ac8a430bfc67a8ff689bf31ec5f5814f17290c1626f83050a41122e271848b1839239649f82cb11ed15fe05780b10afd22c645888e483ab07540bb44f593a613d2498c931059a0b444574ca98b3e32a23bec54f04ae1522220c0150efa1102685c9b90bbe226a192c7410649341e05780929a07073441946518ca221ca676c269108d194648e88cb0ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x284435b89c28207050c08181070362077c14d836b06ee0eb42448a3a875b077c14d8103020e050c0d8836b130e0dde134848918ee256c5a085db0dda1ad4206896686d70f6c14dc1df0362050c14d89f52326242a1aec20111e90a6e14d80810bf50a6e14d8994864b085c32e83ac853709a40408c771b4a088e2ed86f70d120bac173832510e1077e0d881430446040c08c81df053635440818223028606c40ef829b023231dc2ee86f70d122eba192c1cd10c50a6e269811b02261e3486641df84c20c942fd84d30922080419180148363050c0d889bf0362464c0ef426784d22282119c4d70dc5077e0a181b1129e242a0d8c14303be0ddc0818233021e06c42fd907109161d141bd41b1932a040c119810f022a077c0a1822304d231dc26b90711ab606c413482611d72005432e8355154106c65b48365036108ce0a18dbd0206077c31b890d0466050c134888b06f508ce4858c5f0456030c2b8837d1d21077e0a182230206046488581db03be14fc26f883a83bf040c0ef82811961077e08183230536242a0a1c1030286077c5fb85c48287040c119810f022a099c23d83e11d4613246cb849902861ce406b8a8b0d2a42720a1c143130508ce1338223061e08cc1b583e10ab222ec2c842338446099c11981030c6e0c3c48681070f3a0d72192c53f189908ce081811b0e5e040c083847b06ba35643308559046616842cf83250a961054019879488f7099c1edc53f04464542133c82104ce242a1e8c73503be2b8c732851922190e5e38c888084cf088c081826705022b8a1c2c051072d0dee18f801486bb09a4328429b85020052133c1030502135c00a8e7d05ee16ac18a83511b221322111c27d020505c65e78b79029a2a4a0b7cd9711ee35320a1c6610ab208cc34a854b112e369c6e283e122520d6a081c10302e20a0c111826705360ddc69e84330ab20d74393879f094a01340a1816f139e379468b859086ef239451f429b861e3b242b089a684cf099c8c9826713ea242a133c22302e20a0c081826711c2222c33d89711499099e0b882230506040c1338561132a07fc63b8da50d3e176a133c5fb044605c41418aff06ca0e146b485ad03622652111c1710506040c1118433061e099c1ed829b15121f5c85f429b8e1a035a133c1710506088c1878b6b0866099c24785411f1e39fc88d4267820605c411188d7061d088e111826704d21f1449342678cc2249a111c1710506040c2fd907115fe099c11188211329088e4108c7715fe07fc1c280311522050c0ba806d0bba1bcc333822284cf123c28c837904ce15c40e9417186ee1bf40b8829b091234f214dc1711a7a040c1bb83d10dfa05c42b086610ab208cc23d837906f615543a3827b0e4e12940f187cb145a0a6c43b87cf0cdd28b60b2807700ea33040628a9f045200d23e5c5590e8e1c2c4c38c770bb61bdc344886305cd0a6e14d846f0e4d1d1e3e58f350b21155610b911703ee437223dc5590aaa273c68b8dc51bca1642119c5591c4215242cf856682e31bf48c986fd145a27d445486fd13ea05c47c784d905ea31c20b8c10306ee0f4437e8eb313ea08cc3c4827b0a7240fc7c684f90b4a43fc3b084731daa11ec2ce817100ee0d4c3a3459d9bca1b6a119c10306ee0f4437e8a2d13ea09ec81f8217046229d4735816d0e1605ec2ce81cd17b62f341198b0294eb28bc6a48f490f9640dc38548f58f1a323a2cec8f5144a167449e4a2d84d227d62ac84d721c2207429c91b6903b341481f822a8dfb0ddc37e8a3f130a31dc2ee881d0dd91bf637e85fa81030c7c0404943888e25b237ed1b302060ddc1e8856104c219746d2827b08ef00541aa8a2e87a30f441f0848f09910f4624783d11e9a14fc759848f0b8a077c54885a102da1bf488688971cc61dfc1af43d1891e11dc410848f0b8a077c54884c90b421bf41e88ca3221911de13d8e7d0fd600521bbc47706ee250c4dfc9a71a7a26f62ac83d70b2242146a484ad1b8a093c6ff48d38ab2437c2c590851a92039c70288d2934f253c69e497d8d121cea4a7c5591ab2167c86e85491b4e37141dc90fd095a00cc05f822a9287040c23b837711af34f4386c6610ab2235c1ed8591210a1d8c5458e1b0e1a423a46bc5591ab2167c1f0909d0b2245bc12f437788ee464c1bb48a1914222a238fc8f50e3e2892450c8d7129d0dde450847706ee242e134899091af25f4485437786ee18a2450c82108ee235c45087c5128525f6509871f1489250e1f085390b2636347ee8d49189d249e29c87b891af09a42ac84d711420f6c84e85911a2e3a52450c5591d22438426b8da71b8a44a4638447788ee28fc63b84770bba1bdc58f89428cf7285c33d8c8d1459222e0ff8c770bba1a7e37b86890de6199c34f873b10e33784173485f864644023e7c881088e222a0d8c5dd0dda1b1c0d8447784f611da38cc9a711ae26fc38f89268d3f217465988a088ef040c23b85fb002a39f41aa865d1d4a0c7c34f871913291e566d389bc8e33098463b85dd0dee1a2417581c702e211b4517829b10ed15ee1308a2e88ef17ec00a8e7d06a245bc4108315099236bc62f90fd0f29040e42f8103057e0a0c2bd84770e321f3c1348d508f9f3ce42ac84891f2e1e7c7d881270f9d1e7e2198b008e330a0c23b820104061c6483785590e4e2b1c6fe81e31981) (q (ReplayFast.packedGroup 6 0x41460f8dd9075a3dc2254c10304d60d64248410582061cac13585cf0b56014c26e80210c9e15d44368e9b1db2140c08283d509520cbc19080a90ecd014e010804f020609ac2e785ab0a8207bc5b5820509ce0134029805b049612242bc45418042013c08184170882049c2928c3d0a82155471e8ddb0a4915566ec83550ca51506081826b0b9e16ac0278021082e142422081270a4a12246878c3d03b614ac6a4825f15e604f406c8a670e161f62295c127145d122624489bc8883040c1b5872b10da2cbc24c852b187a035c39c844104e914ae29f826107aa00346b789aa8a13040c2e781f50bf21242122c26b1f72081402684330dce09142f48c5a848b09ac2e785ab04f60ac4122850706bd129624d84ad04be02dc3c94021820609ac2e785ab0042137402789828043013c08185cf004207bc20b81030b9e09ac5b58433040a470c0268579187a3c341f2c27b20f10086081826b0b9e16ac0278417094a15041f284e700420bfc2aa8be306bd0f9625281030b9e09ac2d5804f082e1504284852b003e00cc2aa8fdd16223fdc1f28d4c8aab013c2848103082e09ac2e785ab094a150404c8e9b0a5630f4897812706d615546a680df1619155608185cf04d628bc6ca90851155150617c8331003e139a252c103009e142474d84170a5630f409381db04d6173c2d5836b09ca138c25290b707ce156471084a30e4e0b2416c87230e8e11bc13a870b23c2299c61b87dc8a57049c292c53f04c231a2284c04f020609ac2e785ab0e56105c28481ef0a472dac10291c309ce01343ce85788a13040c436872b009e09ac2e785ab06d63a6c597842d09be30f46ac84411a1e04f4370912f0e41137e29f8261001912a61ea838f04961dc43a690be894b1e744c2449b815a3f2a248c1031d360a547154377978e396a1acc51b0bf1013e081826b0b9e16ac76b84db0542040c13585cf0b56136476b804f09d613b410182679622353405880e106b1013e1bb841706d6013c27c8539091d013e20b837706d6123c133804f06a6353406f880a84cf040c1b5826b1dae173c2d58377082e13a42478103187a307c6a49091210a099a247c12704c228bc6ec8b0c86ef040c13585cf06ee16aa23dc5f908ef41cc30043599fee0d621bbc10310da2cbc1bb8c3d0a723774220d0911c9e1d2c268442d8c563cd4268437786ee040a1d6c04f19ba31aa1bbc4d90e56135c4368b2f19e6298c4c741058c0236b4082436b86d6040c2e7862e86d7333408185cf04d60c6c2d2836b03da341468680bf0fdd0dae081831b06d60ddc1fa8d6b075a09840f083db8a7e31a20f0c1e108d61bea1d6cc3d09121c9c2ac81ad03f50dde081831b0b9e36dc0178033080a10741bb83ad11a615647d18d58875b040c18d85cf1b6e00cc0178405072f3b244c243778206173c1bb8569068e1c421bbc1030b9e14fc7648d5886d7040c18d85a5199a13cc1b583f513ea35ac130847686d7169408185cf04d636dc0178ea511fd0c6e2e79125225615c4715430f885a0d6a16dcba3154902f613080bc851b160c074878284eb15645a7859084cf14e45a789aa84ab043c08a8034845b01dc062422383de394a0f3c5710ade03120dbc5cb0ad20784300836b22bd040e08185cd036e127c3018609037a3b2a0dbc1e7036e099c296822304d22ec423e810323521ed20dbc1031462040c0f381b7204e0b6c12a41b78636079c08185cd044609a41cb822d036e076c13a828d04d20afc6d6830f11510a3615f87ff10d60a340e68109042e18dc59b426784ce088e0f381030b9a36a428485590446093c1eb85908637040c518831a85b7006c05480b3016a05f433085531a9a09a415f82db0eee1d7c3d2872c84ab2ec43b4878709520b6c12a909904d219da18dc1031c1a08b2187c1db039a2ecc0bf8a12851b252445f886b039a2dea116c10303ce088c48541f983f208b2111c5cd1ab1079e08181e70bf613742b48ad722d5079e2fd828d0446079c523890f12a62bac64b4223851a088c1878905193e217447985b11f110c3e2da85dd0dee1a2443882e705d60b2c4344223820638341468103130a09e446485b51f5e088c6f082cb08a6249213cc3f309ae41c418d8f77002a09e474f428d8d96040e08185cb051a2ec43b4855f0ace465c0e2863321321e1c16d824f061e29542998f9f0b1e148c2928f7f069a169460f843322350c3e3b48bb1038a0b6c127855f0a663eb2146c5fb051a0c3c081837715a614bc51f437784d213742b48ad306ee29f4297898486ef09a456985690b96137456b852b11c632fc37d84430a5e2192146c103051a17ea187c30f02061da45d881c505b6030c1278377095a158415f853318990dde081830f17621da431991970abe172c1bb8b310a66148a1bbc30f02062ec43b481c505b602bc692430f86ee28fc18781031eba242a1bbc30f04d10dae1dc86fa861f040c2e5830f0ace4262187c1030ad2172c26e8ad70a562b4c1308347069e3b0c8b18db703da107408c82bf15410a360f0849b0ad23fb416d825522d1077e146845903bd0a6e4a1897e84ef3e0c4dd4275927a280c38f889483bf114444241038206077c69e41038206077c3898275061d09b68a9800c83bf040c13b81030b4e077c7c685fa83bf09bc13685a70b4616a400a8327088106c64ec89ac8287) (ReplayFast.packedGroup 6 0x99c10a81f508262bbc4c1428d8b0a0a32133c10304d6173c010811304fa41e20efc11b0226340c6ac402380420a0401140db87b20d82011c0210206077c13585cf0046036c13382a11471099e48684dd0dbe3d6a0dbc103036e00820efc1df004600841309153199a099c081826b0b9e036c0ef8ccd22ca0084011890d0b2a33a42d58ed70a2e141c655835f02df012c0b742a189aa274427b41df8206036c01080230c6e173c135826122a601a48b281df04cf049c58641df921a16546748ed7130501a61158d0d00d1036e01082810206008401186370542040c13080db0042008c0db81270a5614946ec8797063e194a0dbc5cf04d621b4082c06b16b901a603482b481ef135c4e8801481b7040c01080230c6e0a844c781030b9e008406d80f904d603cc15a912501ee454c13084d70a7e003206dc0210046047402580bd0042008c08e8059121a0a5c4c74069817e01aa029c8550871008e03480530046036c1fa81b71471036e03480530206173c13585ab09ba28e2034c05302060984010811b0b9e14fc0828df70cea173c8a980db00d1041629f811b0206173c13583f70826099a06dd15306360032029c1030046076c01081130b9e09ac08280530eb613540ef827f0e8a2ac4059800f027a036a0efc0210226040c135810500a63b5c2098aa8820b453c65891af194d014e010811b0226040c2e7826b00a6340c5b340538042044c08185cf04d6014c2d583f7020a09fc3a28ba915610416010810304d6173c02985ab05ee13da029c1030046008408d81130b9e09ac26d84d90f1a148467a80a91a9a0fa4191835a8047008408d872f02060084011872b04c2173c8a980530dfe18bc140800c80a7040c395802104d6173c4368113027a008c2ba875b00a6041417b85a5023605bc59781df0c5e09f41408ab10b32144457c8c61098e036e06d871683bf040c395826b00421d6c4368b2f09320df437d4105a2a6046c1308113082a37dc3b3912b01520cbc1a8800c80a7040c135802100461d6c395811b02263b5c17b829700a60f747b840538042044c081826b00461d6c3958ed705ee046c0b7886d027a014c7eb827f0e8a02a40eb89fb0e2d014e29780238042046c0b7810310da2cbc24c8113027a1cac2e7826b1fee014c29f802305ee0d7a011c0230205014e0298105229d014e08185cf10da2cbc24c826b1fee0084089813d0e56014c69a82f707ee0a5c62282d718c21d0c39487c480a700848a981030b9e21b41358113027a1cac0ef85a505ee0fdc14b862f188a014c13f8d3915610a5e83887450029077e08185cf04d616ac04cc4d7131d00b6015802d09cd01a654e800c8047173c135827d0415008601181df0a06008c0ef8103187a008404c8069052e3f746ed8d492122478214bc1030042077c011809900d2173c1358fdd07ae3fdc1b04099987a16942e7826b07c901a601181df075a0f5c01085a506d643740818d8b0132049c0ed83eb1d3601a42aa8a670dae0c1c122c245147501a62e7806903860a5c1f843ad83be464c01142458bc21bb435a840b1025077e1b5802103be16948b18a3903be3d7401141df83be098404c812707b6008c01085a51e9609148d28518848b00842d280231e96080c0ef80990206173c12283ad006210c404980af0162126c8d34431863e3dc21d6c3950b4a3d2c10182010206173c135840517ba14846b483ad00d2311416b83d9100a0e421d6c5cf017e0b645464245804216940118f4b0402040c2e7826b02020eb20efc023004216941b581030e5621b4597849903be458c2ba8df9013209141cac029005a1012122c76d1b0a1d3426841df82061cac01180210132041426f84410045041608185cf0b4a21b403482451e950266764802280a70984586402386d6014c8b2898300a614b4029810500460984093852f18d1008e08280530042040c2e783f5004630f45d884310949008e010839501320fd41fc818f07ee040c08281db06d6014c8b285a50b9e09844aa8745015202cc3e28d4d00d215040ef852f004515063858a670e1d04160298adb06d6014c8b2898e80a7014c01085a506d6041486e8982820b2614029c021020a150402980210b4a3e32029c021020a014c2a0c7330a31014e08182610042169413585cf020a2d64029836b1d3613cc27b83550a560a6414a8c450c0606b470041058042169408185cf04d6041461e8f8d07cb3c341d6c27b156104161b584a90041014e01085a50206173c135872b075a47147fb83e5020a014c1f08c60820b0eb408185cf0042169443680691f1a080408283ad0042169413d8f8c885b14e46ee43e5820600841b583e5130600842d290cd075b040c39580210a820eb421684df96d62cea216c54106d610b426f43e58e561694372854e875b040c2e780210b4a21b4034836b04d60fe459781ad0a9e31141f2810310da2cbc2e780210b4a01a4135836b035a153c62285fd083a150474d8491075a02f22a0c10300421cac1b584a9931e1b94700448f8ad243821f2cd3907c90916100827b020b16941358ab117960852029c77f17b9013e2a58db30e610086081804f00a609ac7dc8021040a016c13d82448043040c13580531f72008420b836b0952041424785038abe3e7a082c10304d6014c7dc84a91d363b642e785ab09ba008439580d704c2))) (q (q (ReplayFast.packedGroup 6 0x1b5a074c1030b9e09ac01082b7055a0b5c117826109d216ac0fe821301771e246254081a0e20054583808106a2454c07480c503ce0de40fd404f8206008415b85cf04d60ac4011815d022a046457280bb04020264290835f0042008c08a8103056e173c572826b01760804290811901320ab416b82b102ba318c27585ab06b6013c1ca83d9131d02ee0818021056e173c1358023022a046457288ff09ae02ea0e5c07701b5008e0108103004614fc15b91508047008c0818021056e09ac130878b0b9e2b941008203009e072c65c81d703be1e3413241df8f1231a20ebc103039609ac2e78021056e2b943c582010406013c65c802318c606242758265010a154c3c4870b0e79072e081826b0b9e008415b8ae50f160804101804f00460ab416b8c630132072c27585ab080a0e546b4898f07b2295a0e5c78b0406080412380bb8f861e3204cc4ed17b9013e83886d080470084081878b0b9e09ac0118b590f9a13b47584023820600843c58a2b1d4a008c51c403d840a00ac2e7803c80470084081878b1d4a08140f885cf056e09ac26682ad05ae34145728ec90e610086027810500460084081804f013233348b280bb147103ae042800c8177173c13584d519d631644e8820309ed008e0108103088a075c05d8023039502ee0818099009e00841358ed7199a123c05d87c30ef102ee248850d1589026602780210132157c8014099809e008404c80bb1471035e6b78c1e817713742b4916a8133013c1528020809f008408185cf013202ec02781eb1e1a34e42fc80b5017e30f471b8e77093e06340e5826b17161ab409b8da117f1013e08180bb01323c4401085cf04d6013c06b83ab187a129c5da8215015207dc31b81f5165643742488e9b07d63fec14c82951c6e03ac5c3828f071e35bc18381df105628ea0efc1db14ce091206bc04f0176026478882610a7e035c31b8215015e355400640d7809e040c05d80990042142474d83fb052a38dc0e5404f820602640278c3d017b40fc10a404f820602ec04c80210b9e013c31b847a809f3c4408185cf0a12124474d85a507f60ff41ff825b052a3d2c0278a8c8177026401081030b9e09ac59683f303ee0d6423b409981320a0404c80d70c6e243405e8103017600842e7826b03be2bf4273801b00960164028906d05b207e40ed826716be0d8a133c3ab0b9e0a345af830f0bfd07e60108d870175077e06b80990176040c01085cf04d609f41588137023a016407bc53909f1035e06b8103017a02ec0108a31094e09ac5968f67187a026407b825f1afa06de7e8898281ef008470681030b9e09ac13e82ad00422f0c0ed83f3165a129c1d59153082a03dc17c802b09cd03de61e80c516be164c1aa80e881af312405d40bd8206008405d80990b9e09ac39b866107ce156450d82c91b4602f407b81de817b09ac59684e515f102ee04c82810206098404c80210b9e02ec51880bd0a7e035c31b8afd0462014400640d78042383404c81030176008451880bd0b9e0fcc0fc853f04c209b205ec0bb017a1e5c4c740bd817600840818a01017a026448685cf131e3d2c18f85a51faa035c0db857a81af37641ab8390817b46b401040bb8206008404c826b0e6e02ec06b86370a7e09842e780bd1bb23c9c0068d0d0569035e089811b0f7e02a46a680bc8177008408185cf04f203da04cc023020600842e7826b0132035c05d8b6b03ae099c11182d9059228ec41582a085b3173c8258db10569099e081802108660eac61e85290cc215645c383ce83af040c6b980208177008408180990756111406b8267015242440eb9071010a1cf429c80ba854320c462040d7804202642538103187a008c51880d71ae603ac1508a3b10560b642aa83d7051e35f451742d983b620c45ff42a18046026408180211462035c6b985cf07ce0b240efca69105630da075c0210a52260a06bc0990fa2040c0108a31013209ac61e881d207e3e3429c8b77001a035c27c90910ec1026608180230042026422281de81330264081802101d6099c8d282a081d703ac3388bc88543026408180210e66099e1358b8b01ae1ab204cc10300460084518809903bf35cc0e540998042040c5188261004609ac04c8f4b01ae135c26c8a01234a0c642748f711ade28bc0dbcc0d1499026604c802102063a6c2e7826b20da13dc2798db1068e10f415a85fd035a0b5c0fd90e1131d035e2e78bf9026e063416c82b480d31a8c2c640239d3e008601082810206008c61e802101ae18dc0348215020b14cc2af871b14f101a601081030046173c13580690ed20b640824069836e008406b81030046173c03483d70fa2122457e8059070901a6081826b0b9e008406b863700d206dc01181df04ce0f9c86e82d90b4a09f4035820a84cf00844868cab020630f42e7826b15fa2eac02584a30a563fdc12f80e706b5077e01081030b9e09ac0ef8b971561077e13e802081af040c0118c3d0042173c13581130236077c13e83170dce316c66682d90bd2035c1338bb10a8a1292133c10304d6173c08d831704fa30f4105821509120fd4209802b1ee22e1c6b786d681af040c13585cf062e1ce401a81f716b2437406b41df8042046c08981030046173c13581df16ce0a845d887690eb60b64133820f15f233d40548d2509590a86010810304d6173c01181df187a) (ReplayFast.packedGroup 6 0x1bb435a88070e661e3409b8ae71f1e12746c940e9813202ec18f85d9003603ec4c78f8d060e176400d85bd0bb61bb433c86b51326201c48c80e921fe166c0bd909481f7135c73e862906aa09845178f11020208345fd40eb8bb2006c4c940e98816257206dc84508ae270a05ec4db09b20adc3c58367021e09540278d7481770c8c55483231c86026453b832316fe046c08985d9003613dc135859f0f1a013c0599195177502662ec803d06f609a2023d07104d100f601e801b131234bc4568610807b00f402382690b5e177445682df0dda154433c90e10c52089489e88c8808f09a4314891a807b006c48f8d57119900b62ab85331f2100ae15f828280474384748822b01863a9a010c0ad1fd5006e01181050042040c00d8023094e04d415d82b7187a09ac63185cf10f242847888bb5041607dc3c583fb21ba00ac1ef8047051d00ae08180210046006c15d887921423c440fb90dd207e260a00dc023020a00ac08185cf013209ac01680210046006c15b8c3d1e1a1cac15682c90f9a00f4040cb4104ed00f661b8a3a805b040c01080230036026401584330b9e09ac15b8c3d18c6198401682750502013468b81788057040c2e78023003609ac01083670f16043c01685c5013204640408021020609ac01185cf00361e2c04c8367021e00b451d8021020609ac0118c3d0b9e006c01e878b0232026410a81f506ce043c01683eb020e00aa01ec10300420adc2e7826b0046006c3c585c50232128c7fb82ad0562057401e835f06b62d7c2c480ba807b0084081878b0b9e09ac15b82b102ba008c00d8367021e00b46bd8c631d2e171404c811905f232ac59482551e2a11e41c5803d01032d0451d403d938a303a016c5591bd61c9c2a4846b0b5500ae16789b68037026401181030042173c135802d08662dac00d802b080a16ac0f78223137a148a015c02100460264016801b0206173c13582b7187a34146318119082e169486e84a5083a17fc720805b1ff6081401580c500ee05e46e681b68037040c61e8c65003600f2016c103004630f41358021056e318c2e7878b01020ac40ad815d1d4612942ff8e411fee00b41af858306b500b608185cf04d6008c01082b718c630f404c878b01020ac40ad815d1d4612947208ff70bfe1564087811905f22f74655802d01b616145504099817a040c01180990b9e008415b8c3d1e1a2b9407482030a720d7484881de81d3046405340bd820609ac01185cf00420adc61e8c6301f6424421640998046040c0108c3d013202f4081878b021e04641b382b70b9e09ac158815d01d627d46bd80e90f1a07f413240eb8206173c13588ff0f1a03a684880bb8f1228ba04cc103004630f405e810300420adc135878b0046173c158815b1d45008e08180230042026415d8ccd22ca28e4081826b0046008404c82bb026a02ec15b8ed711d2003c3bc8553220902ee6d18495053902660818021056e454409580bb0046040c01082b70132003c286812c8133040c01082b704d604542e7802301320ab407591651471026605d8281017603a4007802302060084135816b0a36062426f80e90046040c13580210176173c15b81750312359404c41899d4a28ac6dc4175817603a4007810300460084286828102d70adc096ce2b0bd205d2074c0e902570a0405d409989aa026427840e98206008415b91510046040c1358021056e3e9c2e782ad15ca03a414f8a39022b14bc01140e98176008c074802b003614bc10240e98206008405d84cd0b9e2f041cb40bb8206008401183670f16043c47480e904c202ec10785bf147102ee081802105fa0adc3c5810f02320d9c2e7826b055a03ac05d826b0f6e151c0fe821281d7350c0f0831a81d3040c1358021056e008c1b3878b0232043c63185cf01d2083c10880eb025a05ac3db825517ba04ac17f83050ae604520b5c0b7072a12b41ac85fe825b03a4666802311d2141c8b18a3881d7040c01080e9199a008c3c5811904c204b407580210046040c074864f04222a2a096c1030b9e09ac28385ab072a2c5a074c02311d2040c01082b70f1604642e7826b055a043c7d3829f1471011e6b78d772209008e0818021056e008c85082bb1e22173c1358135041621e43c580470a7e09845e58c63067e2ed403b91051aee0032023c3fb03ee3c447a584a88047040c01180471a7207ac0b54047808e14fc011810304d6008415b8c630b9e1e2c74b8081025a0dc47ff80e91fee2ed405481ca825b040c010802304c2011c3c5853f1e2209b208ac22d06bd02063c581190b9e02042f486010bf21c040fa4081856e09ac154820b0e0241ca023c023020609ac01082b718c6173c0408d3904023c3410182a90bf202d4061812d0c0e1d143c68047080216aa040c10300420adc011826b0b9e1e2c1b38119021e013c7a588ff22a60f4404040e9816a083412a40819e2209846d28b0c809f07dc3c680b50429008e0108023009e0a0429f81030b9e09ac15b82b102ba3042027c1030b9e09ac01082b70562008c0ae811515ca098402783d1010208042908c4d0402040c2e7826b09d613bc132835b015202dc8d283e88103013c0108023022a040c15b85cf15ca02046cd84f28103040c01082b70046173c13582b1009e0f44130815b02ba045408c8c6315ca062415682d7010203a449191a507b2)) (q (ReplayFast.packedGroup 6 0xc1425c8c2a86370d54617430581b230b41828a9701bf037c60b4305982e038c11b8c29073e031c1828621062f1acc1e2430f832a2ef2182cbd30072485461542ff86922a5a169c2c71845036658280d9182d0b1e1a38c2e858b2a5c161c34f185d0aae6138207832a081c5de42819e8a2ef2132ce97177908ee0ac8c2a846f039c60b42358596185c354409b99ae1f6a046c9490502228c4c6808d059a36043418681146a19e46618235058e0b0c522817f0b2e283413285f4811b0b344518d810d0619b433c8a45131a28d426b808d04760894870809b0aa22834794817f175902364518a471b021a0c33c82cd0556289451a898d0d6a023411b8cbd058e0b0c1838329032e166c20742ab91463604341898d148a1a0466182cd055619fc50689ef053e28d2155c48102fe0b1214fc4d706ea0fec57b42818036292a123c29f145d009e013857c83d3120c2608adc835b11bc87e418788c612aa091c2d313b904162d485a10209028604581871ec602841c1837d0162030412340a1830e164c7b1830505fe022c0508d8f08e206b40918fb309aa016c3c78d3b211a0dfc1dd8aec824706b405082811a923d8c0f4846d1d2e048a0f4ce25210a0dfa091c4ed1dee3d8c17f908506fe048c84781e91a2e09ec0b98f2f002e31ba140c46d1e1e0aaa12fc4830e1106b60c384f317ca162a050c1ad09e6022c050851908e906b67b185a509ae3f8423a40a188de06b40508305030e0bfc045858b1b1a2f9427882f500b61ea4140874504be42b421b8b60860b022c3dc429b853625820c3c08b075e0c5c26b8e7d1c4a3a9c17a805b030e14643d44187862e135c7128e7d060a08042d083af1d4e022c3cc8475030e0c3a18bcf85198a3efa182c30509ae022c187d1b7169d0c161d78e251d4e39f426b81ad05fe02fc0e184a1060a16342ab830f062e0c6613d85ec862f016c17a808b12a10c3e05f8f0d055709ec15543059cfa135c2c38d050a950bfe17f83e70b86006a17fc2ff05ea0c0c278853700350bfe1bf8fe1077618120a0c625172504fe0a0813f015a389a17ec15502b229920f6c1ed04563bdc5ad42ad855a27344f442f987a6091a17bc14f02a22a3a16dc1ed04563bdc2f59082856711347ba40c39c02030c6824015863e005426b86e31eba1b7405883cb05660e4216cc44709060fb456e842b0e061c1c35a86d31fce183a16bc2cf204237ba08ac6ed0dd61b1c6618114859f0e6c37842af8c7e1a5c21383a9237a2e9a156c9cd0f210aa60ab8a9b02a22c72150ca6716360a84556815514d50a8658d8a5b14bd0a7e16d842516ea1454537429d96a62aca013cd11004d0a3e1ad84c9077a3fda0a5cf1f1642055c0a58a72851b1a6c05f8cd48507294c8848d1884f301740318aae84431684110427785ee0d6a13acc25075230b2096c27500ae080409686ac84eb09ac1418201040604b40c242739486375406a89448207167c081412d8b4a13642ea876b025a00d2138c2711d6904468a3833d022109c668d86b6845b1754116426d87aa13244438daf044612d2133c4d70175029e29c90cd014e42ac5c442658aa2097626b8a7c84b714ec2e4410183d6040212cc4f109e6016c0c241d583d60752123c3990b1507d6166848103ea05fc33e42459996428a11cc5d3167d08c683c8d391e1a0abc117c0bf0279000e0018b48845b09cc859422381620dbc1e68c9c844316942d48ab0842b301423a421396962b72107c965105d082e8c3806683ab17e4787859082c704d439f834102c629c45e58f6b190a083c2498221018a01d40ea41fd99a615220fdc373006906c64cf81b0813302647e941f9964610fa0fbc351082907d60bf875683e3322427e8c3483cf3da45f58d2283c311f435241df8d16370208ad143022a1eaa083cc790eae064c75a403d8bb20034437803d12f2073400d89890f5a245a01ec00d0bb2006c4c4803d10de34bc37b8689020e256c53b8f9d1005041e00685d90036262401e886f1a5e1bb435a81df12ce103430981070f16200a0efc03d001a176400d89890b5e21bc0d581df1006177c4b7403d8bb200f20efc143130904ce21e825d026603120d5c33b0356096415d41d787ea09c457441cb9a5e06de8d886f6835705d419b41898e72219a0bcc5331a9d05d6481801a82d714bc5b8407f835601fa061c0c317a1050e1f0918e825b04dc105412b91f6134208ac55121b1041610782b48207169457a40fb92ba11244b540eb970a13ca074c2091381036e2ac90e0817b0ffc2e690411eed02ee1ba8a7d0dba15fc1da8c9c8133114c507400d91d202642ec801b001a0adc3c580bd1f1a3d2c1309153180e08e4584400d8176003400a80f701b6003407b8015017602644c78f4b0b4a167c26c80e901d6211436a86f50da61bb435a80fb0206041423e8a29217a229a082cae1087d040e4e18143142204244488481133503ee53183d504961d8c61f836d0ee103ae05d800d002a03dc42289c313e6184c45340e98bb2006c527400d813202ec2ec8327063e1dcc07480eb131e3e3429c903f0b4a08c4006873312ba191c229859d1d4625ea006c01b024e321c00640eb8132176400d80bb01d20c7c13584d71cfa18a41a8838116563054058832f181903a618f8315064e0c1c04c80bb0bb2006c07d898f1f1a14e407480eb0daa) (ReplayFast.packedGroup 6 0x2b440254127984a051c057831b152e049c068839d000212dc1e24155828e2b4431086b30c3e196c0648001096e0f141cf839b185a309c7a2808b177a305c072815517a5059e231818e824f1abc30e836a81fb000425b814701f904961a98a96818f0e2c0ec4039808600160a38ad101923622000c005000202bc01c83890a3900e6000803904762a5a01ccb05000200e46118c2f0696309417680c9028e1c72002c0051855012e0638b04800b30bc057800500f22a5c01c8c23184e0bbc0008147069630941d180c7160a2b4419f8619083e10843458c2d06d20ecc0e18c08800b309c01c8c230002051c5be800506960d5c6158c25152e109401f90e90d3a1a842878621150648546898bbd03662f4a002cc2b000a012c02b8c10800b2df4000819d000a107c2118425185a30941d9834d024a05dc82285ed00350496486812719c20d0a002cb7d184e077c0a38001069a3094874869d0a1e2a0c5de819d1596059c5e981a1024a001487486990c1600e461182ef0619077e5be819d028e037c30c863f15062ef45658e6502ed037e54b814706f501b61c68b0480730db4000cc29007230ac25f8bd3000201b46164039800230b401c806d837202bc0ee403980da308c18d8c2917a6034c0008c2d00da308c02c8147152e031c58280df15a200e40bb862103861acc10381d9a432309a063c0af1aa900e60698147007238d2000cc29185612e423e806d184601640ce8147018e2f4c66d8b7d0846000454b834902ce10f440d4001828e00040dec2c7184906ce2318542800303440d78001055e3862063cc29185612e423e806d184601640ce8147018e2df421181b310362b2c21e8bbd06920dc443041b3838e0c6c0bb40df833a051c565830f0fa5031e61480af00f22a5c37480d3028e1abc30e8ad11c2e2c146018d67182d01b66158c29028e02bc0368c2d09720e7c0638bd301be2df403c8a9701fb306c8c140df834a034c1cf84b9028e108c06f80fd090e118c0d98bbd10c20c5c32441b3828e03d466383c5037a1abc65d8c210c860b5409440df81a61b0c35883c4818f30a40368c2d073e30ac25c8147015e031c5be842301be06bc5de85430366118c0ec848702ce1b3454b861d2305037e0368c2d185630a40638b7d0846051c43083790a1e309430f91830589031e057815b1cb901b60368bd31b2e02bc183806d17a6037c5be81b91852051c54b918303b2186431f868b018e2ef4541841f060a0d3a06fcd3300f234b2036c307185630a40ce8147015e12fc0368b7d038601e454b835b06c6460c67e83bd086a186430f846309661a2c701865b05ae336406f8c270f122ef417d889708d603942828b0500a21daa036cc29185612fc069806d177a03d40df8f4503be331a036c0af028e01b46148c2b097e078e072836080db30a40368a97185619646af90ed066d01b66148c2b097e0c1c0a380af00da460c1b186210d661bc41d08c311c3a305a06fc3bd03c606fc61380df09590dee5688b05189a359c60843799a422b621b8ca97028e02bc287861f06d72b441b0cd5516090d3e2558463028e2a5c8c186190d1637bc61383b9208a4154259420b89763bb490a419d985606746148c2f04160d846118ec3069e30941ad836b084a0de40ae8b7c869f051c1a78a97230618843598371059e309c44b850b18620e84378436b86c23b0c611820b185e30ac0ce8c29080e051c1b58c25069e2a5c8c1861f0d1e116c1b8c4bf09722f4c61683bd19c50dae1b08c23185606746148407028e0ccc56c835b0d3a1a3c22d84bf09722f4c616816706e10d861058c2f185606746148407015e0c741898355068e2a5c612836b028e2b4431086b306c210945be8d3319a22f4a1b0c14715a2187c34786190c7e0cfc22d8c27097e12e45e98c2d1a6606b41b08b7c84170674617837b184a383420f8c2b1852101c0a380af0a3a2c141058c2306260d5454b8f19067e143c3478c2708b612fc25c8bd3185a06e40d681d9177a056c5418b7c84172b64021820a86f738346148407028e0d3c1a38a9718463b0c01f91830886186c613860b06110de62108425185a31b45be43718372444a1b7d18305de1ec430d436b8a3a2c120cec36d06de390c761819d080e30ac6138c2f06ae0d2c54b8c2506d630b41d984ad0aba305a1b7c19d075e0db4761907b08290db61a88c2e86d70bc40a384210c1a0cfc5e9851f160906760ce8367984a0cf61a58c2e86130bbc185419d9856101c0a3833d17a60c7461184151d860bb41f9860d185a0f2c256819d037e070c5de8b7d01e2109409286410c160c221b0ca8317790cf618e833c867f36ac568433d9856051c61184151d860fcc67285431a6630b45de8b7d08463484566430599b2006a155cc2904770d5c6174237815e3742047c0cd1afe023a0a3cc17028a051c7228bd282ab0e841cf8c310f0230b20a3c145015e08ec54b815516fa051c6ae8b4482ab08dc5a28155185508de11d8a97015e01e206fc4631bdd03660cc833c818f150c231846f1bde309a057c0d9015202c418280af018e2f4c3aa8c16818f037c54b803918560c1411b8c29097e485430d86210c461acc11b8c29018e02b45c9808f078a2d141cd82aa867b081c5a241df984e118c1cd81df1bdd0cde1618c24806f0654231803717790c1611b8c29185a)))) (q (q (q (ReplayFast.packedGroup 6 0x305a004c0371842068c6158005184e020c0008b45049200246118043160a01040658013024a012602e8048808700dc6108249034630ac0028c27010600045a28043152e017401d80cf0093354c90a40438012308c01b8c21049230ac1a48c2500c6010c1c68c28808700146138083015e034c25f8049227500266158001168a1024021805f00122df40028c2705de00045a28045028e0c2c34686930d1618ec1b4810b08c6064c0c88bbc808700146138083185600dc61081a3049200e454b804301a60aaa021c005184e020c0d1824905de00045a28409008a3584348830a807301740678d53007100de01b8c17049e36546174037985600146138001168a051c0578c290026034c25f8b05006e2a5c01d8043242a308c310804980aa1acc0638094806f004c5828c2b185230b40008b45006e309418d8c2300ce439201bc0af010a07141de80c5049e305a009c001168a0664009400580022d140028b0500f20e2c6118389185201645de80ef015e024c0008b451856051c024803680f3001458280af012d016602c80fc80cf1a443578cd080b301646148005160a35bc54b80d1014501660028b0507123cd2002cc2b00022d140a3800517a6066402c8013185a019c5de846f095e308c20490e716fa03b43a84067800a2f4c02c8c2d00022d140cc8013185603bc0cf80670386036431c866300f2308c32b84af0c960a1a002c07d01ea30b40dc8a97000a2ef4237818c800b00045a28197000901f607c834d01f20edc6158001168a30a40098197177a33bc5be80fd019a0e7c211807c81f308ec6128c2b00022d140a38c29002603340cb8bbd19de2df4087811d185a12e407c411d88de0ee40c58cf6821f051c25b80f901fb30b42378c8a81f30e741578dc080b303d40008b451856051c06581a5033212ec00981d106a619646118d5f159a016207aca970192028e6158001168a2a5c01d8147014630a425c839f0791028e0008b45152e00ec0a380730c321a5c1b68c2b18462b341b3408f868a3092009cc29019a00045a28041028e30ac0478c2308123d1c31386250026028a047c08f05fe00160008b4500820012047cc2900022d140208c25073a023a072c539014101f603e8001168a051c05780ed035e18b483f823d0c820ce43118b9317a5037e5be80df0c7200045a280ed0332051c1a98c231be630aa06fc00102822d1203cc001168a064c0778147185601e46f98a9706a6308a06cc0af0f460ebc0008b450c9a060460b875d049e0b0203cc001168a067c3348c29019e15dc61184af08c6197a033c19f00022d140778b7d00ce2a5c067888d0aee1934611818308c612ba033c00116fa2d14077814706a6308c6f986350c7e3bc402cc34d1849015e2108c2a809700045a28147038606e40df8b7d17a62ef40c9866a8087460c6ce82ce806f2a5c8c1861b1a8a0432000c0af000201640218b7d01e600dc614804b1e4e019a025ce431a66134201bc037184a012c1a6834b01bd012e057800107aa1474582861f0cb6010c5be84b7028e012c5e980e508da2ef2025c1b502b6131c5974043806e30946158001096e051c057804301ea2ef4025805718520d2c06f86190c3e18fc32d8861185a0f54263851d17a60394582405780962a5c02180f5177a00dc61280591846051c07e918307421864618863f1cae107c541404b808602bc0878d5c8087015c5de81a7009601e454b8bd3006e309402c8c23000212dc0a380af069a30a40698d55160a010c0ca82a680f32f4c02c8c231856000425b8147015e00e430f865b03c5012e00080af009630b42638c291b2e019e54b815506c1012e02b8bbd1856051c05788610a1e187c0258d6d152d012e0a3804a80af39947388c2d035e30ac211811f006e309402c8c23000212dc0a38bd3099e0d3454b8177007e00e410586190c3e18fc347812908b60a142038269023a063c36f8057007900e601f9214806f01646158001096e051c01b8407082a03e401c8b7d084a448c36086970c7e0abc8748a83185a0a046134039806e016420a80f91c86101c61182ed1856051c6998bd30c1a30b472a815d152e00fc06780730c36182c0334037815e0d8401b800100f20f546144037985601646118147015e14745828039184e03645be8f27152e32bc568833f0c32107c210868b1a6630b452e8bd3038600da06cc039184e0e8c02c8c231856051c2128e091a261a74231850f15062c3c5de4039815e1474582807918520ccc6158001096e051c01c8b7d084a049c13a84c717a603648b08bbc81b32ee4072403980f230a46158059184600040a38f27152e2b4430c8697159a30b426381c317a6036401c4127985601646118001096e051c2128e090d3a143c3618a83177a03d47a28c2d035e059c2434079985601646118001096e02bc1ce80cd01fa0f1454b86af00f2357c8768b7c80b330ac00084b7028e0b1c612812718520e345828059184e067454b8ad1067e187c21084250cb630b45be84c703862f4c0728264833b049c1a98c2880b3049c6148353152e0bd41c38cc501160e3458282c7184a0164615814715a2186430f863f0cb61a3c0ce840706620d4473e874501e603d45be8bbd084a2a0a0cecc2b000212dc0a3912308b62df420f842101e634cc6168f450339049e1638126833b2ef40728bd28097) (ReplayFast.packedGroup 6 0x26c3f68841102a082459a8bd508122f5a03dc01b16ca0d54693853505063fcc02e807b04c2014e0ed805280f7006c13d8cd880bb350400d4035806a34c43fc807b1a4e1f8400b82dd0ffa14f402e407b806a170c68a87fc806b1ff401a87f3003620043ff807b0dd6330c3fb804500ae3f046bc87fb0aa20b24748836500ee1fd412e80e4806b00d43f8407b8036200469787fe806b1fec3fb84d70ffe1c5400682010d5a122c10180350fc200e47ac87f90202082415f800080f319d43678ec880770a4c6eb401d803a00ea03bc5b3056501b627085268023070c00840078ad6001a033c20306b9018e0b58aa880c31d942cd86be80bf1aec344877a80bb13ec104916718690166194874116ad00de706803680af24dc49d89390466245202ac6e30b3e3452027c2cd14a1013626b90cc8047095c0114045808a3a8a025c5a10b520fe41184049a10e13ca022c5391d06131c36d90910b25010e842855a808342343a9403984de1d1419640379d8a09b2017c3ef022900ae00d8a50805300a446789a9135a25644d7802f136214dc5b289b30b7600aa017c9af12b226b44d48029119e16d4015c8cf12420b2c89a82e7046a089434080db21c2330c4d98551116500a649089af0052179c4d440299362006c0e589b2802310bc88f400f80520a94007812d005200041428005083e021c044807b010a022c58a8ab5188631d45e280c9047e00ac0088b9518fe069c07883a6805704d40028029054a00ac0008089188608fc55a8085162a03240438bc5011631d483880611b9e107c00880390f8a10d43928c7b18fa116403f4011a0e202dc05a8029054a373c008402ba0e21eea014c00f000a107c0f5802909f60d04497828504f200ac0438089010a022c58a8ab5188631d46398bc5019244841d1869d1abe143c6df8b95054631bc0d4905c805700a426a800f03d61ab44974029801e3ce478680b50259003e002800f01ee3e347c58327005600a460880eb026e013a014c02b001e3e3426d8f8b01ee00140148c1f0bf20a645d240299b9e003473e87c5001e3e2c7c6802b1cfa03dc19380290f1a04dc5738b9e805700140078f8d09b63e2c10b8c1f182239f407b8327062a00a40158dcf057e42446a4878d04aa3d24835402b87c23e448b98d928053373c00d400f9cfa00a2002c00f1cfa0014014c00d1b9e2932009d05f056900160078dcf01ee3e341a483270b4e2b0c002878d216a04bc079802a800b003c07b8f8d06922b0c0448029010a00140b28f308023006c2c0400f801e373c009801120e200da008c02f062a00443a2402f8026373c0178e25001e00de15d80470f8900be008804d1731004e008804d1a9a02a43c684f1002201346a680a9062a1d12008c00f054a01346e7801306920c7c19184ed017a00dc01d8041005e353415f857f002100be6e7800f054a004c18f84ed006e0d2405e804d007604bc21e90f90b4600bc0fe85fa805f04bc0188029005e0ee475381ad008501060268349007602f41a98031005200bc0468269008204bc21e90f903fa06b42d183b91d4e010e12a8cc080830234134804d1a9a34046f482bf016230546258253091a133a01dc029005e2c2a008c011007343d463f403780260274009834909da02f418f835307fe00c4014802f001e0a946e7812f00ee451421e90f9006e00e412a90ac807306fc0d683991d2100de134808d04f6003c00890f518fe0f046c94013806200a4017827b002604bc01b8eaf1586339c01c825502e500e61a680290db500de6e7800f04f608b471285fa8027003c13d822d054a01346e78d4d1a020384712801b20a6163c2fd400981d22362002c4f909e60c9c0f280a90f19000600482d300022d146158409028e004454b8005184e002401d836f067a30a2008c2c3001300440048bd3002606d405781dd184a30ac2108c2d00122f4c0098005184e0e8c25b84c7185200e454b8161006d00e60008b45028e00ec1e44037801208dc5e94013984a2df43de8011800a309c61290e9000a309c17883a323821a62004c009002230a425e80d3000a309c1d28001168a004c611804505de0f14357869121c630aa009c1bd000a309c1788009002230a425e80d3074a0f1435780371abe0cd2008cc2b000a309c0418011184600241d281a5002600e454b8001168a10241778147069a1834612403780ae0022009c01300120cf402b8c248027027c0098a9700022d140088c23008a00240a380730c3e1a3c61584bb1dc5004e0028c270022308c177800900022d140a3834d184a0c046154011802600dc5de8087008206ec0928005184e00241d281a500022d140a380af00ba00ec06780730c32187c34b868b0022196c11e81d1018a0ec461282f121d211fc1b44041801200045a2814716fa010454b803b019e01cc30c82af011d010606f806c806f00240028c2700022d14232865f0249004e0008b45033201b2004c005184e00241d1839b184a30a400983451845004e0028c27185600045a28013152e00ec90a861b0c1610241844013800a309c00483a3184a0e6c1a68c288013002461880371842068c6158c2d000a309c0418001168a02bc0208a970076033c90a80490c3e090432d87c70026012c0df8b05097e2ef461481930aee0e346114041801230c405780131ac62c12009c01315aa)) (q (ReplayFast.packedGroup 6 0x261c3528a3a806f251452180251442050c51f4025859a0b9c4c3868119861a0c33c825f13ce28fc51d8025008e32640bc808c804b0fec8878e8f02f611f459e40198df21342009c079002600dc0258ec51c1a014c01280531c1a004c18e91af1eba32c42eb8201040601643a0801900e20c0c66f404b90fa00dc76280131c1a014c2558117057e018c0ed8be8804b031c156885711da23740e68024803f2e6c5f8814d157d004e762801307aa014c70684ab10fa076c00f885500960ab45f4404b84fa3b2200fc31d235e007c1218cb0803f3d7443e831d1c1a10540258cb080273b1400f8013063a014467f835a80a30c741c7401f90fa37644fe40138cea004c18e838f06e621f44fe8dd91c1a16942a580c11d91004e028831d08360fe41c790b913fa0dcc04a887d1c1a004c115822f0165004e2d0801f03e6024c056801280a30c7420a89fd00a20c741c790b906e6025443e8e0d0b421d040f98051012634fc009c06b00a6004a060c27701820d8a04ac5a90d721daa035c06b012a04f2011c4d700450346429873b1185032600685191d41027636a91d2809343842a884d70092014c838804501420b246268e0505ca1dd416f85bd0191008e047802304523412023c0d3008e0344029809d11ce3f0c2a8896f1a3a2812069cd27008f011c50380d1808e034450b80d101a6195450840d392e60346023809900a625d4026c539171d011e06c80d12326011c00286f70d12014c04e8d811265011e02380c711cd011e06880470099034606c8053013a24d406988eb140a185406840d381a624d2005c00b1a0e092a06cc973122625bc39980d3009b013413440d3800a1bdc34480531b020272068cf5d1415033628084ff0be20a2a026c00d09ae014c04e8eaf00ce013437183071a5e1bdc4ab86892196258c5d090291181032e08489ba819321d44c081cd2185031e2da82850bba1bdc3448053150a0b9a060c3bf1bf502c606080b105f100de029803680bf072402f876e816734346668bb6815f38fc65a89a08157083c14d40a799f636ea04cc53706323aea03ac2dd014241ba036c005164901964f0805580ca207c02a808d13da0114029806d13ae1a9c4f8405593da01544b4406580ca01144f6406580ca023402985bd1ea601b602989f11b0224b2032c88900ca096c46f406593ae073417586811986014c4f88f2b09ea25a40f389ea8037325425d8bf2800b014c00285dd1a5e16cc00d89f8800b01947068065000a2f0c6978989235a0192002cd2f00a601b403a8005144501d6036805300ca1784697845900ea2b7c41f4075800a01b6029806507e617842ee85b10b5a34bc3e08a2708b228dc421800d1d5207bc08840658bc217742d88d2f00a601942f0807508ae06ac036407580a6006c69789c880db014c00d8d2f109901965788005003b1e84511401b80a600742f085dd0b6216cc6978065003600b44f8406580ca0d0400e806d228e01d2036c3e10a6640bc7ec8189008a01b203ac3e10a663f640b78e9e80db2d0c1fe909e80cb014c00e80450bba16c46978a36803b014c2f0801d003617742d885b30b5a34bc4d288270f4e27c40eb85330aae0f1c055832a803b014c00e80650bba16c42f08d2f00ea289c22c806c80eb014c002801c80db210c3e080a6803b01942ee85b11a5e28dc1f9843b0a660d0439f806d015e007409c8075016e134c25840758a660fcc5a784191632402a032c5e10bba16c42d68d2f01322bc409a80050a660d0439f806d1ed601941fd8b271ae2302c059825100ea3df4826835f07ae32b205ec26b040608042759071030902d66c08056815f08442b140a98f66135410240a386ca38fa04fc05305b902765048a19142a135c37189768137026c8d7878481370c8c04e811b022634d43c683f701350276191884916fd026e3a284f6812b0fe420d4035908e20f404a8817101200d4029884f0136212c022829f10661f740fa8828812b20f4404872d19620ca41018201003201c40898095108d026e42788250b7200d416687091e5211f45b68bf481171ab400640898112022c05a80b71665025e43981cd12fd025604581fa811f152c3ac854e80ff3c441ac854c80c7351c4e9400f94b20bdc03f40058baa0d04031852f054a13547ae8cc9003a0c54193806d000a003c67a87611fb20a4414a8299015202cc595843d07d21da46b840878432091a042c9cb1bfa132a041c3bd1c7614d4678407f94f605645b9407d93d20b34495405b93ce09cc503401b803601f408c91ab1d92260a00dc05b0892006c4db405b93c6006e00d804501f6208400dc5d9003601f40d88119235609a413582b714ee105c12285a1083a016c6dc904b0562417c09881dd01261d3c789407da07201f4191841507f20fdc006808308a201fa041c7250e8901fe3cd874480fb278c228883880a70c1413d801b0b86014c2f2405d8d8a18f2029c05d00360c1415c86cb00a50176029817500ba01ee1ab885a80bb0c1400d8175057209f42e1805d04c23fcc478807b145e20ec1548a6080f7006c18282b91a620a0a029c01b1206006c02e80531fe62612029c07b00362d942b2801b1a4e170c03e8cd91a963fcc2198b650a6a0174130828300a501f600d8b6500fa01ec2b2407d8036336413e801b03b601ec6938b650a6a0a0c02e8ec90542) (ReplayFast.packedGroup 6 0x14c15e813f03b60b745428b9d16aa32246498c8317e61024028402598a22efc2328c548003000401240798002026a03bc001012d013e000804e80570004015407580020232038c0010f9101be000899480db00044c3406b8002293202ac001132101460008e5e809b000422e404b8002117a024c00108c1010e00089f6808300044b0403d8002232a01bc00112d900d6000897e80630004439402f80022942016c0011331008e000891c803b00044a9400d8002243a005c001138d001e23e84c8800b0fd402340018002001c0058053000a1bdc34489971b02246a003c00b007a000400286f70d12001c052800d04f600b483884d71d5e14e457f801d00460b6c024402d92f21cec437401d8062019c5b5400d800e0f84005803d014a07540228b6b000200143758cc300a6176413d81ed13121ccc0068043213a152c04785510286074c16f85f304420b2423e8214801b01bc08181c105c1002e00080050dee1a2437686c700a60294009800b07ae00340228223003a00b40238ea31d0a00640e3847d0726028c01b402d87ae0dd400c8392803b1d241eb8053056e45bc3b18e851b5e0e640288dc905c200d2006c00b00020014029804d001a227c03c8a22801b02940058001001a014c0268013000a1bd436986eb1986176400e804b05920cec040807d090619fc3ea401d8002001437b8689016900360058001000a1bdc3448053009a2eba005c0530016290402980a5003a022400084d7001a1ab4410401d8016029402980890026000400286ed0d8e00740238a4109ae003400a86ad06ca086c057401d8016014c00380a504ce2902005c0a500a6022400080050dd6330c003801d00160324519400b800e00740008013001602940298089008e00bc26b802c805f26d450f80a1113100b602380050dda1b1c0298007014a003400a86ad06ca01541138cb48017001c00980a500a6002a00ec0a500a6004c003801d001700b401784d7001a024c100831f001500be02382610b5e000400385d90a7e313415b8d0b107500b6052826107aa014c0448001000a1bac661826b000e176405d80c906ea01ac68485a509ca14fc03f8393201e035a00ec0a500a6022400080050dd6330c00e80c9143e01e444d401d808e004c052801d09ae287c017889a803b011c05280530112004c000801d005a0d9400a8a1f005f02844dc402d808e001437686c700a600b40148a1f1c7e0034356821a805b028403b89b90116268200ecf99014a21fc017889280030074016800100a6010400390290d0a1bbc0364041800e241200ec01d001a0294029804d0a7201d2016c01d000200340ff8071005a3e6437b86891b0222f2016c01d001a07fc0388f990dee1a24029802c8003007400380530002241c7cc86f712221a24016c045009a0342000c01d001a07fc0038053000201140388a488003014c00e800d03fe001c05283250402024c8388fcf000200b402080718412360c7cc4041800e22945138af11f1100b63a0885e8003001c7e785d9057e1f7c0008209144e210c22c8f6c803b014c00380c7150a104447c4007808200b400380c71189001e020802d00a62a14020802d000e2bec7d74007808200b40098053014a001c26e919f0ba20d04388856d003a3284038401d814a1744020802d06821c442a881790026024400e89b908a643ec16f401d80a60072048c0a50ba2010401683410e2215440298179013a1bac6618a4100a6317469b847d22ea1aac8a1804680e3011c54280c7116e240442b88d10c8a16bc0fa80d50bbe11f447688dd0fd20d04099402d84d60104038802d130901c60528533047100b604880a509ba174c2d583eb000a1bb4363804100a601c42ab913f005a333c1b280ac80e3004c02980a5012213742e985ab000a1bac6618041018201c405985511482031454040b389ba152c6678701080a03fc05940c588fa03041ea804100a602940488a4113ca121402383751a120e4c1908dcb099d03060208053012200143758cc3014a13740608a7d0aa229046cc8a808183004c02980a5012213742e985ab07d6001437686c70082011c38082ad08ce0d943be40ad808e0ab42334091814a137459580410ba616ac1f580cb02f2287c0528341015a13740608007233e0f542e985ab000a1bdc34482e705d60b240e384cf092e10bc062810501220612065c0a509ba011c0298005022a001437b868900821cec44f40c1814a01040bc8984815b13742b682111d990106006852f008209ec8a84041808202960528269000a1bdc3448053015a01345278d81129902b60298269000a264c0db8918814b014c51e8d2f0dee1a246c089408143114c36a86f50da61bb436386b5020d025683780a10592343405285f48127080c006407992fa1bda038c3d506e60c42035c59f0b9e02ea025c0050dd6330c16f8d2b1eaa1544025406388e6011a02dc43d00b30d2c2674051856e0cec028919502c5014615d887906760834821404b83c2011a01bc51305d100d61ba8a7d0a9a33340374025913a014c5218035144200944a24035806a014c01b80471486251402d8d8102fe46a434189bb0d8e0fbc2348a3f19f2261a01ac053006e011c01a81c9128a375402580cb0335012e0298037008e25146ea805b1826066a01bca43128a375401b89e70b721c24794847d0aa2))) (q (q (ReplayFast.packedGroup 6 0xb7400a8bed003601bc0fb800b004200141fb90a30142009200ac015001e00ec458847f0085005600782dd00760054051802b003e014416e800f00760054051802b003e22c422781cf17f9007e5f680270046007a00ac00f05ba00ec01c8145194a00545f680230539005601d8039001e22c40e780148073003c16e8051004f12dc01d840717da32445f88023157e033c00d8351083a3204015803f004e0132011c35706a640d403a401b8036324a007c023116a00e4268803b007a01d404e85a1005610541a9800f00a3010400b403d804600ec458801d116a00e475184d1099601441a881f706ae10740028011014a02fc13180828073008c45a803b116200740578039082a107403485a10b5202d403a816f00ce0a3c318803d0696021a019cabf14e62b3c5324023807600cc03c802300ae13444ea4057807600e420e8069016a02444ed4023807600cc00982dd00ae0d44037835703ee10744ed800507ee00ac1f180a1012a051414e80b9098e008a04ac03300ae00ec037807d8082208a02bc0750b42002420b403385ba00ec0198057004e00ac20e841706a20252013c013007601f41a5806f1e16009a03ec0750b4210541a2807d1911015e16e80570996014404b835100760274644802b00f9025e16e80570996014401d841d082a00ac2d0800500ea029405f8d95003a0d5c041c21900ce091a028c03b068a01440414057803a131c05780270762029a019c033003a015c26480a9012202dc01c835a8123007426480a900720cbc06e835a80af00cc16e80af0072007401d8415000a2e040c380a7004d00ce268803b006601160c380428067010401d801d194a015c16e8027008a00cc048848501aa4464619409180f2288a040c551001a00bc0408041106e024450e8061006e0192048c06f1f2100be0458551001a02042f788b9129601bc2c58d810d02330c2f7807500e216b41f0802f0bed022e006801d1209003604f800d005a01bc03688fc801b00b404b8551006e027c045858b0b1a3e44073800c811713ec0488037112e022c2a484e30685024604888c6812f027c060802d1212025c46440c1813e01de01688fc80d340d403b400d8aa216342f780691c0a093400681f10be230ea04fc09f05a216dc795902904121ebc34286730db20a240668427006e0264495409f85a23cac17386850ce61b6410482d10512047c23e8261050a16dc27d80cd0666109c06080c3013e27ca061c32500623062060c43d13c902f600b893108aa22d201cc04103b6002420b85a1014600ec029807500721faa015c15f005502ee6cf802a816f05b4015407380e600aa05ac169005502ce24188b48163098c8164033842e08640198be0815f00ec40640ad8082076a055c00710f502a61de80a780760d0c179805187ee1052000c0510001026604c80008107020c000409f9fde000204ec4c50001025e32a8000812b3f1400040919a3a0002046cdcf00010206298800080ef345400040758bca0002039c5e3000101c62e3800080df14f4000406d8a760002035c0011b9e378a033c27f0055018e003887e80bb038c046405584f600aa024c409021a0174024404f805a0b72026c0731dd60132022c001000a1054189803b1a62020c44b8062808700240514039934606e404e401d9a620002004c27d0055001e01c802d000e00a400489ff0052120c02087e3003a1a1a004c0530012010600082bd0055002601688d9000e00a401c88190b8224a2003c001005a014c00388d9007200ac15e88191a62072409080090082347c144404180a624c2003c00100a600b401c85b9008200ac15e87e3039224c4174868111aa330c1f080070bed010601c800105a20104814802b057a1a144078d310ce604845b789b48083000404c8fc31e5615444e184851d22025c4af403d8c62335201cc039007a00dc4dc403d80023fbc01cc99d000202644d04037a002000201ac2090fd900be03288ef0906241a015c0010bda00b429d802b005d00c6016809e805f00b402982dd0002311c7d58260805b349c000402b80a62a12011c2610049000e00b893110a20424001401d889e112c0144015889e11fc5fe400b8b120dda000c00100f2002a006c0bf1a51002e005806f00da011401a8053005a0104006803103ea008a006c00b00a600b402a806d09ae01bc02287330c5214e464d8eaf064e019c1008307012216ac2d680770d6a00dc05480ad0046025403a803d208e048a005c0012326002c0158071003a01ac6c0848b0d0a00e4332831f09ae389427b829703fe02f47ac821f014e0032005d19300d6135c119800b00860fb400a831f09ee014c0178485009e154479e87030d8e119c1b28080809f08cc021801500a600bc24284d70a920d94057823300860054029802f090a16e436487070bee013c00e4015812e014c00a4037808202ac5368036815b135c8388258807701e401d8000814f082403a40a5899604ac04e4061889e120c16880608147001420b40a1875e0b8a031c00500c5027623184b48137118c0c6404788ea011a04bc375008d024e24680468123100c023408f87f6011a046cf51014d022e05b80b08113111c10940799d8e01e2040d06f018501fe22381e880ef1a0c03b82ea80a30d5c028407d992610945ce405187c203842f68df106a640041a690250132) (ReplayFast.packedGroup 5 0xb401589cb168e054c5ec4025803601da011c09f002d0066037802d22cd005e00280098036014c01689010f5e251a002c01b00a628da001c031000a000c25b8053008200b4004803c8027014c020802d004a009c04f8022800b014c01682dd007a00b400184b700a60104002801300de2b02009c03d003a00b479d8013000612dc020828d16a6005c4204013800612dc0298041005a00f4027817d000a004c02e8a87097612fc55f8abb1bfa3bf404640138082014c00184b7005a00f40278009800a2a8a001c053005a0074004803700060044009804f116a2a8c00ac0530082013c0168263051a00ea009c053005a0b7400e8003002200b402988b50082076c14e401180a6010402340038012005401980490006004c8bf8010802700b400e82a100ce130c529803514e5004600d8053008200b40278ddf150a004a001c009002a00cc0248003003600dc4c24003803600a40388053008200b47a683d5092e18c400c8a6f0276377c00884332256000c5514049806e098201dcddf002500ce01980358036014c0168a848067047c029802d05ba0152014c041005a02ea00ac009083e00f402586c10c7e005200bc053008200b401a8a9901622a5200ac041006e01c4029802d003a0b7400b801514e643cc54c8035108100560298041005a005c16e808d083e00f408f8a8314fe005402d8e650065005624b809b012500260298041005a00f4014804d001e0b7400a801700a201f46fe800914e62994076842500922ae41a38ab6802b014c01682dd007a005408f80550076112c45840558012052a00ac053005a0b7401e8041002a112c4588a730012272c009401580a600b416e8041002a00ec539405180a600b416e803d009a003c0208017157e01f4211842114e62ae44e58058809b007403783e100d61322014c05300820074014804d0896011e416804710690136029802d003a277c032809f11b5011e016809f0fcd0116016809f0fc9010e0168080807f16e4241808900fe2b7418383c30e0a0d6c35e8428807b00f4130803f00aa28ba01fc02d003a3cec553403d80de2b22002c0050179000e002800280530014014403b800a24c201cc0050155009e0028810804b001440c4023800a1f8a010c0051369007e00288ae80370264036800e8027004c17e8b3902ae2a1a009cabd127e2fba003c005000e220a007c26100a600b416e8041001e005c62b400f801e004c084802d00a60984018885118ad0056016808480270014031400f805a09840468b4d18d200ac5c6814f02a22f7c6cb8aaa801701c40fc8046800b014c016800f096e02b401d800f096e0114009800f096e)) (q (ReplayFast.packedGroup 4 0x40298a23003600140038001005a027c476400180060104000800a800f0024006800180060004003400d80060024020800b80f6003a004c01b000a2872003c04110b6000a002c01d0012001c00240098012001e016800b000e006c02087e8800f006c0058007005e0b64012803711b9002e005800d00c2007404f8064801b007404f8010801700dc011800708aa002a003c01d0026014c00381cf007200b400685b72046027c00f4003803a000c00a804d002e006423e8f4d1315006600d802d1e5623e200ac003002e006400a803700ca00e4010802d11de017c447402185b2006c02140158036000c010801b0006287400c8003002e00b400a806500c2022c16c4015802e000c00c802d08aa005408488590017073c0a285bb05a23b3c23e8481011e002a00ac0170006006401681cf08aa003c03985ef04e2023c48285bb05a23b3c23e843f009e0054629401980060046020801b106d000e00b800d0082000c011804d0022004c01b80190089008e00d804110750066223803e8007000c00b8023004a013400c803700de010401685ef004e013c01589cb1bfa00c40a98bf300523002018c02d0bde2d545b18029816622c2013c003004a01bc013821d0052052403381708053009402680ac804f00dc03780271706054461c40278082) (ReplayFast.packedGroup 0 0xe80050036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26579 : (runProg 6 (evenMask 217) (s26579,get4 s26579 0) p26579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h32 h52 h54 h64 h84 h90 h94 h100 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u24 := (R u32 (R u22 (R u20 Z1193 20) 22) 32)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u53 := (R u62 (R u54 (R u22 Z2781 22) 54) 62)
  have u56 := (R u62 (R u54 (R u22 Z2787 22) 54) 62)
  have u50 := (R u62 (R u54 (R u22 Z2790 22) 54) 62)
  have u38 := (R u62 (R u54 (R u22 Z2792 22) 54) 62)
  have good : Claims4 f s26579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4825 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z899 90),(R Z5820 u56 56),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2126 121),(R Z7486 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5019 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z6780,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2404,Z7773,Z2404,Z2404⟩,Z3614⟩,⟨⟨(R u65 Z430 65),(R Z5498 u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1703 65),Z6939,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2638 u52 52),Z3881⟩,⟨⟨Z620,(R Z5737 u38 38),Z620,Z620⟩,⟨Z1921,Z7224,Z1921,Z1921⟩,Z2877,(R (R Z4540 u38 38) u53 53)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4872 u53 53),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5841 u50 50),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2194,(R Z7588 u28 28),Z2194,Z2194⟩,Z3359⟩,⟨⟨(R u7 Z306 7),(R (R Z5048 u56 56) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1381,(R (R Z6829 u24 24) u28 28),Z1381,Z1381⟩,⟨Z2440,(R (R Z7828 u52 52) u108 108),Z2440,Z2440⟩,Z3651⟩,⟨⟨Z503,(R Z5544 u93 93),Z503,Z503⟩,⟨(R u100 Z1751 100),Z7044,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2660,Z4030⟩,⟨⟨(R u7 Z710 7),(R Z5758 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1987 7),(R Z7281 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2956 121),Z4616⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4895 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),(R (R Z5861 u50 50) u56 56),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2239 u108 108),(R Z7643 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3424⟩,⟨⟨(R u71 Z331 71),(R Z5456 u38 38),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1461,(R Z6854 u52 52),Z1461,Z1461⟩,(R (R Z2475 u46 46) u64 64),Z3725⟩,⟨⟨Z544,(R (R (R Z5573 u50 50) u53 53) u93 93),Z544,Z544⟩,⟨(R u100 Z1799 100),(R Z7080 u52 52),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2757,(R Z4118 u78 78)⟩,⟨⟨(R u71 Z748 71),Z5782,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2023 71),(R (R Z7351 u24 24) u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3034 57),Z4708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4965 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z6737 u24 24),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R Z2268 u36 36),(R Z7717 u24 24),(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3503⟩,⟨⟨(R u71 Z367 71),(R Z5477 u53 53),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1603 u93 93) u96 96),Z6895,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,(R u121 Z2548 121),Z3824⟩,⟨⟨Z577,(R Z5715 u38 38),Z577,Z577⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z7168 u52 52) u108 108),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,Z2857,Z4366⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5802 u50 50),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u100 Z2073 100),(R Z7444 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4799 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4857 u38 38),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z926 20),(R Z5827 u50 50),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2151,(R Z7515 u24 24),Z2151,Z2151⟩,Z3319⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5024 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1362 u28 28),Z6788,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2426,(R Z7780 u52 52),Z2426,Z2426⟩,Z3619⟩,⟨⟨Z453,(R (R Z5503 u53 53) u56 56),Z453,Z453⟩,⟨(R (R (R Z1733 u36 36) u38 38) u50 50),(R (R Z6982 u24 24) u28 28),(R (R (R Z1733 u36 36) u38 38) u50 50),(R (R (R Z1733 u36 36) u38 38) u50 50)⟩,Z2644,Z3886⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5742 u38 38) u50 50),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1954,(R (R Z7244 u24 24) u108 108),Z1954,Z1954⟩,Z2923,Z4556⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1062,(R (R Z5847 u53 53) u56 56),Z1062,Z1062⟩,⟨Z2210,(R Z7592 u28 28),Z2210,Z2210⟩,Z3382⟩,⟨⟨(R u71 Z318 71),(R (R Z5052 u53 53) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1387,(R Z6836 u24 24),Z1387,Z1387⟩,⟨Z2446,(R Z7843 u108 108),Z2446,Z2446⟩,Z3670⟩,⟨⟨Z518,(R Z5550 u93 93),Z518,Z518⟩,⟨Z1755,Z7055,Z1755,Z1755⟩,Z2664,(R Z4040 u56 56)⟩,⟨⟨(R u7 Z719 7),(R Z5768 u50 50),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1995 7),(R (R Z7288 u52 52) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2963 121),Z4642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4900 u53 53),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),(R Z5867 u56 56),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2245,(R (R Z7690 u24 24) u28 28),Z2245,Z2245⟩,Z3430⟩,⟨⟨(R u7 Z335 7),(R (R Z5461 u38 38) u56 56),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,(R (R Z6879 u52 52) u108 108),Z1553,Z1553⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3739⟩,⟨⟨Z548,(R Z5579 u93 93),Z548,Z548⟩,⟨(R u100 Z1848 100),(R Z7107 u24 24),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2766 u118 118) u125 125),Z4332⟩,⟨⟨(R u32 Z770 32),(R Z5787 u56 56),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R Z7393 u52 52) u108 108),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R u121 Z3048 121),(R Z4724 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4976 u56 56) u78 78) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1248 57),(R Z6746 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z7728 u24 24) u52 52) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3519⟩,⟨⟨Z386,(R Z5484 u53 53),Z386,Z386⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z6899 u52 52),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,Z2589,Z3854⟩,⟨⟨Z584,(R Z5720 u38 38),Z584,Z584⟩,⟨(R Z1897 u53 53),(R Z7191 u24 24),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2862,(R Z4384 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5806 u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2080,(R Z7450 u28 28),Z2080,Z2080⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z4807 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,(R (R Z5832 u53 53) u56 56),Z961,Z961⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7529 u28 28) u52 52),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3333⟩,⟨⟨Z286,(R (R Z5038 u53 53) u78 78),Z286,Z286⟩,⟨Z1369,(R Z6802 u108 108),Z1369,Z1369⟩,⟨Z2431,(R Z7791 u108 108),Z2431,Z2431⟩,Z3635⟩,⟨⟨Z470,(R Z5507 u56 56),Z470,Z470⟩,⟨(R u100 Z1739 100),(R Z6992 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2649,Z3990⟩,⟨⟨(R Z651 u93 93),(R (R Z5748 u38 38) u53 53),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1973 u118 118),(R (R Z7253 u28 28) u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2928 u118 118) u128 128),Z4584⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4886 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z5852,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2230,(R Z7596 u28 28),Z2230,Z2230⟩,Z3388⟩,⟨⟨(R u71 Z322 71),(R Z5422 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1391,(R (R Z6844 u28 28) u108 108),Z1391,Z1391⟩,⟨Z2451,(R Z7852 u52 52),Z2451,Z2451⟩,Z3692⟩,⟨⟨Z525,(R Z5558 u93 93),Z525,Z525⟩,⟨Z1763,(R Z7066 u52 52),Z1763,Z1763⟩,Z2697,(R Z4062 u78 78)⟩,⟨⟨(R u7 Z725 7),Z5772,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2010 71),(R Z7296 u24 24),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3020 57),Z4654⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4952 u78 78) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1165 71),(R Z5872 u56 56),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2252,(R Z7699 u24 24),Z2252,Z2252⟩,Z3451⟩,⟨⟨(R u7 Z341 7),(R Z5467 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u32 Z1560 32),Z6887,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3756⟩,⟨⟨Z555,(R (R Z5583 u53 53) u93 93),Z555,Z555⟩,⟨(R u100 Z1856 100),(R (R Z7133 u28 28) u108 108),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2825,Z4342⟩,⟨⟨Z780,(R Z5793 u56 56),Z780,Z780⟩,⟨(R u100 Z2061 100),(R Z7412 u24 24),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z3058 121),(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z5008 u38 38) u53 53) u78 78),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u121 Z1276 121),(R Z6754 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,(R Z7751 u28 28),Z2339,Z2339⟩,Z3574⟩,⟨⟨(R u1 Z398 1),(R Z5490 u53 53),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),(R Z6922 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2607 u118 118) u122 122),Z3861⟩,⟨⟨(R Z594 u108 108),(R (R Z5728 u38 38) u53 53),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1902,Z7199,Z1902,Z1902⟩,Z2866,(R (R Z4398 u50 50) u93 93)⟩,⟨⟨(R u65 Z847 65),Z5810,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2095 57),Z7458,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3231,(R (R Z4815 u38 38) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4867,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R Z5836 u56 56),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7579 u24 24),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3351⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5042 u50 50) u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1375,Z6809,Z1375,Z1375⟩,⟨Z2435,(R Z7812 u108 108),Z2435,Z2435⟩,Z3644⟩,⟨⟨(R u90 Z482 90),(R (R (R Z5538 u38 38) u53 53) u93 93),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1744,(R Z7020 u52 52),Z1744,Z1744⟩,Z2656,Z4010⟩,⟨⟨Z663,(R Z5752 u38 38),Z663,Z663⟩,⟨Z1977,(R Z7261 u108 108),Z1977,Z1977⟩,(R u57 Z2946 57),Z4602⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4890 u50 50) u53 53),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u54 (R u22 Z1095 22) 54),(R (R (R Z5857 u50 50) u53 53) u56 56),(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨Z2235,(R (R Z7628 u52 52) u108 108),Z2235,Z2235⟩,Z3415⟩,⟨⟨(R u71 Z327 71),(R Z5426 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1424 90),Z6849,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2459,Z3713⟩,⟨⟨Z538,(R (R Z5568 u53 53) u93 93),Z538,Z538⟩,⟨(R Z1790 u36 36),Z7073,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u100 Z2704 100),(R Z4084 u78 78)⟩,⟨⟨(R u71 Z740 71),(R (R Z5776 u50 50) u56 56),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2018 71),(R Z7303 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3030 57),(R Z4686 u50 50)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4961 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1172 71),(R Z6727 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2261,(R Z7707 u24 24),Z2261,Z2261⟩,Z3471⟩,⟨⟨(R u71 Z363 71),Z5472,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1598,(R Z6891 u28 28),Z1598,Z1598⟩,(R u121 Z2541 121),Z3762⟩,⟨⟨Z564,(R Z5710 u38 38),Z564,Z564⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z7156 u52 52),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,Z2853,(R Z4356 u53 53)⟩,⟨⟨(R Z806 u78 78),(R Z5798 u53 53),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z2069 100),(R Z7421 u52 52),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3071,(R (R Z4747 u53 53) u78 78)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5014 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u90 Z1322 90),Z6761,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7763 u28 28) u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3591⟩,⟨⟨(R u65 Z422 65),(R Z5494 u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1695 65),Z6932,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2612 u118 118) u122 122),Z3866⟩,⟨⟨(R Z598 u108 108),(R (R Z5732 u38 38) u50 50),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1911,(R Z7213 u52 52),Z1911,Z1911⟩,Z2873,(R Z4418 u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5815 u56 56),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2119 121),Z7465,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3235 u61 61) u64 64),(R Z4821 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4853 u38 38) u50 50),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z910 90),Z5821,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2128 121),(R Z7491 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5020 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z6782 u24 24),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2407,(R Z7774 u52 52),Z2407,Z2407⟩,Z3615⟩,⟨⟨(R u65 Z431 65),(R Z5499 u53 53),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1704 65),(R Z6942 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2640,Z3882⟩,⟨⟨Z621,(R (R (R Z5739 u38 38) u50 50) u53 53),Z621,Z621⟩,⟨Z1922,(R Z7225 u52 52),Z1922,Z1922⟩,Z2910,(R Z4546 u38 38)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4873 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R Z5842 u50 50),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z2196,(R Z7589 u28 28),Z2196,Z2196⟩,Z3373⟩,⟨⟨(R u7 Z315 7),(R Z5049 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1384,(R Z6830 u24 24),Z1384,Z1384⟩,⟨Z2441,(R Z7830 u52 52),Z2441,Z2441⟩,Z3661⟩,⟨⟨Z514,(R (R Z5545 u50 50) u93 93),Z514,Z514⟩,⟨(R u100 Z1752 100),(R Z7049 u108 108),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2661,(R Z4034 u53 53)⟩,⟨⟨(R u7 Z713 7),Z5759,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1990 7),Z7284,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2957 121),Z4618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4897,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),(R Z5862 u50 50),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2240 u108 108),(R (R Z7650 u28 28) u52 52),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3425⟩,⟨⟨(R u71 Z332 71),(R Z5457 u38 38),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6874 u108 108),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2477 u46 46) u64 64),Z3729⟩,⟨⟨Z545,(R (R (R Z5574 u50 50) u56 56) u93 93),Z545,Z545⟩,⟨Z1817,(R Z7084 u24 24),Z1817,Z1817⟩,Z2758,(R Z4314 u93 93)⟩,⟨⟨(R u71 Z749 71),(R (R Z5783 u53 53) u56 56),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2030,(R Z7353 u28 28),Z2030,Z2030⟩,(R u121 Z3045 121),(R (R Z4712 u53 53) u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4968 u38 38) u78 78) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z6738 u28 28),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2295,(R (R Z7721 u24 24) u52 52),Z2295,Z2295⟩,Z3505⟩,⟨⟨(R u71 Z368 71),(R Z5478 u56 56),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1604 u96 96),Z6896,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u121 Z2550 121),Z3825⟩,⟨⟨Z578,(R Z5717 u38 38),Z578,Z578⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z7170 u52 52),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,Z2858,Z4368⟩,⟨⟨Z811,(R (R Z5803 u50 50) u53 53),Z811,Z811⟩,⟨(R u100 Z2074 100),(R Z7446 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3106,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,(R Z5829 u56 56),Z943,Z943⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7518 u24 24) u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3321⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5027 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1363 u28 28),(R Z6789 u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2427,(R Z7787 u108 108),Z2427,Z2427⟩,Z3620⟩,⟨⟨Z462,(R Z5504 u53 53),Z462,Z462⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6984 u24 24),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2645,(R Z3918 u93 93)⟩,⟨⟨(R Z647 u78 78),(R (R Z5744 u38 38) u56 56),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1957,(R Z7245 u24 24),Z1957,Z1957⟩,(R (R Z2925 u118 118) u128 128),Z4564⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4883 u50 50),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5848 u53 53),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2212,(R (R Z7593 u28 28) u108 108),Z2212,Z2212⟩,Z3384⟩,⟨⟨(R u71 Z319 71),(R (R Z5054 u56 56) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1388,(R (R Z6837 u24 24) u52 52),Z1388,Z1388⟩,⟨Z2448,(R (R Z7844 u52 52) u108 108),Z2448,Z2448⟩,Z3689⟩,⟨⟨Z519,(R (R Z5553 u50 50) u93 93),Z519,Z519⟩,⟨Z1756,(R Z7058 u28 28),Z1756,Z1756⟩,Z2665,Z4042⟩,⟨⟨(R u7 Z720 7),Z5769,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1996 7),(R Z7290 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4644⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4901 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1158 71),Z5868,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2246,(R (R (R Z7693 u24 24) u28 28) u108 108),Z2246,Z2246⟩,Z3443⟩,⟨⟨(R u7 Z336 7),(R Z5462 u38 38),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u32 Z1554 32),Z6884,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3741⟩,⟨⟨Z550,(R Z5580 u93 93),Z550,Z550⟩,⟨(R u100 Z1850 100),(R Z7119 u24 24),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R (R Z2767 u118 118) u125 125),Z4334⟩,⟨⟨Z771,Z5788,Z771,Z771⟩,⟨(R u100 Z2057 100),(R Z7400 u24 24),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z3055 121),(R Z4726 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4977 u78 78) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6749,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2332,(R Z7734 u28 28),Z2332,Z2332⟩,Z3522⟩,⟨⟨Z387,(R Z5485 u56 56),Z387,Z387⟩,⟨(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),Z6900,(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64)⟩,Z2590,Z3858⟩,⟨⟨Z586,(R (R Z5722 u38 38) u56 56),Z586,Z586⟩,⟨Z1898,(R Z7192 u28 28),Z1898,Z1898⟩,Z2863,(R Z4386 u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5807 u53 53),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2083,(R (R Z7451 u28 28) u52 52),Z2083,Z2083⟩,(R (R Z3121 u108 108) u122 122),(R Z4809 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4864 u53 53),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R Z5833 u53 53),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2171,(R Z7568 u28 28),Z2171,Z2171⟩,Z3337⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5039 u56 56) u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1370,(R Z6804 u52 52),Z1370,Z1370⟩,⟨Z2432,(R (R Z7792 u52 52) u108 108),Z2432,Z2432⟩,Z3637⟩,⟨⟨(R u90 Z476 90),(R (R Z5534 u38 38) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u100 Z1740 100),(R (R Z6997 u28 28) u108 108),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2651,(R Z3994 u93 93)⟩,⟨⟨Z653,(R (R Z5749 u38 38) u53 53),Z653,Z653⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7254 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z2930 u118 118) u128 128),Z4586⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4887,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u22 Z1082 22),(R (R Z5854 u50 50) u56 56),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2232,Z7602,Z2232,Z2232⟩,Z3390⟩,⟨⟨(R u71 Z324 71),(R Z5423 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1392,(R Z6845 u28 28),Z1392,Z1392⟩,Z2452,Z3696⟩,⟨⟨Z526,(R (R Z5560 u50 50) u93 93),Z526,Z526⟩,⟨Z1765,Z7068,Z1765,Z1765⟩,(R u100 Z2698 100),(R Z4064 u78 78)⟩,⟨⟨(R u71 Z733 71),Z5773,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2012 71),(R Z7297 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3021 57),(R Z4662 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4955 u38 38) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),Z6713,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,(R (R Z7701 u24 24) u108 108),Z2254,Z2254⟩,Z3454⟩,⟨⟨(R u7 Z343 7),(R Z5469 u53 53),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1566,Z6888,Z1566,Z1566⟩,Z2507,Z3757⟩,⟨⟨Z557,(R (R Z5584 u56 56) u93 93),Z557,Z557⟩,⟨(R u100 Z1857 100),(R Z7141 u108 108),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z2848 u53 53) u56 56),Z4344⟩,⟨⟨Z791,Z5794,Z791,Z791⟩,⟨(R u100 Z2062 100),(R Z7413 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u121 Z3059 121),(R Z4744 u78 78)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5010 u38 38) u78 78),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u121 Z1277 121),Z6755,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7752 u28 28) u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3575⟩,⟨⟨(R u65 Z415 65),(R Z5491 u56 56),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1689 65),Z6923,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2608 u118 118) u122 122),Z3862⟩,⟨⟨(R Z595 u108 108),(R (R Z5729 u38 38) u56 56),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1903,(R Z7200 u52 52),Z1903,Z1903⟩,Z2868,(R Z4404 u93 93)⟩,⟨⟨(R u65 Z849 65),(R (R Z5811 u53 53) u56 56),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2112 121),(R Z7459 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3232 u61 61) u64 64),(R Z4817 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4869,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z5837,Z969,Z969⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7581 u24 24),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3352⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5044 u50 50) u56 56) u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1376,(R Z6814 u108 108),Z1376,Z1376⟩,⟨Z2437,(R Z7821 u52 52),Z2437,Z2437⟩,Z3645⟩,⟨⟨(R u90 Z486 90),(R (R (R Z5539 u38 38) u56 56) u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1746,Z7038,Z1746,Z1746⟩,Z2657,Z4014⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5754,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u7 Z1981 7),Z7262,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2947 57),(R Z4608 u53 53)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4891 u50 50) u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R Z5858 u50 50) u53 53),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R Z2236 u108 108),(R Z7630 u52 52),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3417⟩,⟨⟨(R u71 Z328 71),(R (R Z5427 u53 53) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1430,Z6851,Z1430,Z1430⟩,Z2461,Z3715⟩,⟨⟨Z540,(R (R Z5569 u56 56) u93 93),Z540,Z540⟩,⟨Z1791,Z7077,Z1791,Z1791⟩,(R u100 Z2706 100),(R Z4092 u78 78)⟩,⟨⟨(R u71 Z742 71),(R Z5777 u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2019 71),(R Z7305 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3031 57),(R Z4696 u53 53)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4962 u53 53) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1174 71),Z6731,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2264 u36 36),(R Z7711 u24 24),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3472⟩,⟨⟨(R u71 Z364 71),Z5474,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1600 u93 93) u96 96),Z6892,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,(R u121 Z2542 121),Z3763⟩,⟨⟨Z573,(R (R Z5711 u38 38) u50 50),Z573,Z573⟩,⟨(R (R u100 Z1866 100) u108 108),Z7164,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2854,(R Z4358 u56 56)⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5799 u56 56),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z2070,(R Z7430 u108 108),Z2070,Z2070⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4748 u56 56) u78 78)⟩⟩,⟨⟨⟨Z194,(R Z5016 u78 78),Z194,Z194⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z6762 u52 52),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R Z2347 u125 125),(R (R (R Z7764 u28 28) u52 52) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3595⟩,⟨⟨(R u65 Z424 65),(R (R Z5495 u50 50) u53 53),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),Z6933,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2613,Z3868⟩,⟨⟨Z599,(R (R Z5734 u38 38) u53 53),Z599,Z599⟩,⟨Z1914,(R Z7216 u24 24),Z1914,Z1914⟩,Z2874,(R Z4420 u93 93)⟩,⟨⟨(R u65 Z856 65),Z5816,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2121 121),(R Z7472 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3254,(R (R Z4822 u53 53) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4855 u38 38) u53 53),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5825 u50 50) u56 56),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2131,(R Z7497 u108 108),Z2131,Z2131⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5022 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,(R Z6783 u28 28),Z1341,Z1341⟩,⟨Z2413,(R Z7778 u108 108),Z2413,Z2413⟩,Z3616⟩,⟨⟨Z436,(R Z5500 u56 56),Z436,Z436⟩,⟨Z1706,(R Z6961 u28 28),Z1706,Z1706⟩,Z2642,Z3883⟩,⟨⟨Z625,(R (R (R Z5740 u38 38) u50 50) u56 56),Z625,Z625⟩,⟨Z1923,(R (R Z7238 u24 24) u28 28),Z1923,Z1923⟩,Z2911,(R Z4548 u38 38)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z5845,Z1023,Z1023⟩,⟨Z2198,(R Z7590 u28 28),Z2198,Z2198⟩,Z3375⟩,⟨⟨(R u7 Z316 7),(R Z5050 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1385,(R Z6832 u24 24),Z1385,Z1385⟩,⟨Z2443,(R Z7835 u52 52),Z2443,Z2443⟩,Z3663⟩,⟨⟨Z515,(R (R Z5548 u56 56) u93 93),Z515,Z515⟩,⟨(R u100 Z1753 100),(R Z7051 u52 52),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2662,(R Z4036 u53 53)⟩,⟨⟨(R u7 Z714 7),Z5760,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1992 7),(R Z7285 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2961 121),Z4619⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4898 u53 53) u56 56),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),(R Z5864 u53 53),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2241,(R Z7671 u52 52),Z2241,Z2241⟩,Z3427⟩,⟨⟨(R u71 Z333 71),(R (R Z5458 u38 38) u50 50),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6875,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2480 u46 46) u64 64),Z3732⟩,⟨⟨Z546,(R (R Z5575 u50 50) u93 93),Z546,Z546⟩,⟨(R u100 Z1845 100),(R Z7097 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2761,(R Z4316 u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z5785 u53 53),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z7360 u28 28) u52 52),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u121 Z3046 121),(R Z4716 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4973 u50 50) u78 78) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6739,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2310,(R (R Z7725 u24 24) u52 52),Z2310,Z2310⟩,Z3510⟩,⟨⟨(R u71 Z369 71),Z5480,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1605 u93 93),(R Z6897 u108 108),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u121 Z2551 121),Z3830⟩,⟨⟨Z580,(R Z5718 u38 38),Z580,Z580⟩,⟨Z1871,Z7188,Z1871,Z1871⟩,Z2859,(R (R Z4380 u38 38) u93 93)⟩,⟨⟨(R u1 Z814 1),(R (R Z5804 u50 50) u56 56),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z2075 100),(R Z7447 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R (R Z3118 u108 108) u122 122) u128 128),Z4804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4861,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z954,Z5830,Z954,Z954⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7520 u24 24) u52 52),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3326⟩,⟨⟨Z247,(R (R Z5036 u50 50) u78 78),Z247,Z247⟩,⟨(R Z1364 u28 28),Z6790,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2428,Z7788,Z2428,Z2428⟩,Z3632⟩,⟨⟨(R Z464 u26 26),(R Z5505 u53 53),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R Z6988 u24 24) u108 108),(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,Z2646,(R Z3974 u78 78)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5745 u38 38),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1963,(R (R Z7246 u24 24) u52 52),Z1963,Z1963⟩,(R (R Z2926 u118 118) u128 128),(R Z4578 u56 56)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u86 86),(R Z5850 u56 56),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2226,(R Z7594 u28 28),Z2226,Z2226⟩,Z3385⟩,⟨⟨(R u71 Z320 71),(R (R Z5420 u38 38) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1389,(R Z6839 u28 28),Z1389,Z1389⟩,⟨Z2449,(R Z7848 u52 52),Z2449,Z2449⟩,Z3690⟩,⟨⟨Z522,(R Z5554 u93 93),Z522,Z522⟩,⟨Z1757,Z7059,Z1757,Z1757⟩,Z2693,Z4044⟩,⟨⟨(R u7 Z722 7),(R Z5770 u53 53),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1997 7),Z7293,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3018,Z4646⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4902 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1161 71),(R (R Z5869 u53 53) u56 56),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,(R (R (R Z7695 u24 24) u28 28) u52 52),Z2248,Z2248⟩,Z3445⟩,⟨⟨(R u7 Z338 7),(R Z5463 u38 38),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1557 32),Z6885,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R (R Z2504 u110 110) u128 128),Z3753⟩,⟨⟨Z551,(R (R (R Z5581 u53 53) u56 56) u93 93),Z551,Z551⟩,⟨(R u100 Z1851 100),(R (R Z7126 u24 24) u52 52),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R Z2769 u118 118) u125 125),Z4338⟩,⟨⟨(R u32 Z774 32),(R Z5790 u50 50),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z2058,(R Z7407 u108 108),Z2058,Z2058⟩,(R u121 Z3056 121),Z4732⟩⟩,⟨⟨⟨Z141,(R (R Z4978 u78 78) u93 93),Z141,Z141⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6751,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2334,(R (R Z7737 u28 28) u108 108),Z2334,Z2334⟩,Z3528⟩,⟨⟨(R u1 Z389 1),(R Z5488 u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),Z6918,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2596,Z3859⟩,⟨⟨Z589,(R Z5723 u38 38),Z589,Z589⟩,⟨Z1899,Z7193,Z1899,Z1899⟩,Z2864,(R Z4392 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5808 u56 56),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2086 57),Z7456,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z4810 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4865 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R Z5834 u53 53),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7574 u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3339⟩,⟨⟨(R Z295 u78 78),(R Z5040 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1372,(R Z6807 u24 24),Z1372,Z1372⟩,⟨Z2433,(R Z7794 u52 52),Z2433,Z2433⟩,Z3641⟩,⟨⟨(R u90 Z480 90),(R (R Z5535 u38 38) u93 93),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u100 Z1741 100),(R (R Z6999 u28 28) u52 52),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2652,(R Z3996 u93 93)⟩,⟨⟨Z654,(R (R Z5750 u38 38) u56 56),Z654,Z654⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z7255 u28 28) u52 52),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z2940 57),Z4594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4888,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u54 (R u22 Z1083 22) 54),(R Z5855 u50 50),(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨Z2233,(R Z7603 u52 52),Z2233,Z2233⟩,Z3412⟩,⟨⟨(R u71 Z325 71),(R Z5424 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1393,(R (R Z6846 u28 28) u52 52),Z1393,Z1393⟩,Z2453,Z3708⟩,⟨⟨Z529,(R (R Z5563 u56 56) u93 93),Z529,Z529⟩,⟨(R Z1787 u36 36),Z7069,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u100 Z2700 100),(R (R Z4068 u78 78) u93 93)⟩,⟨⟨(R u71 Z736 71),(R Z5774 u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2013 71),Z7298,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3022 57),Z4668⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4959 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),Z6715,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2255,(R Z7702 u24 24),Z2255,Z2255⟩,Z3456⟩,⟨⟨(R u71 Z361 71),(R Z5470 u56 56),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1571,Z6889,Z1571,Z1571⟩,(R u121 Z2535 121),Z3759⟩,⟨⟨Z559,(R Z5708 u38 38),Z559,Z559⟩,⟨(R u100 Z1860 100),(R Z7143 u52 52),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z2851 u53 53),(R Z4346 u50 50)⟩,⟨⟨Z802,(R Z5796 u50 50),Z802,Z802⟩,⟨(R u100 Z2067 100),Z7415,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z3060 121),(R (R Z4745 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5011 u38 38) u78 78),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6759,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7757 u28 28) u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3579⟩,⟨⟨(R u65 Z418 65),Z5492,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1692 65),Z6925,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2610 u122 122),Z3863⟩,⟨⟨(R Z596 u108 108),(R Z5730 u38 38),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1905,(R Z7204 u24 24),Z1905,Z1905⟩,Z2869,(R Z4414 u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z5812 u53 53),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2115 121),Z7463,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3233 u61 61) u64 64),(R Z4818 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4870 u50 50),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z973 20),(R Z5838 u50 50),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z7584 u24 24) u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3353⟩,⟨⟨(R u7 Z304 7),(R (R Z5045 u50 50) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1377,Z6815,Z1377,Z1377⟩,⟨Z2438,Z7824,Z2438,Z2438⟩,Z3647⟩,⟨⟨(R Z488 u78 78),(R (R Z5540 u38 38) u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u100 Z1749 100),Z7040,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2658,Z4022⟩,⟨⟨Z705,(R Z5755 u50 50),Z705,Z705⟩,⟨(R u7 Z1984 7),(R Z7263 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4612 u56 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4892 u50 50),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R (R Z5859 u50 50) u53 53),Z1129,Z1129⟩,⟨(R Z2237 u108 108),(R (R Z7639 u24 24) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3420⟩,⟨⟨(R u71 Z329 71),(R (R Z5428 u56 56) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1436 90),(R Z6852 u108 108),(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2463,Z3719⟩,⟨⟨Z541,(R Z5570 u93 93),Z541,Z541⟩,⟨(R u100 Z1793 100),(R Z7078 u108 108),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u100 Z2709 100),(R (R Z4108 u53 53) u78 78)⟩,⟨⟨(R u71 Z745 71),(R Z5778 u50 50),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2021 71),(R Z7322 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3032 57),(R Z4698 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4963 u56 56) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),Z6732,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2266 u36 36),(R Z7715 u24 24),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3498⟩,⟨⟨(R u71 Z365 71),(R Z5475 u50 50),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1601 u93 93) u96 96),Z6893,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,(R u121 Z2544 121),Z3787⟩,⟨⟨Z574,(R (R Z5713 u38 38) u53 53),Z574,Z574⟩,⟨(R u100 Z1867 100),(R Z7165 u52 52),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2855,Z4362⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5800,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z2071,(R (R Z7440 u24 24) u108 108),Z2071,Z2071⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5017 u53 53) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6764,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2401,(R (R Z7766 u28 28) u52 52),Z2401,Z2401⟩,Z3596⟩,⟨⟨(R u65 Z427 65),(R (R Z5496 u50 50) u56 56),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1700 65),(R Z6936 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2632,Z3875⟩,⟨⟨Z603,(R (R Z5735 u38 38) u56 56),Z603,Z603⟩,⟨Z1919,(R Z7217 u28 28),Z1919,Z1919⟩,Z2875,(R Z4526 u38 38)⟩,⟨⟨Z859,(R Z5817 u50 50),Z859,Z859⟩,⟨(R u121 Z2123 121),(R Z7483 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3257,(R (R Z4823 u56 56) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4856 u38 38) u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R Z5826 u50 50),Z917,Z917⟩,⟨Z2136,(R (R Z7512 u24 24) u28 28),Z2136,Z2136⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5023 u50 50) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1358,Z6784,Z1358,Z1358⟩,⟨Z2423,Z7779,Z2423,Z2423⟩,Z3618⟩,⟨⟨Z440,Z5502,Z440,Z440⟩,⟨Z1712,(R Z6967 u108 108),Z1712,Z1712⟩,Z2643,Z3885⟩,⟨⟨Z638,(R (R Z5741 u38 38) u50 50),Z638,Z638⟩,⟨Z1951,(R Z7243 u24 24),Z1951,Z1951⟩,Z2914,Z4554⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1049 u53 53),Z5846,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2207,(R Z7591 u28 28),Z2207,Z2207⟩,Z3380⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5051 u53 53) u56 56) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1386,(R (R Z6835 u24 24) u108 108),Z1386,Z1386⟩,⟨Z2444,(R (R Z7838 u52 52) u108 108),Z2444,Z2444⟩,Z3665⟩,⟨⟨Z517,(R Z5549 u93 93),Z517,Z517⟩,⟨(R u100 Z1754 100),Z7054,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2663,(R Z4038 u56 56)⟩,⟨⟨(R u7 Z716 7),Z5766,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1993 7),(R Z7287 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2962 121),Z4620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4899 u53 53),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),(R Z5866 u56 56),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,(R (R Z7688 u24 24) u28 28),Z2243,Z2243⟩,Z3428⟩,⟨⟨Z334,(R (R Z5460 u38 38) u53 53),Z334,Z334⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6878 u108 108),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2489,Z3735⟩,⟨⟨Z547,(R (R Z5576 u50 50) u93 93),Z547,Z547⟩,⟨(R u100 Z1847 100),(R Z7105 u52 52),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2764,Z4330⟩,⟨⟨Z758,(R Z5786 u56 56),Z758,Z758⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),(R Z7381 u52 52),(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,(R u121 Z3047 121),(R Z4722 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4975 u53 53) u78 78) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z6744 u108 108),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7727 u24 24) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3512⟩,⟨⟨(R u71 Z370 71),(R Z5482 u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),Z6898,(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64)⟩,Z2556,Z3835⟩,⟨⟨Z583,(R (R Z5719 u38 38) u50 50),Z583,Z583⟩,⟨(R (R Z1894 u38 38) u53 53),Z7189,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z2860,(R Z4382 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5805 u50 50),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2076,(R (R Z7449 u28 28) u108 108),Z2076,Z2076⟩,(R (R Z3119 u122 122) u128 128),Z4806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4862 u50 50),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,Z5831,Z958,Z958⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7527 u28 28) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3328⟩,⟨⟨(R Z269 u38 38),(R Z5037 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1366 u28 28),(R Z6791 u52 52),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2430,(R Z7789 u52 52),Z2430,Z2430⟩,Z3633⟩,⟨⟨(R u90 Z469 90),(R Z5506 u56 56),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R Z1736 u36 36) u50 50),(R (R Z6990 u24 24) u52 52),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,Z2647,(R Z3976 u78 78)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5747 u38 38) u53 53) u56 56),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7248 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R Z2927 u118 118),Z4582⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4885 u53 53),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5851 u56 56),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2228,(R (R Z7595 u28 28) u52 52),Z2228,Z2228⟩,Z3386⟩,⟨⟨(R u71 Z321 71),(R Z5421 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1390,(R Z6841 u28 28),Z1390,Z1390⟩,⟨Z2450,(R (R Z7849 u52 52) u108 108),Z2450,Z2450⟩,Z3691⟩,⟨⟨Z523,(R (R Z5555 u53 53) u93 93),Z523,Z523⟩,⟨Z1758,(R Z7064 u108 108),Z1758,Z1758⟩,(R u100 Z2695 100),Z4046⟩,⟨⟨(R u7 Z723 7),(R Z5771 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2007 71),Z7294,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3019 57),(R Z4650 u50 50)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4903,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1163 71),(R (R Z5870 u53 53) u56 56),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2249,(R Z7697 u24 24),Z2249,Z2249⟩,Z3446⟩,⟨⟨(R u7 Z339 7),Z5466,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1558 32),Z6886,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R (R Z2505 u108 108) u128 128),Z3754⟩,⟨⟨Z553,(R (R Z5582 u53 53) u93 93),Z553,Z553⟩,⟨(R u100 Z1854 100),(R Z7128 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R (R Z2770 u118 118) u125 125),Z4340⟩,⟨⟨(R u32 Z777 32),Z5791,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z2059,(R Z7409 u52 52),Z2059,Z2059⟩,(R u121 Z3057 121),(R Z4736 u78 78)⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R (R Z5006 u38 38) u50 50) u78 78),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6753 u24 24),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2336,(R (R Z7739 u28 28) u52 52),Z2336,Z2336⟩,Z3572⟩,⟨⟨(R u1 Z392 1),Z5489,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1666 1),Z6919,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2602,Z3860⟩,⟨⟨Z593,(R (R Z5726 u38 38) u50 50),Z593,Z593⟩,⟨Z1900,(R Z7198 u108 108),Z1900,Z1900⟩,Z2865,(R Z4396 u93 93)⟩,⟨⟨(R u65 Z845 65),Z5809,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2089 57),(R Z7457 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3211,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R Z5835 u56 56),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z7578 u24 24) u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3341⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5041 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1373,(R Z6808 u28 28),Z1373,Z1373⟩,⟨Z2434,Z7809,Z2434,Z2434⟩,Z3642⟩,⟨⟨Z481,(R (R (R Z5536 u38 38) u50 50) u93 93),Z481,Z481⟩,⟨Z1743,Z7017,Z1743,Z1743⟩,Z2655,(R Z4008 u38 38)⟩,⟨⟨Z657,(R (R Z5751 u38 38) u56 56),Z657,Z657⟩,⟨(R (R Z1976 u110 110) u118 118),Z7258,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z2941 57),Z4596⟩⟩,⟨⟨⟨Z35,(R Z4889 u50 50),Z35,Z35⟩,⟨(R u54 (R u22 Z1086 22) 54),(R Z5856 u50 50),(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨Z2234,(R Z7627 u108 108),Z2234,Z2234⟩,Z3413⟩,⟨⟨(R u71 Z326 71),(R (R Z5425 u50 50) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1423 90),Z6848,(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2454,Z3710⟩,⟨⟨Z535,(R (R Z5566 u50 50) u93 93),Z535,Z535⟩,⟨(R Z1788 u36 36),(R Z7072 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2703,(R Z4082 u78 78)⟩,⟨⟨(R u71 Z739 71),(R (R Z5775 u50 50) u53 53),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2016 71),Z7300,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3029 57),(R Z4674 u50 50)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4960 u50 50) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1171 71),Z6716,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2258,(R (R Z7703 u24 24) u52 52),Z2258,Z2258⟩,Z3470⟩,⟨⟨(R u71 Z362 71),Z5471,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1597,(R Z6890 u24 24),Z1597,Z1597⟩,(R u121 Z2538 121),Z3760⟩,⟨⟨Z561,(R Z5709 u38 38),Z561,Z561⟩,⟨(R u100 Z1863 100),Z7144,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2852,(R Z4348 u50 50)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5797,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u100 Z2068 100),(R Z7419 u108 108),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3069,(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z5012 u78 78),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z6760 u108 108),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7761 u28 28) u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3589⟩,⟨⟨(R u65 Z421 65),Z5493,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1694 65),(R Z6928 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2611 u118 118) u122 122),Z3864⟩,⟨⟨(R Z597 u108 108),(R Z5731 u38 38),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1909,(R Z7211 u108 108),Z1909,Z1909⟩,Z2872,(R Z4416 u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z5814 u56 56),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2117 121),(R Z7464 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4820 u50 50) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4871,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R Z5840 u50 50) u56 56),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨Z2189,(R (R Z7586 u24 24) u52 52),Z2189,Z2189⟩,Z3355⟩,⟨⟨(R u7 Z305 7),(R (R Z5046 u50 50) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1379,(R Z6825 u108 108),Z1379,Z1379⟩,⟨Z2439,(R Z7825 u52 52),Z2439,Z2439⟩,Z3649⟩,⟨⟨Z493,(R (R Z5541 u38 38) u93 93),Z493,Z493⟩,⟨(R u100 Z1750 100),(R Z7043 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2659,(R Z4026 u50 50)⟩,⟨⟨(R u7 Z707 7),(R Z5757 u53 53),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1986 7),(R Z7276 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2955 121),Z4614⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4893 u50 50),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),(R (R Z5860 u50 50) u56 56),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2238 u108 108),(R (R Z7641 u24 24) u52 52),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3422⟩,⟨⟨(R u71 Z330 71),(R Z5429 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6853,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2472,Z3722⟩,⟨⟨Z543,(R Z5571 u93 93),Z543,Z543⟩,⟨(R u100 Z1796 100),Z7079,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2714 u84 84),(R Z4116 u78 78)⟩,⟨⟨(R u71 Z746 71),Z5781,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2022 71),(R Z7344 u24 24),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3033 57),Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4964 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z6733,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R Z2267 u36 36),(R (R Z7716 u24 24) u52 52),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3501⟩,⟨⟨(R u71 Z366 71),Z5476,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1602 u93 93) u96 96),Z6894,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,(R u121 Z2547 121),Z3823⟩,⟨⟨Z575,(R (R Z5714 u38 38) u56 56),Z575,Z575⟩,⟨(R (R u100 Z1868 100) u108 108),Z7166,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,Z2856,Z4364⟩,⟨⟨(R Z809 u96 96),Z5801,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2072,(R (R Z7442 u24 24) u52 52),Z2072,Z2072⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4750 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5018 u56 56) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 Z1328 90),Z6770,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2402,(R (R Z7768 u28 28) u52 52),Z2402,Z2402⟩,Z3613⟩,⟨⟨(R u65 Z428 65),(R Z5497 u50 50),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1701 65),Z6937,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2637 u52 52),Z3880⟩,⟨⟨Z609,(R Z5736 u38 38),Z609,Z609⟩,⟨Z1920,(R Z7223 u108 108),Z1920,Z1920⟩,Z2876,(R (R Z4532 u38 38) u50 50)⟩,⟨⟨Z864,Z5818,Z864,Z864⟩,⟨(R u121 Z2125 121),(R (R Z7484 u52 52) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3258 u125 125) u128 128),(R Z4824 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26579 ok26579)
