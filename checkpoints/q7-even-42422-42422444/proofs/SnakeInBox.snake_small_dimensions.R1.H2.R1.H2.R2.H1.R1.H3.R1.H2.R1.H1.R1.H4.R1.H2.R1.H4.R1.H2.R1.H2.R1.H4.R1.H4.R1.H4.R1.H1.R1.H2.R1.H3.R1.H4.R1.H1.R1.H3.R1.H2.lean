import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s42396 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 57349) (lf 57349)) (node (lf 102814874558611) (lf 119853613269003) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 954863183406465078) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368537) (lf 7231754255613330292744) (lf 14564368537) (lf 14564368537))) (node (node (lf 10268844169) (lf 3178833) (lf 10268844169) (lf 10268844169)) (node (lf 123705863954585) (lf 7896044216647034552344) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027664488512300269574) (lf 7896161338824648720460) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 53332287299617) (lf 7969759141945038684196) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5435957257) (lf 3408249) (lf 5435957257) (lf 5435957257)) (node (lf 58827831877675) (lf 963856090218020892) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 128649974825060) (lf 130306155323589) (lf 130306155323589)) (lf 130307833036972)) (node (node (lf 47832447000599) (lf 1008905281637974068) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702701) (lf 7822338320538517733428) (lf 11879702701) (lf 11879702701)) (node (lf 8043744303020015894674) (lf 1103489670912180246) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2105581))) (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 1279039888305635348) (lf 9329049702) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4228341807) (lf 981884782378696758) (lf 4228341807) (lf 4228341807)) (node (lf 999920078253867162) (lf 6124985642184786214924) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 81000833945388945089052676) (lf 3391835) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11208532131) (lf 963853889986805784) (lf 11208532131) (lf 11208532131)) (node (lf 1777863) (lf 963886875201421396) (lf 1777863) (lf 1777863)) (lf 9445746397715736690848)) (node (node (lf 1543675923) (lf 9060532235) (lf 1543675923) (lf 1543675923)) (node (lf 8633913991695749628042) (lf 810742498980167724) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 134701986570288) (lf 5302214727) (lf 5302214727)) (lf 974965)) (node (node (lf 7895918115861830975622) (lf 918834388870463542) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550856883) (lf 954862085102796852) (lf 12550856883) (lf 12550856883)) (node (lf 9002984002601856041108) (lf 1103492970118201376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140753999085758))) (node (node (node (lf 4630585349) (lf 3391803) (lf 4630585349) (lf 4630585349)) (node (lf 2214846491) (lf 702645112806801432) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 7822338323837052616762) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 7010456379322219577356) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 253969) (lf 3424613) (lf 253969) (lf 253969)) (node (lf 10773132750418740527108) (lf 1053925883742339096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99739700883462732043010058) (lf 1053958868151615572) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 56631493189671)) (node (node (lf 46730922074131) (lf 83572212826136) (lf 46730922074131) (lf 46730922074131)) (node (lf 130304007577741) (lf 954857687056285740) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 1103486371437723656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007219)) (node (node (lf 2214797321) (lf 100063611633671) (lf 2214797321) (lf 2214797321)) (node (lf 1499191) (lf 8634085131775761973300) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1103489671985922086) (lf 118211661586583) (lf 118211661586583)) (lf 3178761))) (node (node (node (lf 73735) (lf 3162439) (lf 73735) (lf 73735)) (node (lf 14966579355) (lf 810731502655930392) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 981886980059775034) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321431) (lf 7969714097152671875092) (lf 15101321431) (lf 15101321431))) (node (node (lf 1433739) (lf 3285391) (lf 1433739) (lf 1433739)) (node (lf 12282290339) (lf 7822239228152575868956) (lf 12282290339) (lf 12282290339)) (node (lf 8634058124478226456714) (lf 117655798153302) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 131407546245323)) (node (node (lf 99516339658901) (lf 94564845453323) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 8043600170231632674868) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322190992) (lf 1103478675124649996) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8121147495)) (node (node (lf 972861642219094152) (lf 116557561495636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855784546461073558) (lf 8264979114614571089974) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348761) (lf 1103490773108179006) (lf 53332287348761) (lf 53332287348761)) (lf 3522835)))) (node (node (node (node (lf 548869) (lf 3244321) (lf 548869) (lf 548869)) (node (lf 120409073901723) (lf 123152148201483) (lf 120409073901723) (lf 120409073901723)) (node (lf 11585104749883086422042) (lf 8043744286519220420662) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 7969660047360073564168) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1138699) (lf 3391829) (lf 1138699) (lf 1138699)) (node (lf 123705863905425) (lf 837753101628162072) (lf 123705863905425) (lf 123705863905425)) (node (lf 98531217821735768159698950) (lf 963882477289128012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401054597152) (lf 7969903271426765963326) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 9731940489) (lf 3506553) (lf 9731940489) (lf 9731940489)) (node (lf 102816082665643) (lf 8634085118581622439964) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793800333) (lf 8053981284) (lf 121509793800333) (lf 121509793800333)) (lf 62129856897071)) (node (node (lf 84023517546404981246148614) (lf 98962892029963) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 918833286741590068) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1103478676064174106) (lf 46734814781461) (lf 46734814781461)) (lf 1941725))) (node (node (node (lf 1597575) (lf 3457325) (lf 1597575) (lf 1597575)) (node (lf 88521223397525) (lf 128651921129578) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325111) (lf 1008906379606097974) (lf 12819325111) (lf 12819325111)) (node (lf 15101305051) (lf 7231790286609372577804) (lf 15101305051) (lf 15101305051))) (node (node (lf 95118293082253) (lf 3162463) (lf 95118293082253) (lf 95118293082253)) (node (lf 11476983971) (lf 8265123213309972791320) (lf 11476983971) (lf 11476983971)) (node (lf 1712325) (lf 963886876543598676) (lf 1712325) (lf 1712325)) (lf 7181475939)) (node (node (lf 82814444134824463330082835) (lf 810731505138958360) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 24741897609229) (lf 819749696892747820) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 134705073578078) (lf 7449731143) (lf 7449731143)) (lf 974947)) (node (node (lf 1253401) (lf 963870385144250422) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 963869283149594676) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721043) (lf 1071944680499691552) (lf 52232775721043) (lf 52232775721043)) (lf 2105569))) (node (node (node (lf 2483200005) (lf 3522875) (lf 2483200005) (lf 2483200005)) (node (lf 2080595991) (lf 7895981166252251250712) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 918836586618650682) (lf 13356277955) (lf 13356277955)) (node (lf 53332690001951) (lf 7010483400919983849484) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 385035) (lf 3359079) (lf 385035) (lf 385035)) (node (lf 12148121765) (lf 6715425576528734748700) (lf 12148121765) (lf 12148121765)) (node (lf 113813212455107) (lf 981902373356781654) (lf 113813212455107) (lf 113813212455107)) (lf 13208400242012121219110)) (node (node (lf 46731190542357) (lf 819740903416971292) (lf 46731190542357) (lf 46731190542357)) (node (lf 1062944631225090188) (lf 981879284820557868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418129) (lf 1103496267042521096) (lf 62127843418129) (lf 62127843418129)) (lf 1859795)) (node (node (lf 88520954929301) (lf 981886982677020730) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228309015) (lf 1053941275965554740) (lf 4228309015) (lf 4228309015)) (node (lf 135804116066455) (lf 1103496269324222506) (lf 135804116066455) (lf 135804116066455)) (lf 3293449))) (node (node (node (lf 1122439) (lf 3293511) (lf 1122439) (lf 1122439)) (node (lf 1318945) (lf 6863008534118911098904) (lf 1318945) (lf 1318945)) (node (lf 11953868503918561476612) (lf 1008908577824047162) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 122610245099727) (lf 7453367393773962166294) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1695879) (lf 3441009) (lf 1695879) (lf 1695879)) (node (lf 11208532105) (lf 819740901605031964) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921925) (lf 1053962166686482522) (lf 44535388921925) (lf 44535388921925)) (lf 131407411962059)) (node (node (lf 117110136316053) (lf 819754091852234763) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 8633895980591412068404) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 1103489670241091596) (lf 6107619411) (lf 6107619411)) (lf 7986798647)) (node (node (lf 50029859676187) (lf 116557293224020) (lf 50029859676187) (lf 50029859676187)) (node (lf 1107989974220062870) (lf 7822338321638029361206) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426865689) (lf 1103490773510832196) (lf 66526426865689) (lf 66526426865689)) (lf 3211543)))) (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 8043618172539944263818) (lf 8053882887) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 102816351084699) (lf 8634040096878999814198) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696389844702937114) (lf 7969714090555602108424) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 614411) (lf 3539285) (lf 614411) (lf 614411)) (node (lf 1008894837821505680) (lf 8265096191712208519192) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 963883583311200390) (lf 1008918474770874444) (lf 963883583311200390) (lf 963883583311200390)) (lf 123710025113761)) (node (node (lf 10805715081) (lf 3375485) (lf 10805715081) (lf 10805715081)) (node (lf 129205167038635) (lf 85769960865820) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132620) (lf 128650914431082) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040943823)) (node (node (lf 118207768879251) (lf 1053941275965161483) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691405331) (lf 918833288083767348) (lf 3691405331) (lf 3691405331)) (node (lf 12544308434414017740820) (lf 1103496268250480666) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17248936159))) (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 88521223348365) (lf 6641530511643681980440) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292319) (lf 100063075139638) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 7969660049559096819724) (lf 15101305045) (lf 15101305045))) (node (node (lf 112710479093893) (lf 3408225) (lf 112710479093893) (lf 112710479093893)) (node (lf 15235113123) (lf 8634085116382599184408) (lf 15235113123) (lf 15235113123)) (node (lf 1613961) (lf 981901275053113428) (lf 1613961) (lf 1613961)) (lf 15772442819)) (node (node (lf 14161191059) (lf 954846693215076376) (lf 14161191059) (lf 14161191059)) (node (lf 1351104630041640972) (lf 7822257251347178405932) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 1103469878763061256) (lf 14966989007) (lf 14966989007)) (lf 1007699)) (node (node (lf 48930482233367) (lf 100064618643510) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557187605) (lf 8265123228703135580212) (lf 3557187605) (lf 3557187605)) (node (lf 52232641470535) (lf 1103486373316771876) (lf 52232641470535) (lf 52232641470535)) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (node (lf 6375596055) (lf 6715425574329711493144) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 954865382429720634) (lf 13624729795) (lf 13624729795)) (node (lf 105784551419033653416149022) (lf 7453250294686092181516) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 647215) (lf 3359083) (lf 647215) (lf 647215)) (node (lf 1368103) (lf 8043591149838238384156) (lf 1368103) (lf 1368103)) (node (lf 129206375243971) (lf 1008923971792142422) (lf 129206375243971) (lf 129206375243971)) (lf 1925227)) (node (node (lf 83417800140907063963435012) (lf 963856091493089308) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 94565517017132) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473473078771728) (lf 1103512759717183496) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2007157)) (node (node (lf 119307817394327) (lf 102263910498362) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638307581975) (lf 98963563528244) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 1103490772168654896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244301))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (node (lf 2214830097) (lf 8043600154838469885976) (lf 2214830097) (lf 2214830097)) (node (lf 117111747289283) (lf 1053944574500438074) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967070879) (lf 7969714100451206758426) (lf 14967070879) (lf 14967070879))) (node (node (lf 7600842271574581133446) (lf 3359091) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1368201) (lf 837755300651417628) (lf 1368201) (lf 1368201)) (node (lf 1495239061920104516) (lf 1053962167626055770) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1071986469458690250)) (node (node (lf 117110136283269) (lf 918833289358835764) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226791) (lf 7822257255745224917044) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 936825696562053132) (lf 14698586323) (lf 14698586323)) (lf 16577650871)) (node (node (lf 50031738740763) (lf 1008923973604081750) (lf 50031738740763) (lf 50031738740763)) (node (lf 450585) (lf 918834386387435574) (lf 450585) (lf 450585)) (node (lf 123709622509781) (lf 1103492972668338246) (lf 123709622509781) (lf 123709622509781)) (lf 3326231)))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 18143888236565) (lf 128649974824971) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816283967642) (lf 981884781036519478) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245066907) (lf 5534689831825006821388) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1663115) (lf 3490135) (lf 1663115) (lf 1663115)) (node (lf 2617548835) (lf 954846691403137048) (lf 2617548835) (lf 2617548835)) (node (lf 13356277897) (lf 112158239932492) (lf 13356277897) (lf 13356277897)) (lf 9445746397716005191888)) (node (node (lf 14027071633) (lf 3473789) (lf 14027071633) (lf 14027071633)) (node (lf 129205167022243) (lf 7822230229749414133804) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 134700510175258) (lf 5436465227) (lf 5436465227)) (lf 202317723713616)) (node (node (lf 100615985488019) (lf 98965107179572) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282405043) (lf 954862083760619572) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 1103478676466827296) (lf 119311307415701) (lf 119311307415701)) (lf 16577847487))) (node (node (node (lf 1089541) (lf 3178809) (lf 1089541) (lf 1089541)) (node (lf 990879889489084556) (lf 8264843990133075312664) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228259873) (lf 100063612026934) (lf 4228259873) (lf 4228259873)) (node (lf 14832803997) (lf 7231799293808627335180) (lf 14832803997) (lf 14832803997))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 55528894275619) (lf 1053925882802765848) (lf 55528894275619) (lf 55528894275619)) (node (lf 972891882010476680) (lf 1008922872280514644) (lf 972891882010476680) (lf 972891882010476680)) (lf 1603345245797105732)) (node (node (lf 12013756563) (lf 83569729011723) (lf 12013756563) (lf 12013756563)) (node (lf 130304007577771) (lf 918828890037256236) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 1103473177297993736) (lf 16040714443) (lf 16040714443)) (lf 111830139851395718072385586)) (node (node (lf 2214797333) (lf 100062403674123) (lf 2214797333) (lf 2214797333)) (node (lf 134152566751396) (lf 981883682330198068) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610110881943) (lf 1103496268921569316) (lf 122610110881943) (lf 122610110881943)) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 12819112095) (lf 7896017195049270280216) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 8043744288718243676218) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195735) (lf 7969669061156398088212) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1302673) (lf 3506539) (lf 1302673) (lf 1302673)) (node (lf 10847144912192639614982) (lf 8633886960198017777692) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314800843) (lf 117655798054998) (lf 129207314800843) (lf 129207314800843)) (lf 13355992209000575549482)) (node (node (lf 99516339626131) (lf 810742494416699399) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 6863008549512073887796) (lf 4228243499) (lf 4228243499)) (node (lf 15101206733) (lf 720652914045222924) (lf 15101206733) (lf 15101206733)) (lf 958517)) (node (node (lf 119307817394313) (lf 963886877550231636) (lf 119307817394313) (lf 119307817394313)) (node (lf 100617327796375) (lf 98964100481076) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 1103500667773452336) (lf 53332287348821) (lf 53332287348821)) (lf 3244303))) (node (node (node (lf 1188963496369373188) (lf 3440973) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 6509830161) (lf 8633895965198249279512) (lf 6509830161) (lf 6509830161)) (node (lf 117111747289221) (lf 102262098411578) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 7969849211738563002400) (lf 1843297) (lf 1843297))) (node (node (lf 3288473613) (lf 3506547) (lf 3288473613) (lf 3288473613)) (node (lf 1450121) (lf 954848889755303964) (lf 1450121) (lf 1450121)) (node (lf 114912724082885) (lf 123153356210272) (lf 114912724082885) (lf 114912724082885)) (lf 1071985919098699946)) (node (node (lf 7822230218758660702340) (lf 963869285632622644) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1450033) (lf 837768493448773684) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 855765300913094676) (lf 14430134467) (lf 14430134467)) (lf 1007707)) (node (node (lf 85232590957988797898440714) (lf 117655797940231) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 991285) (lf 7896161326730020814902) (lf 991285) (lf 991285)) (node (lf 123709622509721) (lf 1103512764146368586) (lf 123709622509721) (lf 123709622509721)) (lf 3277083))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 90117) (lf 90117)) (node (lf 120407060603027) (lf 119855828107354) (lf 120407060603027) (lf 120407060603027)) (node (lf 32439015923739) (lf 8634031089679745056822) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272217) (lf 7453115184498247565320) (lf 15101272217) (lf 15101272217))) (node (node (lf 10268844169) (lf 3244369) (lf 10268844169) (lf 10268844169)) (node (lf 88521223381137) (lf 8043618169236979400728) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027736546106338197510) (lf 8265096220299510841420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1585320401457315920) (lf 7969786163542802956324) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 3288604689) (lf 3424633) (lf 3288604689) (lf 3288604689)) (node (lf 90067113590792198824411146) (lf 981870488727535644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 7517028452) (lf 114912724033677) (lf 114912724033677)) (lf 1957999)) (node (node (lf 47832447049751) (lf 1008905279020367883) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686289) (lf 7896125296833490157620) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1103500666028621846) (lf 1744981) (lf 1744981)) (lf 2105565))) (node (node (node (lf 1138823) (lf 3309867) (lf 1138823) (lf 1138823)) (node (lf 1279039888305635340) (lf 8053899271) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732412989545260630046) (lf 1008906378800791606) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253801626) (lf 6272559594774731063308) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 81000834017446539126980612) (lf 3440987) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11476967587) (lf 8634040080386325397528) (lf 11476967587) (lf 11476967587)) (node (lf 14564253833) (lf 963886875335639124) (lf 14564253833) (lf 14564253833)) (lf 9445746396616225063072)) (node (node (lf 1812111379) (lf 702645113813434392) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 7822239236948668891180) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 134703328747588) (lf 6375989323) (lf 6375989323)) (lf 958563)) (node (node (lf 7896026202252887867526) (lf 954863185621057590) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 8043744285419708792884) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 936836691678330912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140753998954686))) (node (node (node (lf 1409392645) (lf 3440955) (lf 1409392645) (lf 1409392645)) (node (lf 2214846487) (lf 6641602569237720039448) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 8043699252721969889338) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034767) (lf 7305604284502109274124) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 385041) (lf 3457381) (lf 385041) (lf 385041)) (node (lf 10773348923200854310916) (lf 83570937692184) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291179273090748661770) (lf 116556286443604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 61029808136231)) (node (node (lf 46731190509587) (lf 810733703893778460) (lf 46731190509587) (lf 46731190509587)) (node (lf 792728653582860428) (lf 8265105209906579554348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 1103489669972656136) (lf 1712209) (lf 1712209)) (lf 2023651)) (node (node (lf 48930482233353) (lf 100064618807350) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309043) (lf 1008905280094470196) (lf 4228309043) (lf 4228309043)) (node (lf 135804653068487) (lf 1103492970520854566) (lf 135804653068487) (lf 135804653068487)) (lf 3211529))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (node (lf 12819095703) (lf 8633886957998994522136) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 8634058113476532584506) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025162911) (lf 7674755343157132083220) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1695883) (lf 3309935) (lf 1695883) (lf 1695883)) (node (lf 12282355879) (lf 819740900799725596) (lf 12282355879) (lf 12282355879)) (node (lf 8634058123378647646346) (lf 8634085152666482901082) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 131407546245291)) (node (node (lf 117108525703317) (lf 94567060668460) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 8264961099116549947444) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 792710508485935116) (lf 1728595) (lf 1728595)) (lf 8121147479)) (node (node (lf 972865490711134344) (lf 116555078336523) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1107989974220161190) (lf 837769592960401462) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882073) (lf 1103492972131467326) (lf 66526426882073) (lf 66526426882073)) (lf 3195157)))) (node (node (node (node (lf 155659) (lf 3178789) (lf 155659) (lf 155659)) (node (lf 120409073868947) (lf 123154362990688) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 8265105215404137693238) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 5903633718300100444168) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 106507) (lf 3424597) (lf 106507) (lf 106507)) (node (lf 725166411895472272) (lf 918817894920978456) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 13893165251) (lf 963882478497087564) (lf 13893165251) (lf 13893165251)) (node (lf 123710025212065) (lf 8191327257303536304202) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10805715085) (lf 3539321) (lf 10805715085) (lf 10805715085)) (node (lf 129204361732267) (lf 1008892086491807772) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898132676) (lf 128650377511014) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13503521126143666798638)) (node (node (lf 84023517546408279848181766) (lf 98965375467572) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959857203) (lf 918833286875807796) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 855768599447978010) (lf 48933972254741) (lf 48933972254741)) (lf 140753864851676))) (node (node (node (lf 1204363) (lf 3522861) (lf 1204363) (lf 1204363)) (node (lf 88521223397517) (lf 128652189565034) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325103) (lf 1008906380142968886) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 7305577262904345001996) (lf 14832853205) (lf 14832853205))) (node (node (lf 112710479126669) (lf 3277151) (lf 112710479126669) (lf 112710479126669)) (node (lf 12013854883) (lf 981868289704280088) (lf 12013854883) (lf 12013854883)) (node (lf 14027366537) (lf 981901273710936148) (lf 14027366537) (lf 14027366537)) (lf 7181492323)) (node (node (lf 10134659219) (lf 819738704125280280) (lf 10134659219) (lf 10134659219)) (node (lf 26941055082509) (lf 819749697026965548) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1103458883646619656) (lf 7449862223) (lf 7449862223)) (lf 974931)) (node (node (lf 1677910037) (lf 981884783653765174) (lf 1677910037) (lf 1677910037)) (node (lf 6863008549520194945170) (lf 8634040095779488186420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775721031) (lf 1103475378200330276) (lf 52232775721031) (lf 52232775721031)) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3277119) (lf 4630814725) (lf 4630814725)) (node (lf 4228112411) (lf 8264916047727113371672) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 7896161328929044070458) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938767) (lf 7674566187574735667212) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 385031) (lf 3408231) (lf 385031) (lf 385031)) (node (lf 11611185285) (lf 7527082315773431414812) (lf 11611185285) (lf 11611185285)) (node (lf 120410416455883) (lf 981902374564741206) (lf 120410416455883) (lf 120410416455883)) (lf 13208364209366475784230)) (node (node (lf 46732801155093) (lf 954848891969896476) (lf 46732801155093) (lf 46732801155093)) (node (lf 1062946280693858444) (lf 1008900882584829996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192721) (lf 1103500665089097736) (lf 62128917192721) (lf 62128917192721)) (lf 1859763)) (node (node (lf 84122774184073) (lf 102261426962443) (lf 84122774184073) (lf 84122774184073)) (node (lf 7986470967) (lf 98963563511860) (lf 7986470967) (lf 7986470967)) (node (lf 9076798002144061571270) (lf 1103512761998884906) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326217))) (node (node (node (lf 1237127) (lf 3342663) (lf 1237127) (lf 1237127)) (node (lf 6509830175) (lf 7527091320773662916632) (lf 6509830175) (lf 6509830175)) (node (lf 11953940561512599404548) (lf 1008908578629353530) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 14967070935) (lf 7674728322658879438870) (lf 14967070935) (lf 14967070935))) (node (node (lf 1433759) (lf 3457393) (lf 1433759) (lf 1433759)) (node (lf 1368229) (lf 819740902141902876) (lf 1368229) (lf 1368229)) (node (lf 44535388921869) (lf 119854821310554) (lf 44535388921869) (lf 44535388921869)) (lf 131407411962027)) (node (node (lf 99516339626117) (lf 819754097556504628) (lf 99516339626117) (lf 99516339626117)) (node (lf 11745452199) (lf 819754095744565300) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 882782501033508876) (lf 5839151171) (lf 5839151171)) (lf 7986667575)) (node (node (lf 32437539397651) (lf 116556286296075) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076653868811560468630) (lf 7896125297933001785398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769369) (lf 1103492972534120516) (lf 66526963769369) (lf 66526963769369)) (lf 3227927)))) (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 8043618171440365453450) (lf 9060679780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466155454634) (lf 963870383332311094) (lf 104466155454634) (lf 104466155454634)) (node (lf 12765696388194831515674) (lf 7453367386077380771848) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 1155211) (lf 3359063) (lf 1155211) (lf 1155211)) (node (lf 1008894837821472912) (lf 954846690597830680) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027382981) (lf 112158239916108) (lf 14027382981) (lf 14027382981)) (lf 123709890961569)) (node (node (lf 11879456905) (lf 3391869) (lf 11879456905) (lf 11879456905)) (node (lf 102816082649251) (lf 1053928082765594652) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854107422429315212) (lf 134699302215688) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040943791)) (node (node (lf 100615985504407) (lf 1053941278180196404) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959840803) (lf 7896161325630509187124) (lf 3959840803) (lf 3959840803)) (node (lf 12544308436063486509076) (lf 1103472079396962336) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17248936127))) (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 121506572181645) (lf 6715317487938654404632) (lf 121506572181645) (lf 121506572181645)) (node (lf 860289795624386718) (lf 100063612010550) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305037) (lf 8191020978444014092300) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552835717) (lf 3440993) (lf 112711552835717) (lf 112711552835717)) (node (lf 8338730055520019054755) (lf 1008889886931681304) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1777873) (lf 1008922871475208276) (lf 1777873) (lf 1777873)) (lf 15772442787)) (node (node (lf 10403111059) (lf 1008889888475185176) (lf 10403111059) (lf 10403111059)) (node (lf 1351106279510409228) (lf 8043618180232095678508) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 720650715424620552) (lf 16040730831) (lf 16040730831)) (lf 1007667)) (node (node (lf 1677910025) (lf 100064887078966) (lf 1677910025) (lf 1677910025)) (node (lf 3557072917) (lf 981883681524891700) (lf 3557072917) (lf 3557072917)) (node (lf 52232641372183) (lf 1103489671851704356) (lf 52232641372183) (lf 52232641372183)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 3473729) (lf 10000375941) (lf 10000375941)) (node (lf 6375858207) (lf 6862999526919656341528) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 8634031091878768312378) (lf 14161600707) (lf 14161600707)) (node (lf 12913153249393756454942) (lf 7969759128750899150860) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 81605370723245044590002182) (lf 3391851) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 56628540203047) (lf 8264952078723155656732) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314784459) (lf 1008923972329013334) (lf 129207314784459) (lf 129207314784459)) (lf 61030076801099)) (node (node (lf 86321931657363) (lf 85768752300043) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 94566053888044) (lf 4228259887) (lf 4228259887)) (node (lf 14027448525) (lf 666609718516678668) (lf 14027448525) (lf 14027448525)) (lf 991349)) (node (node (lf 119307280507017) (lf 112157031759883) (lf 119307280507017) (lf 119307280507017)) (node (lf 65425170161703) (lf 98964100399156) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061472918) (lf 1103492971191943216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326221))) (node (node (node (lf 9739988966106397196292) (lf 3260747) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 53328528777233) (lf 8264961083723387158552) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295867589) (lf 102262098395194) (lf 14295867589) (lf 14295867589)) (node (lf 14967038159) (lf 7969786158045244817434) (lf 14967038159) (lf 14967038159))) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (node (lf 11879620745) (lf 918820093944234012) (lf 11879620745) (lf 11879620745)) (node (lf 1495239061920104460) (lf 119854821408858) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1071986469458690218)) (node (node (lf 6641530511650192507012) (lf 954862086109429812) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 7896044232040197341236) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1103500665357533196) (lf 14295916739) (lf 14295916739)) (lf 8121147481)) (node (node (lf 50031738707987) (lf 117657073123414) (lf 50031738707987) (lf 50031738707987)) (node (lf 991287) (lf 8633995060882726027318) (lf 991287) (lf 991287)) (node (lf 14564384981) (lf 1103496271203270726) (lf 14564384981) (lf 14564384981)) (lf 3162395)))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 18143888236557) (lf 128652189450342) (lf 18143888236557) (lf 18143888236557)) (node (lf 855786745484361882) (lf 981884781170737206) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 5682263784414951669772) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1155085) (lf 3277145) (lf 1155085) (lf 1155085)) (node (lf 2885984291) (lf 954846691940007960) (lf 2885984291) (lf 2885984291)) (node (lf 14564335815) (lf 1053954471044661324) (lf 14564335815) (lf 14564335815)) (lf 8302034753247350751392)) (node (node (lf 14027202705) (lf 3506557) (lf 14027202705) (lf 14027202705)) (node (lf 6862972516324592599178) (lf 7896017206044386557996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 134701181263908) (lf 5436465223) (lf 5436465223)) (lf 202317723713584)) (node (node (lf 118208171532435) (lf 98964099989515) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550840499) (lf 954862083894837300) (lf 12550840499) (lf 12550840499)) (node (lf 121510330671253) (lf 792721503602212896) (lf 121510330671253) (lf 121510330671253)) (lf 16577716415))) (node (node (node (lf 872488965) (lf 3211577) (lf 872488965) (lf 872488965)) (node (lf 990878240020267148) (lf 702645111464624152) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 401441) (lf 1053942375879884854) (lf 401441) (lf 401441)) (node (lf 14832738461) (lf 7453160222693544607756) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046280383705464964) (lf 3539297) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 29140078338053) (lf 83570400722968) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663051) (lf 1008922872817385556) (lf 1663051) (lf 1663051)) (lf 1603345245797105700)) (node (node (lf 14161240211) (lf 83572212678680) (lf 14161240211) (lf 14161240211)) (node (lf 95119232770189) (lf 7896161321232462676012) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1103475376321282056) (lf 14966972615) (lf 14966972615)) (lf 2023669)) (node (node (lf 1677893641) (lf 1053942377423388726) (lf 1677893641) (lf 1677893641)) (node (lf 134152566751380) (lf 981883682867068980) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441649815) (lf 1103500666968145956) (lf 119311441649815) (lf 119311441649815)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 14966595743) (lf 8043591147639215128600) (lf 14966595743) (lf 14966595743)) (node (lf 8338874188302428700867) (lf 8265105217603160948794) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195727) (lf 7010456383720266088468) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1433745) (lf 3162479) (lf 1433745) (lf 1433745)) (node (lf 10847144912193109417990) (lf 810733702887145500) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314768067) (lf 117655261200470) (lf 129207314768067) (lf 129207314768067)) (lf 13355992209000575352874)) (node (node (lf 117108525670547) (lf 810742494416699403) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 7527091336166825705524) (lf 7449468971) (lf 7449468971)) (node (lf 14027432081) (lf 1103469879031496716) (lf 14027432081) (lf 14027432081)) (lf 2007253)) (node (node (lf 720660063086346376) (lf 963886877818667092) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642742935) (lf 7527109351664846848054) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 972874284790382640) (lf 66526426882133) (lf 66526426882133)) (lf 3260687))) (node (node (node (lf 1188963496839159814) (lf 3457357) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 87046200935750735069642768) (lf 819738702581776408) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 954875284410613892) (lf 102262635282490) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 53332690018385) (lf 7969903254934091546656) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5435957261) (lf 3539315) (lf 5435957261) (lf 5435957261)) (node (lf 96768164659336) (lf 8634031075386093895708) (lf 96768164659336) (lf 96768164659336)) (node (lf 130306155323595) (lf 1053965465624068192) (lf 130306155323595) (lf 130306155323595)) (lf 15906726093)) (node (node (lf 7822230220957683957892) (lf 981883683873701940) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7583703087) (lf 8633913994989921583156) (lf 7583703087) (lf 7583703087)) (node (lf 14430134419) (lf 1103489670777962516) (lf 14430134419) (lf 14430134419)) (lf 1007675)) (node (node (lf 85232590957989897410068490) (lf 117656804851798) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 991257) (lf 8043735279319965663286) (lf 991257) (lf 991257)) (node (lf 14564384921) (lf 1103503968992739416) (lf 14564384921) (lf 14564384921)) (lf 3326235))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 155653) (lf 155653)) (node (lf 120409073885339) (lf 119856096542810) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104751532957909034) (lf 954863184077553718) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008925627905638552) (lf 7674476113383164837896) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 1187977) (lf 3342673) (lf 1187977) (lf 1187977)) (node (lf 123705863938201) (lf 8264979098121896673304) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736550504384708614) (lf 954875279242330188) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1585320401457315872) (lf 7969786166841337839658) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (node (lf 90068884478223274941366282) (lf 1008892085149630492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 8053899364) (lf 121510062301325) (lf 121510062301325)) (lf 62129856929895)) (node (node (lf 84022336846697872777953286) (lf 1008905281906409524) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318457409680) (lf 8043699249423435006004) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972369477) (lf 972859991139221526) (lf 48933972369477) (lf 48933972369477)) (lf 2007277))) (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (node (lf 1279038238836817932) (lf 8053899275) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911309487) (lf 1008906378935009334) (lf 105015911309487) (lf 105015911309487)) (node (lf 990912328639266970) (lf 6493920523659648335884) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 86321394720901) (lf 3473755) (lf 86321394720901) (lf 86321394720901)) (node (lf 12013838499) (lf 963853890657894424) (lf 12013838499) (lf 12013838499)) (node (lf 1630345) (lf 8634040113371674230868) (lf 1630345) (lf 1630345)) (lf 1859683)) (node (node (lf 3422724115) (lf 702645114081869848) (lf 3422724115) (lf 3422724115)) (node (lf 26941055131685) (lf 7896026213243641315372) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 134703462965318) (lf 7449731147) (lf 7449731147)) (lf 958547)) (node (node (lf 7896026205551489900678) (lf 954863185889493046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 8265105214304626065460) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 972865488697360416) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140753462083774))) (node (node (node (lf 2483134469) (lf 3473723) (lf 2483134469) (lf 2483134469)) (node (lf 4228128799) (lf 6715389545532692463640) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 918836585276473402) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034719) (lf 7969687071156861091852) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 647185) (lf 3506533) (lf 647185) (lf 647185)) (node (lf 11611185315) (lf 7822194192156302082076) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385855918090) (lf 1053958869091172436) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 65427854647335)) (node (node (lf 46732801122323) (lf 810733704162213916) (lf 46732801122323) (lf 46732801122323)) (node (lf 1062946280693907620) (lf 963864885103083564) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192783) (lf 1103490769484300296) (lf 62128917192783) (lf 62128917192783)) (lf 2023635)) (node (node (lf 5972959257) (lf 100063611633675) (lf 5972959257) (lf 5972959257)) (node (lf 3691405351) (lf 1008905280631341108) (lf 3691405351) (lf 3691405351)) (node (lf 122609976533143) (lf 1103500667102363686) (lf 122609976533143) (lf 122609976533143)) (lf 3227913))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (node (lf 14966579351) (lf 810731503327019032) (lf 14966579351) (lf 14966579351)) (node (lf 55530505150469) (lf 981886980865081402) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101321423) (lf 7969714098252183502870) (lf 15101321423) (lf 15101321423))) (node (node (lf 1302663) (lf 3375473) (lf 1302663) (lf 1302663)) (node (lf 819750800901554310) (lf 819740900933943324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 1008926170815397978) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 130307900334251)) (node (node (lf 99516071190661) (lf 94567329103916) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702695) (lf 819754094939258932) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 855760902866583564) (lf 5839167571) (lf 5839167571)) (lf 8121147447)) (node (node (lf 972865490711117960) (lf 116557561512020) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1107989974220161174) (lf 8633913996089433210934) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769429) (lf 1103500668712976446) (lf 66526963769429) (lf 66526963769429)) (lf 3227925)))) (node (node (node (node (lf 286731) (lf 3195173) (lf 286731) (lf 286731)) (node (lf 6862900449933387776138) (lf 123154631426144) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 963870382527004726) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844703002698) (lf 7969669054559328321544) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 221195) (lf 3473749) (lf 221195) (lf 221195)) (node (lf 8264866511433774596240) (lf 7896161310237346398232) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14430036163) (lf 981896877006602316) (lf 14430036163) (lf 14430036163)) (lf 123710025179345)) (node (node (lf 11879456909) (lf 3187075) (lf 11879456909) (lf 11879456909)) (node (lf 102815948431523) (lf 85769960849436) (lf 102815948431523) (lf 102815948431523)) (node (lf 8117504253868195217548) (lf 128650914381926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13503521126143398363182)) (node (node (lf 84023517546408279781031942) (lf 1053941275965161479) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 8633995059783214399540) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623812) (lf 1103490770692259866) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17249001711))) (node (node (node (lf 1335435) (lf 3309873) (lf 1335435) (lf 1335435)) (node (lf 86322065875085) (lf 9060679792) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 100062404050998) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 7453151215494289850380) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 15235080355) (lf 1008889886126374936) (lf 15235080355) (lf 15235080355)) (node (lf 1777861) (lf 981901273845153876) (lf 1777861) (lf 1777861)) (lf 6913024067)) (node (node (lf 10403094675) (lf 819738704393715736) (lf 10403094675) (lf 10403094675)) (node (lf 1351106279510458404) (lf 8633895976193365557292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 675614719150833672) (lf 14027448523) (lf 14027448523)) (lf 974899)) (node (node (lf 18143619768329) (lf 1008906381149601846) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 963869283820683316) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 1103478676735262756) (lf 52232775720983) (lf 52232775720983)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 6375596059) (lf 774702705502683160) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 8043735281518988918842) (lf 14161584323) (lf 14161584323)) (node (lf 52232909938719) (lf 7969714092754625363980) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 385055) (lf 3424615) (lf 385055) (lf 385055)) (node (lf 12148056197) (lf 7822230220953321111580) (lf 12148056197) (lf 12148056197)) (node (lf 129206509478091) (lf 1008923970986836054) (lf 129206509478091) (lf 129206509478091)) (lf 13208400238163494748198)) (node (node (lf 46732801187861) (lf 954848892238331932) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 94564845912108) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 972852294557827080) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1728691)) (node (node (lf 119307280507029) (lf 1053944576715079738) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691307031) (lf 98964100382772) (lf 3691307031) (lf 3691307031)) (node (lf 8191327264458147414166) (lf 1103486374122078256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178765))) (node (node (node (lf 1368199) (lf 3162443) (lf 1368199) (lf 1368199)) (node (lf 2214830105) (lf 7822239225953552613400) (lf 2214830105) (lf 2214830105)) (node (lf 13758931139) (lf 1008908579166224442) (lf 13758931139) (lf 13758931139)) (node (lf 122610245099679) (lf 7674755344256643710998) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 11879637129) (lf 7822257242551085383708) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 119854284456026) (lf 42336231399437) (lf 42336231399437)) (lf 131407411765419)) (node (node (lf 117108525670533) (lf 837768495797583924) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819226795) (lf 819754096281436212) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 1103490769752735756) (lf 5839151123) (lf 5839151123)) (lf 2023639)) (node (node (lf 50029725442067) (lf 116557561659476) (lf 50029725442067) (lf 50029725442067)) (node (lf 450613) (lf 8265060179407863906358) (lf 450613) (lf 450613)) (node (lf 12691792317210438565912) (lf 1103500669115629636) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3277079)))) (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 8043618172539877081226) (lf 8053882891) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454618) (lf 963870383869182006) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610379350171) (lf 7674728314962298044424) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1269899) (lf 3408215) (lf 1269899) (lf 1269899)) (node (lf 1008894837687255184) (lf 954846690732048408) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14564253893) (lf 1053954470105104460) (lf 14564253893) (lf 14564253893)) (lf 123709890896033)) (node (node (lf 14026940553) (lf 3416479) (lf 14026940553) (lf 14026940553)) (node (lf 129204361715875) (lf 85769960947740) (lf 129204361715875) (lf 129204361715875)) (node (lf 8707854109071898083468) (lf 134699570651148) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 131407344681134)) (node (node (lf 118208171548823) (lf 98965375549492) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840787) (lf 8043735278220454035508) (lf 3959840787) (lf 3959840787)) (node (lf 119311307530389) (lf 747685507328426016) (lf 119311307530389) (lf 119311307530389)) (lf 17248805055))) (node (node (node (lf 1597603) (lf 3506485) (lf 1597603) (lf 1597603)) (node (lf 720662262378037388) (lf 7822122132363240767512) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516145) (lf 1053942375477198902) (lf 516145) (lf 516145)) (node (lf 15101304989) (lf 8781316788803793485836) (lf 15101304989) (lf 15101304989))) (node (node (lf 112711552966797) (lf 3473761) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351717) (lf 1008889887468552216) (lf 1351717) (lf 1351717)) (node (lf 1712265) (lf 1008922871609426004) (lf 1712265) (lf 1712265)) (lf 128658095751330)) (node (node (lf 12013723795) (lf 1008889888743620632) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292645) (lf 837764095402262572) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1103472077786349576) (lf 13893198023) (lf 13893198023)) (lf 811091)) (node (node (lf 48929945346057) (lf 100062403674119) (lf 48929945346057) (lf 48929945346057)) (node (lf 11363716796102272647188) (lf 981883681659109428) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038939215151126) (lf 1103490771363348516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260675))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (node (lf 10805829787) (lf 7527082313574408159256) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 954865383100809274) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393488019486) (lf 7969786150348663422988) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1187979) (lf 3441003) (lf 1187979) (lf 1187979)) (node (lf 10846928735012479320070) (lf 810733701544968220) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416439491) (lf 117654590095446) (lf 120410416439491) (lf 120410416439491)) (lf 61030076604459)) (node (node (lf 99516071190675) (lf 85770967646236) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 1053936878858616876) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 1103463281961631756) (lf 123709085573325) (lf 123709085573325)) (lf 958565)) (node (node (lf 88520954912905) (lf 112159246712908) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841255) (lf 1053941276368257076) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798001593970114710) (lf 1103496269726875696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162383))) (node (node (node (lf 9739988966106397196292) (lf 3342667) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6509830173) (lf 819738701776470040) (lf 6509830173) (lf 6509830173)) (node (lf 13758931077) (lf 102262635266106) (lf 13758931077) (lf 13758931077)) (node (lf 14967038111) (lf 7969903251635556663322) (lf 14967038111) (lf 14967038111))) (node (node (lf 1140957193) (lf 3424627) (lf 1140957193) (lf 1140957193)) (node (lf 1450149) (lf 7896161312436369653788) (lf 1450149) (lf 1450149)) (node (lf 1495237412451287052) (lf 123153356193888) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1071986469458493610)) (node (node (lf 7822122132367603810436) (lf 954862086377865268) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 8043618184630142189620) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 972854493581082636) (lf 14295916691) (lf 14295916691)) (lf 1693419988264583256)) (node (node (lf 85231410240267290920763402) (lf 117654589980683) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120623129) (lf 918834387058524214) (lf 8120623129) (lf 8120623129)) (node (lf 119311441764505) (lf 1103500669249847366) (lf 119311441764505) (lf 119311441764505)) (lf 3195163)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 15944730714125) (lf 9060614246) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8634058111277509328950) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 5903624713299868942348) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 42334217805837) (lf 3342681) (lf 42334217805837) (lf 42334217805837)) (node (lf 3422855203) (lf 8265105198911463276568) (lf 3422855203) (lf 3422855203)) (node (lf 1712327) (lf 112158240014412) (lf 1712327) (lf 1712327)) (lf 9445746397716005191840)) (node (node (lf 7674638256168252833928) (lf 3539325) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8633859947400709554314) (lf 8043591158634331406380) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 134701315481638) (lf 6376005711) (lf 6376005711)) (lf 1657386792661942320)) (node (node (lf 118209782145171) (lf 98965375615028) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170915) (lf 8634031088580233429044) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406084) (lf 1103489671583268896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16040845503))) (node (node (node (lf 1409359877) (lf 3227961) (lf 1409359877) (lf 1409359877)) (node (lf 990879889489035404) (lf 702645111598841880) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 175926021586976) (lf 1053942376416755766) (lf 175926021586976) (lf 175926021586976)) (node (lf 8265136760400524181660) (lf 7674521151578461880332) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 7527046286980976582794) (lf 3375461) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 55528894341157) (lf 83570937593880) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 116555749556308) (lf 58829979623499) (lf 58829979623499)) (lf 13134604253569890156580)) (node (node (lf 7748434236364146507923) (lf 83570936971271) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130303739125925) (lf 8043735273822407524396) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714439) (lf 1103478674856214536) (lf 16040714439) (lf 16040714439)) (lf 2007267)) (node (node (lf 48929945329673) (lf 1053942377691824182) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098977826827436180) (lf 1008905279289163828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976631495) (lf 1103503965503078436) (lf 122609976631495) (lf 122609976631495)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 10671579287) (lf 8264952076524132401176) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 963872582892437562) (lf 1613893) (lf 1613893)) (node (lf 15101321435) (lf 7969687075554907602964) (lf 15101321435) (lf 15101321435))) (node (node (lf 1695889) (lf 3244399) (lf 1695889) (lf 1695889)) (node (lf 88859811120685952352403462) (lf 6863008536317934354460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 117655798071382) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13355992207350703931434)) (node (node (lf 117110136283283) (lf 810742500255236140) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 7822239241346715402292) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 720652914447876108) (lf 123709085556881) (lf 123709085556881)) (lf 2007221)) (node (node (lf 7969714099905612644488) (lf 1008922873824018516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 135802505322663) (lf 7822257256844736544822) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603545) (lf 1103512762401538096) (lf 48934106603545) (lf 48934106603545)) (lf 3293455))) (node (node (node (lf 10268778629) (lf 3490125) (lf 10268778629) (lf 10268778629)) (node (lf 88521357631641) (lf 819738703118647320) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630279) (lf 1053944575440011322) (lf 1630279) (lf 1630279)) (node (lf 53332690018337) (lf 8191264183819008819232) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 2214731785) (lf 3252619) (lf 2214731785) (lf 2214731785)) (node (lf 1400875) (lf 954848890963263516) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1053965466160939104) (lf 114912724082829) (lf 114912724082829)) (lf 15906726061)) (node (node (lf 7822230220957885309060) (lf 981883684142137396) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7583703085) (lf 837768494254080052) (lf 7583703085) (lf 7583703085)) (node (lf 14698569923) (lf 720658411603361814) (lf 14698569923) (lf 14698569923)) (lf 25502367860)) (node (node (lf 102815008792731) (lf 117655797940235) (lf 102815008792731) (lf 102815008792731)) (node (lf 1405189058061565976) (lf 8265096208204882935862) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 15101272277) (lf 1103512765085892696) (lf 15101272277) (lf 15101272277)) (lf 3375389))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 286725) (lf 286725)) (node (lf 102815008776339) (lf 123154631262304) (lf 102815008776339) (lf 102815008776339)) (node (lf 11585104751532957909018) (lf 954863184614424630) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 5534689829625983565832) (lf 1794139) (lf 1794139))) (node (node (lf 1253513) (lf 3375445) (lf 1253513) (lf 1253513)) (node (lf 123705863938193) (lf 837753100285984792) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504854511622) (lf 8265105227498765598796) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1585320401457250336) (lf 7969903260431649685546) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 5436219409) (lf 3473785) (lf 5436219409) (lf 5436219409)) (node (lf 90068884532267569981440010) (lf 1008892085283848220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323533) (lf 128650914381924) (lf 130306155323533) (lf 130306155323533)) (lf 62129856897103)) (node (node (lf 84023517438318590189256710) (lf 98965375451188) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 8265060178308352278580) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 1103503964563554326) (lf 48933972369429) (lf 48933972369429)) (lf 2007261))) (node (node (node (lf 1335431) (lf 3440941) (lf 1335431) (lf 1335431)) (node (lf 1279039888305586188) (lf 9329115238) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911309471) (lf 8634085132875273601078) (lf 105015911309471) (lf 105015911309471)) (node (lf 999919527894007962) (lf 7010429357724455305228) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 112709673787525) (lf 3490139) (lf 112709673787525) (lf 112709673787525)) (node (lf 15235063971) (lf 963853891194765336) (lf 15235063971) (lf 15235063971)) (node (lf 14564335813) (lf 963886876006727764) (lf 14564335813) (lf 14564335813)) (lf 6913040483)) (node (node (lf 1812127763) (lf 810731504870522904) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131661) (lf 8264961094718503436332) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 134704134053968) (lf 6375989319) (lf 6375989319)) (lf 1007735)) (node (node (lf 7896026205551422750854) (lf 963870384875814966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824099) (lf 963869283015376948) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1103503965234642976) (lf 1761367) (lf 1761367)) (lf 135255903944894))) (node (node (node (lf 4630618117) (lf 3506491) (lf 4630618117) (lf 4630618117)) (node (lf 6375612447) (lf 7822194189957278826520) (lf 6375612447) (lf 6375612447)) (node (lf 5570617411) (lf 918836586081779770) (lf 5570617411) (lf 5570617411)) (node (lf 53332690001999) (lf 6272613637970259607564) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 253963) (lf 3539301) (lf 253963) (lf 253963)) (node (lf 12148056227) (lf 774704905868115996) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 116556286525524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13208400242012121219142)) (node (node (lf 29139004497941) (lf 819740903148535836) (lf 29139004497941) (lf 29139004497941)) (node (lf 1062946280693907596) (lf 963864886311043116) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192781) (lf 1103492968507588616) (lf 62128917192781) (lf 62128917192781)) (lf 2023603)) (node (node (lf 5972893705) (lf 100064887242806) (lf 5972893705) (lf 5972893705)) (node (lf 4228309031) (lf 98962892423220) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068439) (lf 1103478677137915946) (lf 135804653068439) (lf 135804653068439)) (lf 3260681))) (node (node (node (lf 581639) (lf 3260743) (lf 581639) (lf 581639)) (node (lf 14966841503) (lf 810731503863889944) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021381) (lf 981886981401952314) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321375) (lf 7969759134248457289750) (lf 15101321375) (lf 15101321375))) (node (node (lf 1433735) (lf 3408241) (lf 1433735) (lf 1433735)) (node (lf 11879637157) (lf 8633895967397272535068) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 1008926171352268890) (lf 1679437) (lf 1679437)) (lf 130307900137643)) (node (node (lf 117108257235077) (lf 819754097288069172) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819243183) (lf 819754095073476660) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1103486371706159116) (lf 6107603027) (lf 6107603027)) (lf 7986798679)) (node (node (lf 1269787) (lf 116556286296071) (lf 1269787) (lf 1269787)) (node (lf 1107986125593821334) (lf 837769594302578742) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287332377) (lf 972881981371777086) (lf 53332287332377) (lf 53332287332377)) (lf 3162391)))) (node (node (node (node (lf 548875) (lf 3309861) (lf 548875) (lf 548875)) (node (lf 8043492070650799079562) (lf 6845923339) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911211163) (lf 963870382661222454) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844703002650) (lf 7305604282303086018568) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 352267) (lf 3490133) (lf 352267) (lf 352267)) (node (lf 1008894837821505688) (lf 8043735262827291246616) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14430101703) (lf 1008918473562914892) (lf 14430101703) (lf 14430101703)) (lf 123710025179297)) (node (node (lf 14026940557) (lf 3219847) (lf 14026940557) (lf 14026940557)) (node (lf 129204227498147) (lf 85769423994908) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707800064226900869260) (lf 8053981286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13503516619794991923246)) (node (node (lf 100615582834835) (lf 1053941277911760948) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691405347) (lf 918833287546896436) (lf 3691405347) (lf 3691405347)) (node (lf 12544308436063486623764) (lf 909811795379175450) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17249001663))) (node (node (node (lf 1597579) (lf 3277107) (lf 1597579) (lf 1597579)) (node (lf 121506572230805) (lf 9329115248) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819292335) (lf 1053942375477182518) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 7674512144379207122956) (lf 14832853149) (lf 14832853149))) (node (node (lf 95118293049477) (lf 3342687) (lf 95118293049477) (lf 95118293049477)) (node (lf 12013887651) (lf 1008889886260592664) (lf 12013887651) (lf 12013887651)) (node (lf 14564237449) (lf 8634058127770183745620) (lf 14564237449) (lf 14564237449)) (lf 6913024035)) (node (node (lf 12013707411) (lf 954846692946640920) (lf 12013707411) (lf 12013707411)) (node (lf 1351106279510458380) (lf 819749698234925100) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448519) (lf 1103466580228128776) (lf 14027448519) (lf 14027448519)) (lf 1007715)) (node (node (lf 2214797335) (lf 1008906381418037302) (lf 2214797335) (lf 2214797335)) (node (lf 3557187621) (lf 963869284357554228) (lf 3557187621) (lf 3557187621)) (node (lf 48934106488855) (lf 792723702625468452) (lf 48934106488855) (lf 48934106488855)) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (node (lf 4228112407) (lf 774702706844860440) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 8265096210403906191418) (lf 15235326147) (lf 15235326147)) (node (lf 12913153249393756520526) (lf 7969732107153134878732) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 647199) (lf 3457383) (lf 647199) (lf 647199)) (node (lf 810742502000967812) (lf 7896017197248293535772) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 120410282221763) (lf 8634085150467459645526) (lf 120410282221763) (lf 120410282221763)) (lf 13208400242012120989734)) (node (node (lf 46732801122309) (lf 963856091224653852) (lf 46732801122309) (lf 46732801122309)) (node (lf 3288719403) (lf 94566053871660) (lf 3288719403) (lf 3288719403)) (node (lf 12396716465226540220432) (lf 1103503963624030216) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1108019663920054450)) (node (node (lf 88520954929289) (lf 102263642062906) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638307680295) (lf 1053941275965571124) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571222) (lf 1103489672657010736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195149))) (node (node (node (lf 1630343) (lf 3195211) (lf 1630343) (lf 1630343)) (node (lf 53328528777241) (lf 7896026202248525037592) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295802051) (lf 102261427306554) (lf 14295802051) (lf 14295802051)) (node (lf 14967070927) (lf 7010483408616565243930) (lf 14967070927) (lf 14967070927))) (node (node (lf 1695919) (lf 3539313) (lf 1695919) (lf 1695919)) (node (lf 1450151) (lf 837755299309240348) (lf 1450151) (lf 1450151)) (node (lf 44535388872717) (lf 119854821326938) (lf 44535388872717) (lf 44535388872717)) (lf 129207851638955)) (node (node (lf 117110136348821) (lf 837768496066019380) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 7527109350565335220276) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 1103496267310956556) (lf 14430150867) (lf 14430150867)) (lf 2023607)) (node (node (lf 50031738724379) (lf 1008923973335646294) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120623157) (lf 918834386253217846) (lf 8120623157) (lf 8120623157)) (node (lf 12691900407449987498008) (lf 1103503967650562116) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3293463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 9329115236) (lf 1286173) (lf 1286173)) (node (lf 104466155389082) (lf 8265123229802647207990) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245066955) (lf 7674755336560062316552) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1400971) (lf 3424599) (lf 1400971) (lf 1400971)) (node (lf 1335331) (lf 8634031073187070640152) (lf 1335331) (lf 1335331)) (node (lf 1630405) (lf 112157703061580) (lf 1630405) (lf 1630405)) (lf 123709622460577)) (node (node (lf 11879587985) (lf 3441021) (lf 11879587985) (lf 11879587985)) (node (lf 129205167055019) (lf 6715425585324827770924) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 134700107522068) (lf 1695823) (lf 1695823)) (lf 62129856716849)) (node (node (lf 118209782161559) (lf 98964099989511) (lf 118209782161559) (lf 118209782161559)) (node (lf 92484965266054652776169490) (lf 8265096207105371308084) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 117112149942421) (lf 792721503199559712) (lf 117112149942421) (lf 117112149942421)) (lf 16577847519))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 990879889489084564) (lf 7895909108658213191704) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 516129) (lf 100063075156022) (lf 516129) (lf 516129)) (node (lf 14832804045) (lf 5682272791614206427148) (lf 14832804045) (lf 14832804045))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 55528357404707) (lf 83569729634328) (lf 55528357404707) (lf 55528357404707)) (node (lf 1777801) (lf 8634085149367948017748) (lf 1777801) (lf 1777801)) (lf 55531981545509)) (node (node (lf 14161207443) (lf 83572212662296) (lf 14161207443) (lf 14161207443)) (node (lf 97318390292621) (lf 837764096744439852) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 738665113934135304) (lf 14966972619) (lf 14966972619)) (lf 811059)) (node (node (lf 5972893719) (lf 100064618659894) (lf 5972893719) (lf 5972893719)) (node (lf 99517816152213) (lf 8634058110177997701172) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 1103492970386636836) (lf 122610110881991) (lf 122610110881991)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 10805829783) (lf 7822230218754297856024) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 954865383637680186) (lf 14161633475) (lf 14161633475)) (node (lf 12913148743045081579550) (lf 5903633724897170210836) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1187975) (lf 3457387) (lf 1187975) (lf 1187975)) (node (lf 10847144907794593103878) (lf 810733701679185948) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509461699) (lf 117655261184086) (lf 129206509461699) (lf 129206509461699)) (lf 13355992209000575549514)) (node (node (lf 117108257235091) (lf 85771236081692) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 94566053969964) (lf 3154468903) (lf 3154468903)) (node (lf 15101206735) (lf 666609718919331852) (lf 15101206735) (lf 15101206735)) (lf 958549)) (node (node (lf 119307817394325) (lf 112159515148364) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642841239) (lf 1053941276905127988) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 936845487771353136) (lf 1777753) (lf 1777753)) (lf 3211535))) (node (node (node (lf 1188959098322862084) (lf 3391821) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6509830169) (lf 819738701910687768) (lf 6509830169) (lf 6509830169)) (node (lf 14295801989) (lf 1053944574500454458) (lf 14295801989) (lf 14295801989)) (node (lf 8265145767599913156766) (lf 7969786161343779700768) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 2214731789) (lf 3473779) (lf 2214731789) (lf 2214731789)) (node (lf 1351817) (lf 8265096193911231774748) (lf 1351817) (lf 1351817)) (node (lf 1495239061920055308) (lf 123152819339360) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1062978719843958954)) (node (node (lf 7822230220957885309074) (lf 963869285364187188) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8781505959783715651750) (lf 8264979113515059462196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 1103478675661520916) (lf 14698602707) (lf 14698602707)) (lf 1007723)) (node (node (lf 85232590831888008332066826) (lf 117657073139798) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 434201) (lf 918834387595395126) (lf 434201) (lf 434201)) (node (lf 15101272279) (lf 1103496271471706186) (lf 15101272279) (lf 15101272279)) (lf 3244315)))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 18143888187405) (lf 7517028363) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341815) (lf 981884781841825846) (lf 4228341815) (lf 4228341815)) (node (lf 999920078253867210) (lf 6051198665889813790732) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2886000675) (lf 963853889852588056) (lf 2886000675) (lf 2886000675)) (node (lf 14027382921) (lf 8265105231896812109908) (lf 14027382921) (lf 14027382921)) (lf 9445746397716005126304)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 8633913990596238000266) (lf 810742497637990444) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449747535) (lf 134701583917098) (lf 7449747535) (lf 7449747535)) (lf 202317723467824)) (node (node (lf 6715326495144419672198) (lf 837769595577647158) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 954862084565925940) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 1103490771094913056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140753999085790))) (node (node (node (lf 2483101701) (lf 3359035) (lf 2483101701) (lf 2483101701)) (node (lf 1302559) (lf 8633778871607937433624) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 100063612108854) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 6272586616372495335436) (lf 1826911) (lf 1826911))) (node (node (lf 7527046286980775231620) (lf 3391845) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 55528357404677) (lf 83570937610264) (lf 55528357404677) (lf 55528357404677)) (node (lf 58829979639883) (lf 116556286427220) (lf 58829979639883) (lf 58829979639883)) (lf 1603345245796859940)) (node (node (lf 1220629) (lf 83571944390680) (lf 1220629) (lf 1220629)) (node (lf 97318390243469) (lf 8265096202707324796972) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 792708309462679560) (lf 16040845519) (lf 16040845519)) (lf 2007251)) (node (node (lf 5972893717) (lf 100064887177270) (lf 5972893717) (lf 5972893717)) (node (lf 134152566636692) (lf 1008905279423381556) (lf 134152566636692) (lf 134152566636692)) (node (lf 122609976631447) (lf 1103512761596231716) (lf 122609976631447) (lf 122609976631447)) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819095707) (lf 810731502521712664) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 8265123232001670463546) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025162959) (lf 7010483405318030360596) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1302667) (lf 3260783) (lf 1302667) (lf 1302667)) (node (lf 11745419427) (lf 7527091322972686172188) (lf 11745419427) (lf 11745419427)) (node (lf 8634004080183119200394) (lf 1053959968602800214) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131407546245347)) (node (node (lf 86321931657349) (lf 819749699509993516) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468967) (lf 7896026217641687826484) (lf 7449468967) (lf 7449468967)) (node (lf 15101206673) (lf 792710508083281932) (lf 15101206673) (lf 15101206673)) (lf 2023543)) (node (node (lf 972865490711134356) (lf 1008922874092453972) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 135801968320663) (lf 8043618185729653817398) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 1103489673596534846) (lf 66526963769431) (lf 66526963769431)) (lf 3326223))) (node (node (node (lf 1122437) (lf 3539277) (lf 1122437) (lf 1122437)) (node (lf 123705863954589) (lf 7822257240352062128152) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687883331) (lf 102262635364410) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332689952801) (lf 7969930276531855818784) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 3288473609) (lf 3375481) (lf 3288473609) (lf 3288473609)) (node (lf 32438613270563) (lf 8265105201110486532124) (lf 32438613270563) (lf 32438613270563)) (node (lf 112713566560397) (lf 123153356292192) (lf 112713566560397) (lf 112713566560397)) (lf 15906480301)) (node (node (lf 1237015) (lf 1008905279020367879) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 837768494790950964) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 720658412006014998) (lf 14698569875) (lf 14698569875)) (lf 2105589)) (node (node (lf 120407194837147) (lf 117657073287254) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 954863183272247350) (lf 1531963) (lf 1531963)) (node (lf 123709622493337) (lf 5460866824533992112136) (lf 123709622493337) (lf 123709622493337)) (lf 3391773))))))
set_option maxRecDepth 524288 in
private def p42396 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68a0d0c06b034116963ad85a48b431d6c2d0459d8eb616722d1c75b0b450eee3ae83ba877f1d741df43b98eba0ee274dc0951d35083e04a820e841b02541064213812a084a76ac75d1da93a460368e909fa31ea43c54fcf86ea3dc279fc25700d6072479f4fcd8d6200da414c8ed10513f2e085828a9f9301ac12b81cf033d3f1e37f850a9f8b1a3c147449180de12427c2c0ff1f093f0e1e6881890eb213443a47f3921a1fca7e0c09504c23ed27dfc38b1d593ef612b80f09f7700d423d4865831e04f240fc81f060d182e3058eac8fb7019443240d38fb6034a7dcc6030d453ede08d852f01e13ed608d8fb38a6203c27d8c0611e913ebe38b854e9f5b023c7b64fab8b623ab27d4c8610f813e9e30186989f1f11147c74fa583a20a4a7a7cf4f01a53cb61ab8f2c9f47046c7a84fa190c621be487886e9ea3025c1b180f089c302642704865878e0b723eac06101a61f5448687c100ee001c79747d981a63d440c3407581a61f543ec890d11fa1f04432807500121202272c09909c93e7e036836501e13e6e125808d1f353e761e888189f37049c7ccc3d11ed93e5e2ad80f09f2b00ec0514f5d8a3201847ae4f359e6a034a7c9c061001201d23efc7df01a53e4603081ad030d3e3e36a84c69f1b1f144414f8b8faa034a03dc06100f53e2606987d5121a1f0403b4f878942173a797cf2f05ad3e160d9881891e72454479873880e7018401f80729e573cac03d4f83835a03f41a888189f03018403a4f5980c2010403a4f3d8cfe154240cc0611eb222b440c82d50022001c79e4f5980c21f243f78f589e9f3d3c16d484b91c2212a7a0c01701a63d043d74823915a208a7bfc06b04ca16e40d0485d91fa21727bec2a3068d21ae426886a8faf1f5c0694f7b8f8a1f427bcc5690c82183a181c08f0605210648a88409ecf221442687d2867f024c086833f1ecd2bee57d8a63173a052456c4afb9ef2051c0a58afa9ef32a5c0a68a3e9eef1df4480891512253dd62fb869c914324544504903920a240a3eec7dd01a5222648a88889ee70b8c1f14f2982163ca27b8c53301e120460848810903f034c7a0881e903b243440e4f6f853e1b0c16e481591fa2052404c8090f8b23f43e24f6d80c6034c7a8818c907f247c41f4f6b82321a5c14947cf921e1f3a756c7390efa3ab44784f698d763cde39c8f3711793d9e02a80b69ebf243c40f4f4f9e9e20527a5c0651ebd2046049804d016d1ede026804f04751eb640888190f5a1edc3e088691e953d963ec80d29e973d2c03b4f6391fa21927b0c819115a21a27afc29f05ad3d7622284829eb711142d984888fd706cc7a447b380c603fc0d980d30faa1f643d687b30f821fac7acc073000a06127abc0991eab14b40784f4d9e9a034a7a9c8fd0fd53d463f58f4f91fa1f627a6c7db1dae0612416c7b710593d2e00484829e53024c1188f288fcf24343f34f4980e63cae0698f2b0f811fe647087f89e733ce44084f47849206127a2c90d10211fd648787f490c324344304f4381a61fd47a0c90f0fad3cd679a87dc842302541084f3f8256067a3f6c7ed11c2205a79ec18500e63cee3f38f39921a1f023f1c90f0fc53cde48f88f09d9302647644f3585aa3cce3db88189e630dc41f348d3922a234a797c81901a61edc3ee4215812a0852796c29f05a9085609982149e5724343ea4f2980a602da475c71b0f7b1ef44754f278a86142a792c09504293c8e2eb87749e431d6c23986370b390ab615582ad0e9d3c7e0cb83e69e3b02ac28a4f1b83de088278bc1611e2b1d7478a489391661eee3dd8f168f7f224c3df88ff0ee93c661fd8a4c9e2f240c3ba4f1587320eea785c77d0d0e3c2c489491192221df2445c88b0f76245e48b877c9e1b3c343424f1387f22c7a788cecb006d3c3e34287570aca22cc780858e9e1b2224785c91511613c260b182369e0f1d6c2b785f50c72058c2cf4f058eb60e6c0b483ba91eb23d439c4f0390023c06482888a913f227c48f87fc9dff229c45c88469dfb221c77dc91f113d3be639c88a3120a23d277bc91f11253bd620a8417074e0c72418c90510613bce01880330d693bc631d80ab050e08e2777c2b106de0c72776c76b0bc206042da4eeb86da0c6a774c36b06393b9e234801710b224343d54ee58df618b4269850a9dc71dd43418903120a22ca770c2a50546106276fc4150832025c151836d06393b762e285bd0279174e22885d29db7026429a845109c90a3606e80ed05193b664338ed791c21fb276ac39b07713b4e3b68ebe9da3038c07480369d9f1d5435fc6bf1d9b1df44608905122d3b2e15282a70e9d3b2629b84e49d8f14fc0784ec582621602761c6330a213b063a187490b9d3afe12d8676915324344544ebd825605d275dc6330a290a5606b80e505210a3e14a80d9051d3ae607582909d6f045c1c245d3813214d426e45cd8ba61d142e644f98132112c27c852d09b93ad631d878a9d671de425e8eb18c1a3abe3be889f1d5b247c4884eab920222fe48a88be9d530cb4753c77d105223b448c4ea58e7e3a8e37f8ea18c661e2a74fc779097a184a74ec5570abe03c274dc13b041d3a6674c8cb90bb6334274cc5df0bca329a74bc5730aea00da74ac37d0e3d3a4e3bd838d083e1012748c2a906d60b92747c7790c8215a43064e8d86fa0cb23bac7530ee9) (q (ReplayFast.packedGroup 6 0x28044e99079213621ec45250a18716102284ad095143d4266151831ca12b425484c909b13a61bec84fca19213b425c507509b8122022c8455099941e21fc415887d0116023c3aa909714321bf44b088f906621dec15a82bd13963b544c450978122023c83f50958122022c46c88d110fa4234849c6fb1432283c3bb875511e142460b783bea11f240c46a508d93a6422e2a384f2a1131e6c20a5087811a022c8405085944a1dbc841c3f31371420613a8222a0ff1aa436e507d82de167a83dc5390e2941e62b38612a0ef21ec40150758eda1e9a839c06510d23d8c7998f65001a0b5a838c093021603c2837c62d0c4941b602b80b888471004211506b89c213942258ebaa01b046480650698f9e218a833c48320cb3ea403b50638a7609542de904d0c320a1c33b506184b604647d94ed980c616cc47d8ed90319417e31a823ca0bb3ea47c0505b809a02e282cc3690a661c5282bc1331f91415604a86650cba03c4012820e8cd319a4829c5770c3d414612e81330419413e37f8512a09b186474d504b87920612350c6030d371a843c1869aa09304e41cd820ca08f093c1e88184a08b11ec256862b0b3d410e2bb86290cb2187a820c19f034e16e40f2503f825a0954114820ca07b03ec02384ef014540ee10682110276187a79ac08d00ca0d741258f34a073095c1494fcd8d663f3281bc6b50e9d40d631c878a90430d5c410503386ce0e12818c76f0f3d40be3308698a05b1154229874ea05721ac240481f811e0d64200881ea05305e431c823890430a7c20083c710420c1a79cc29900e63ce416a502787320ee2812c1231ff13e561ab8f94a04714ec248502180d6098c078501f8eda1ea433087a2a03b00ec2778f8120373dec05050198f9622142a8501784ca067a80ac6fb0ded404e25b81dea0230f1c7964fbd80d63ef2807c0f500763e02806c6910521402e31b878aa013100412581f4a00f0e8420c500586ce099c7da4ec784ce3b1a801c17502fa04bc1dc50018be615bc7904fff8d0215327fec44109013fee09581a69f9f098c0358fce9ff301241d981509fef1f0403b4f8d802a120a763c3751d8d20267c6854c84f7202413d4ff5879a3d1a7f9c38b0809141627780a08467043c119850501713fc641f89109fdf22e43ef87c110d601dc00484809fdb16cc0c64feb90921ce27f4c159058e00da7f3c3c108653f767ee84329fcb11242484f95853e3d1440e82d51f2a0c1a7f1c5a709213f8676582ce9eb73ccc3e4807a90433d6c4104fdf88661db47eec3750f3d3f6e3b6879e9fb3098c7ebc12b033d3f5642a877c9fa714f40784fcb8df61e2a7dbcecd0d793e6e018813507760b3a7cac3c11f230ffc2194503821e140c05d4f8f8dfa0d1a7c5c0e10865113e227844d0e9d3a863d48ea09f071ea43b686610f3d3dbe47c88b70d053d8643e88f89eb720547964f4f835a3d1a79ecf330f9201da797c2311f950fa60d4807a87c30f843a383e8923f3d84241491d8f8a01da48dc0651e5d24660328f4e8f5b019c3d6491582021532489c51d1e79243e0488f8e921b14ac32b490586ba3e6a47ec0671edd23ee2918f5a91ef01bc7db48f584863e42476c2431f05238e0458f9480ef018403b407980c201e236dc7770db51b763bb86dc8db31ddc36c46d78eee1b5a308c7790c2118363bc860c8d7b1d5435e41f5811a07d216ac06505a9028e04580a2860b023c18241f7811a07da0fdc08d03f5121603384848907019c241409f8116027a261c0910985120603384808913019c244448780ce121a16cc06505b10b7603282dc85af019416b42db80ca0b6a0c6c0630319061e03181868313018c0c4418b80c6062a0c2c0630309130604884c0898b024426240a181160282470c54709e10ed63ac83b48b271d5c2c945918eae16422c7c7570b1d0c1e0478306898f024426344058ef61012309c7790c25183e3bc860e88131dec20444078ef6101a2c6c7570b1907e604681f88d731d5435c46bb8eaa1aea46dc90511e9233648288cc912f241444b48c1920a230246bc91511ed21de48a8876904b245441247ff922a1ffa3d8c8fd0f6120f647e883c8fcb23f43f248b9921a3e2a3d5c90d0f5521b648688da90af2434436412990ae04a242ac85710a9212642b8848906f215c41b482b90ae20aa403c857100d22de45c88b6914f22e4453489991722262447c8b9111d21f645c887c900b22e440248d191da235a467c8ed119d21ee476887a918723b446147b9923e1ee2464c91f11a122be48f88c8909b2134457489d909a2272442c84d110922b645688e2901f22b4407439791c20e5a455c8e11155226e470889a8f5f243c3d7485b921e216a406c90f10191df648e877c91f3246c3be48f792261df2478c9190ef91ce647d8738905f23e439c47e191ee1ce23dcc8f10e710e5e417839682531f8409440178f72005a3dac7b5002d1ec63d880168f5f1ebc00b47ab8f56005a796c0651e593d1e09380631e8d3de63bc8f789ddf025c7774ee9812e3ba2775c0971dd5137604c84dc817f024c05f40bb812602ea1dec75d0779137e04c84de89c7026427142e580da0b92190c09706410c6e04b831a863b025c18e431f812e0c7a2cfc75b0b3d067e035819e834b01ac0d241a780d6069a05cc093017102de04980b6817b024c05e41a380d6) (ReplayFast.packedGroup 6 0x123401b510180d64402884c57710fd41f631a85f10ade41f2883c6a90d79441687980f1012a1062881c4eb09d238a282ed05d090106d671881b51c31440603785cca1ff14f43cf50fd8232042c71750fb8a36419424350f980b205e287bc367086543d645b88f8a1e7025c1b680f0a1e31bec37950ef8c5e08ea876c121024e386a875c7af0f851f6603187d8a1d3017401b50e78f521e7a872c34f05360c9418250e384ba04cc0d350e184be103c1b68432a1bf103c7755077a0ee08921a0c341021a02ea86ec63b016a08f2787c5d91e1d436e35386baa1b315942ec858ea1af22bc45e4f698d4e3da286ac1610775434e318859ca1a315dc310417d825a08320bbc17d003a05da867c5711e4143362b8859ca197043c2b050c98d72230446a50c791e21ef438f50c5821e02ea861c62b0ae2167a860c2b5077d42f631b84730b4542e61cd8418a15b222445f86b90e6a1632852c5710b45428e1cd83baa13f18b405a8205047542763b885d4a1370e6451250978ee20f9284ac56f0b41424e04381e4a11b23c446886dca10f15bc2cf508587320ef2841c9010ee9363e2fe859c944b1dc40cb83e4943f0c4420c4a198c7e1882507c58f1413223c484877494033c0442149f58c5a134c30f49e38c5e21fa4e9c4cf0c3d272e3b88197137317ec2e7498991621a0a4a9c771032e17d42e7487f840a188243cc8070ef913ee780858e811313ec50f87a9141202440458089108a21ec84684fb0f5228240448847100a421c4a9883f144a1d4c488808d01221de43bd87771402272c50c84d3040a363a044ca0f09f61ea4504887f1202242445b88d310ee22fc4818a25011221e4500866b13ea177c31f8753143e425c50c8683122e426c2a1872f13a63b9449cc45d0d7124860b685a290ff13ec512808910f2280433589f50ec61ea450485df0ee921e6044863f144a1d4c04680910ef23abc308408989f628943d48a09011a02440448a0110f2278c83c85e51146240c43f48798112280443c84fb144a1ea450487831242240443f85d70bd6167c49c816907f22622490c779144a1d4c46b487f8112280443c84fb0ef228943a9877f07e626e43b7887f0e9e24844e584290f4e104c38186eb143243044b0c8c912212486046808f08121cb43ba487f811a023c1c383a1214521e63bc8a250ea6023404885631d5e184a36dc5e50b1e163409f845d047a145413485430d11022627d8a250f5228243c187811242022436d8a1910fe158c3a4874d0aee15c44fa89e30bb21d8c43c89d309a6188c37b86f106de1c444b08801210e254c0ff80f10156156c2884961944a3c042c783f9217121e627d8a1f144a1ea450480910116151c3dd887909e521fe27d8a250ea6287c3d48a090f060244045861f0c42134c4e9854709e621fc43d880711e2421c3bd90bc91b315c430f46db8eee28943a9808d0122023c48888c921821b7438187370812272c84287a70852420a27dc4fb212a28244b08a010c5242b227dc8d9114a20a4045808f143e13ec50c86fd213913ee46c88a511a242545048961140218a432e8091011e1b6c38184fb0f3e1d1430f4961a126236445288d112c2427a849c77911b2229c84a8a090c62278c3ab88f892c3236450f8779114e429484986fd12c1424e46c88a51052022c0479092a183024404786daa17f1cfc3c5427f850e09fc07850bd939608144a950b782de0ef2859c1630b3d1b86370879ea13b2584849c37d065d3c8e1ba871491b3425450490b30122022c04790b71402197479189e309f6188c30f90430ac61cfc3a2857f0f461e7c1ba825f0e06236450c87150db614cc46a869f0d323c042eb858f0c0624e40d081490356254c1158e3a91b3097c1ba90951412248404480910116023c38880f10f161b8c728810f20e21a7a27dca1f09f6274c79189e30eae4254504865d11b242143cf87030dc21bb4512909311ce240438c85430d32175c2fb87750ec627d2849c08f11ae347c3c548d9a12a2824048808b011e286484987030a721b6c38a88d906ea21f43d184f30ede150c4dc8a250d32180c1fa8938a12742143cf44fba12a282432e90930c3e427427d879ea17304fc1dd8988a13b4254504865d2126187c26984cb0e2a0dd43d184fb8e761d7c27d8a24a1274254504865d0e8a1e8c3cf83752126134c2658714a1274254504865d0e8a1e8c3cf83750e06158c79189e30122023c84e8a190e2a1b6c29988d511a21a6478085d70b1a1174849850aa13b1cfc7e54f23a12a282432e875b0ae2187c85c875f0eda1dbc4fa89b9144a3c8c4808877217a13ec4e94f238eea175c2f183ef0b3e24e40b4898889f74254504865d09a6286484e88d512061e2c27d8f230d3142f6048808b09e6150c85dc5fd0d3142e684a8a090cba15c430f875b0f461e7c1ba85390e2a1b843c550b7a12a2824859808d012241e4308861313c618fc2b1856913ea1db42f885cb0d3242d6249859ca167023404886290c62280483c89e2a16320fc3fe50af86221bca851c4091395425684a90a3215b1e2c3ae898907f22892855c911071620fc20450a99eee1dd2853c311082542963c5875111f1428e85289532146287a852c08d0122421c40187fd100e21ec77d90a514021de430987250ef9429631689d32136287a851c08d012218e4317863b13c6))) (q (ReplayFast.packedGroup 6 0x101460f919117ea18cc21982590d3a17e453dc3fb14f510167388cdb1f061c0c3b08753080a18cc5a84c9783de3fc42034b5199da464464b440599b6407c218872d0ea61c9c20e84051ce23e0c38186610f521d848ca80dd0a6614e434f869916a233b42fc91910516325c05a86ff1d85465666d901f0da23c8e7918f829ce30ffc3148cdb0ebe39c42bb866121a23e0c82185390bee46528cbc5390dd2116426f5195a03e3e0c1ba86610f52452c2e7910104fe414285ac6610f5217c434c856f216a172a66dc7610ec6336a8c9c27f22f546463938729097a463e47888d10dad211e42388a70c1d46361fc8bac925f23444524923924624bc0a68926929746344a1814b129546360a4814712e5462e03581a1005603c28c4c901117e1ae28c3c89f0445461604e916aa3071d843ba51818ade45fe3b8874ea2fb1aa435c517b8c6a1a7a8bcc25921e5162639a85890d7945de2698512a2eb02748b9c8f110f613da8b8c7710b95432635490c90dad3d8635488bd11921b5a470cf6111c145be38286ab0dad45b637f80b5068d45ae1138f030b2145a646088e8a2cf18fc343513d8c6644f28b2c7690d563ab2735c6a70eaa3ab271ec099012a18bc3114e399cd638f42748e389cd713ac2768e6aa2c7151c7b75161a1ea1a128afc88b21b145762ac86a2a27b026404986fb2279456e4179159911e16328abc08703c1455631d8510a2a318042cf514f8c5239c28a6c08703c544f62ac85109067230c4195029827e08ea73ac6310be2421a739c6a90d7539c604c80950cba188a72ec4bd0dad362e25e860c9af3179c6b2c5670b1d253604c80950c56257a492c925129a24a40a68930929b05240a38974924b24944a2814b129926fe2b285dd0b1d26ae3548301097a1b724d0c8371121267e049802b00360254814823492bf15c4312421f92be087c73a899f0056037c0cf81a701c210cc4e389571342255c1c689ab1092101c0f78e45140926ae3bd877c9343024c04a87570eb235946c589ed133a08740b48d7892bf087c4cf841f138d25262a188eb91e21ef438c484591a22112112c8eb11e1087e73a899f0056037c0d3821f044a252472e895f03de39144d5495f81be00ac0d3841d0f061d4c07080d5012a1db480f87a30f4216e438183850522257c31b914f1ce610e4738495fa29a1dec4d0841f137e257c1be85471c9139e64788e6f91861ae272fc8d10db1268620f89a09cbb087c3c4809701260d2416491509293107c4a44e5b92c21b62724c8f10f7a1c72722c099012a15dc33586269c831dec20249af85920d22112c99f01be038421983f31cea25248a887530ef600ac0d380d5013223e43be8849135e08941dd8291070e410c20381ef135526be453888f133e087c06f80e108660fcc73a894922a200ac0cf81a70132024c04a813f1e7e07340b489a5135e410c31989ab134207bc2b390791c9239024d7d155135e09d473c4225812602541128e449c9313b42c8421f8056037c0cf821f0bf6069a10fc0df0056069c744821f1355089689e8e5f043a392210fc0df0056069c11290871cea267c070843307e6407c06f80d50522087a722ce5b1cdd087e4a4915503de024c04a8e5d1ce2087c722422581be03842198224a297198434e4225a2961e04112514b8056037c0cf914b02d245428a5c0df0056069c74489ab1e7e04fc3a98e75133e1dec1f98949134a07bc2b388f9100a229c110860f04ea18fc34e89aea28f00ac00d875d0eb605ea112c225228d26ae1f989aaa28f00ac06f81a707e6407c4d742258056037c0cf8f3f034e3a2473a899f012a08940b483f3129226944d581ef0bca09d47384e8981320254743c5770c49089611283f312d5089604c809501be00ac0d38e75003605ec2b786250b3a04fc4cf822507de26aa112c75307de0e2c3bd8093012e25240f78473134223e448b8805106208941da809d056a0d244af4e75933e00ac06f819f034e024c04a914722963a247c58e750f063a1a7c5c0df1f153a2604980950f123a1e11c8f3f047539d604c8f07012e45443ae816107761e2c8a9874b0c7618bc37b83f30132025c04a89a5135e26844d589bd0bca12f47438e89080239d28aac9a50bca26ba8a9c093012a18d41428238a2a30fcc1fc896aa29f45342f2841f1349453620f89aea29700ac06f819f034e3c1c4cf8093012a452c79f823b0f12271c4f68757083e0e343bd8099012e0fb44ce83bf07760b243a589650dee1014515514b8056037c0cf8093012a08d40b09149938e0fb44ce5147812602540e681d1046913ee27d8916a28b222c2c651438ef2235a8a0c7530eea240489fc8bf11ae1cbc35d4e5b9cb6087c720513d8432086c713499f93a20fcc4cf513b9e76061289cc1970ade167489bc4970ba110161808911107e1012157c2af05621d3a89ac74f05621062899c8a111621a12898c08f069e1f727d0c521088a12247d084c6a25f046c2b0512d80ca0a643d5512b8a4a11143618488a2531b0c2435127824e1f62892c4df09ca18b486851238122148c45c512185320b0288fc165077d3a2e2e08453092139f633d86549cf739f4745867f1cf539f633d86811cf9447608683370175446e12f840f0419446608b911784b203c288ac1172227096c078511186c60cd4887c2a30635443612c90f6a217) (q (ReplayFast.packedGroup 6 0x9f407852d9850605e2969c42925a51b6e31d89011212222445b86daa5af0a1496ac3fb14c54b4e3b787a6a5a3164491fc88f11891c9629c836f25a11c8e91f87230e4a1b744978612a47f24448468efb247d4b46190803509c94b3e2fc85caa59b1d243a185caa5970f94964c25d258f04cc1074efd9d1e3bf486c52c587da30fa961c3f316cd4b061f98b6296d70fcc5b552bf8c82458295ec3a125094aee1d09262a573156434c52b78bae172a95acbf509c94ace39a908ca11f423c8b752b183ce1052957c275044d4ab643c8226a557223c2c852a98d4e39e2953c88b0b214a964738718a5471aac84652a1884e0f9294fc35d1f854a76762874ea53715ec3a752998ace41e477e858ca13b15ec0ce909ca52f0fb460a52959062228a855c75921554a4e90681e2a5230fb44e14fd59faa10f27f5c6ab1fd54a3e3b19082a51b42fc31051cf8bb2053413a91cf21b14a2e0bf85b4a5130fe4943c3ed18654a161f68c3ca507176c3ba528187e62d9293fc3f91a1149f658a814d198d49ee3a98757174149e612a80f0a4ef0fe465d527587f233f2846c777211949ce13a90f4a4e3079c937c87924b949b638187a6a11f423c8c1526b83be12bc0ed52698eaa4952518c2771461499e154836b064149961f78a6ca4c70fcc5b4526196d60fcc5ec525f8bbe2a3292ec2750441496e2ad925988ea145292bca6707e6294292ac77724a942ae3bd90aaa4ab1aa484652538ef61ddc5bd52518bca17645d7524f84aa0a42926c5e50bce299a738c1011ce1411602e9044a08309948204fe9859a3fa240fc24b103d3e6e0958f9a9f2704047c9485d88862172925c577139539f628e8e7ca1f7040487d4ed984a23b62211c3590845415613090549f0b0d447c251e18dfa478281cc1172071028e02280a298f3093463c51778c5a45da8c0c75b2301448601f9120a25314a4894450581f6141288cc3672231452e3d4914aa097093c825501d81f64072489c1051225243e290890e921b094c48648fd86b623f247dc06711f5363e3188d8ea47b18bc91e52298c5648a28f5c51923d544c61309130a35718ec8d550b58eda42d2924c37305c944263179108a01b096c80648e381ea238a923c39b082518661308618a09b0984826423380a608ca777c6eb1ddd491627084df0ae2112c2d1487f89c2137c01a845710fe0c7a146c1d10519490e3c487810f3e1e943a2840f0c41490636187aca47f1cd4309523d840a188a91dc78924730814310874d083148de046808f214148d629f836f01e148ce2a38682a46314e43cf522f8ef223c2916c7590ef623c2915c747082548a610291f0a44f1d644b0522586fa0cbe753832ea4470e841f149bf829626fa910c8c10d75487e24b85caa43b17cc2ce521b8bfa15c486952198bf6173203ac0750006003c82e521787f2249a833d06705b1485607f87aca4273cec7c052118e9a0f9a907c39b082948360d28ffb03c9482e08780bca41314e41b786ed0e291eb683387ac94430a7c51052078eda15dc33585caa40b19ac86852038f521e8a900c05902f547fe1c082cea3fb0fec1fc8a529caf118c8834d7b933a285c4ab89d7029a118c6bd4e099cae38340d58e08a3f718c42cf4e07837e381a64ad0db0d761aa464a51f99986118c64c51f7a2d21c6a30cc13b0c3115463408550a3eb034406782d50fda062a8f9c29906ba0b5282dc10920b547c62b88620a3df09840be51ed8bca45028f5c44309d21302774c2a91dd147a61ae83c71231479e0e080fd1f0140c68188432a3cb1bec35884d10de1478e15082e4a3c30c441a24e599c1206cc72c51df811a049c1248f40a3bb17742f085e31975476e8ed89dd0bbe27628edc5e50bb627ba8ecc3891d593e963618fa4a3af18ec11e51d58c6e168a8e9c22b017147462b3858ca39f22244588688a1eb43d434451cd8d1a472e3038676a263186c10748238606208c89851c9878243828e3c251238b16cc0c351c38c5a14428e0c3d111d9028e19580a2a37f0a6416a51bd86023a4a89cc29f12353d2e1ab8f4a9c2f1dc489c4e059c2e13b47025195840a46528cec76f233909ee13d8072a3771d243a185d0a37309d44aa51b790de204a8dac6a70d7146ce1ae8f9ca36318dc84351af80763d228d6c4d30de146ae37f80b50a2946a622284c0a24f092489350eba1d63e02833c015000e419a8d3c0411f0211ac8d2c85b0f85468e83480a0a34315942c64e0b836e382a72bc1c1037606cc72b519f85ba1fb40c6494b8c5e081411b49239296248a8cec06d00d610a41d083eaa33701b4035839907cd3e4e3e388671f2612027e1c1b31f851eb63d682d6a3331d243a682b2a32b0e8420a51918c5e08f27f8c2991f4b0d7c16b4f758c721672738c54d123b2474441485d8a3213a4260846910ba21c2685ca4107f228c2676c0ed01ba3e9266dc44b09b9325e3b787a08c3318647924c798c1207ea60fc249024e06325fac57916a311643a74b0f8c36174a510c35705b92876127818c8cd318b42658668880b1d843b28cdb203e101463c8429186d1cb62fb869922023a72202ccdb203e3e0c1ba86610f521d842028a21143a342c388872d16a22c3a396ccdb203e1d847388ced083a1cb43938753192d2d4631a827f1ee9101673883ff19b6407c7c183750e0619843d487650ea6) (ReplayFast.packedGroup 6 0x3c9e25d8f26a92b0df411254938af2123422d5491a906228a9bdc54726f5523e3ab85470bce4dea724c37d1c9126264c4860ca91b14dc270548b8af21d3aa44c52d09c1521e25d9078a90b245ca41cf0128f1520625d845d0a1551f60f3947ca8f351e42c7547f873651f676f8ed4a8f709dc8b05479827e0eeaa37c2050c5e51baa3bd45d28eb015c11d54738ad219047765471897a45baa25c01f0062512aa37c74d0afe4ef400f944aa8db176494b546b827e08daa34c13f28b9519e2a1863f0d0551962a38e94a8c7052c6bc538b832e0faa42cc7ab10b211aa951c6ab25461ee417e938aa8c33a5460252b3897a13c427a867b06524acc306545f8ace183aa2ec2370476042c05d545b8ace3a7aa2cc7790eee338aa2bc72b2289515617e809b0661514e3359108995f1de43bb8caea8a31d943b08c00a89f3b6c2e5544d874e104aa20c415082e51041d39426a89705e4a0f544999ce159c65d5257a806495a77ac0df1de9511e29894458996142a786cf0d0b19510e2b29144a8830254011941aa87f502c209543d804e0acc18980f0a84f509ca09543b80d601a40f05439812a00b49de543782323c72547ca8d1ef22a3aa1ac6390bae16940b19423178a2ebc2f08a66a8671aac38286d8a8631de43bb8bb6a85f1d943b18b5ea85b299c1f88b6ca8570e6ca14c16f0775509e073831ca84b0fec52e5423a84229742f18ba4a84317ac2ef8a58a83f500420a8259046d507687181daa837105420b80972815506652785e1168d505e04a8097082d50562b7930e933f035406f8293133d504ea058037282308049de540fa7be08049ef83eb03fa0682a06c0dd0ced502e1d383a9006d502604a80930475501e1d0936b88521dbc9b55405852608e297acedb09c24bd42ea540387f20fb41fb8a7ca80308dc11d810b05254ffe3bc877719e14ff66108c1517ee30f43208eb2a7f71de43bb8c1ca60b4c1428953f986c60c729dfc36f0f410fae1d084290ede4efc1f553f781de19da9fac3a125a610a43b793f388263bbc3a753f192223bec74f521d8ade18e490e53ef8ade48729f6c64113123a3a9f5c63902c618042d253e987f24d1a77ac0eb04ce3bd29f3c1e70c254f961d0936aa0531d6448b88f1106220a41da8331013640a29f1c269046d4f860f393df874210a420a53dd874210a420953978ef24e5a9edc7030e3513ce2a3809d09e54f662a390c6a7af0df438d53d585d6488a9e9c229041d4f4602980b6a79f067c2ea53cd8ef242a29e5c5d721854f26400880710621df49e3c73307694f161fb8aaaa6d74dac20953c380a6043405b4a5187e60fec52853c187f629829dfcee908254ef620c841506da0c729ddc3a1230142a63a990a8a7731d2c20953b1906223041da93b10d794ede04e9080a76b0ecc19953b387da2cba9d8c45d027e168a9d7c5d70b3d4eb6315857100ba01642d153ab87f22e729d4c2bd168145668ac88c4a74f159c9d2c56519953c7631d8f1ca747118c94c53a18eae235a9cfd2c117894e7615e8ecea737118c8a24bc987f22f229ccc2690d354e5e2b39144a72b118c8565365a6ca22342c6539387623ab29c8c09d044d4e3e2f28c22a71b042c05b538b870e1062921c3f3164548ee46090da90ff1e2491d887f0a72490a9c4c2fd20fd1cde4788917118620c41da87370d754cf699e88c4a70f082421686210e8a1e8a9c2c3f915d54e0e1c487690f714e063b08b66a6ff17945df537d8a8643d29bdc27721e94cc63ab933118154de62bb9170a6ef18743a7537581d60a2a8a2c757228926fe3ab89bf11f14a36102928ca5b302ac11c92d904754dce2bb93718ee2065c2e7536f8136089a4dfc88f137d4db630192d4a6d73ba4911536984ea09b452e5367814e496a9b2c8c322f94d8e02a80bea4ab118c3ab88f9122e495443e88c109ea0ca472b52398c5e48e25a8c45716a14d860f38620a6bf176c2f28ccca6bb0af498b535b87e62c5a9acc6a90eee39e29abc4630d714d5623186a90eee1d5c73c53538a7203c29a8cea7066149de93b8b96a69f015405c534da5be4d2e9938ba0a5bf0fe496f534990660ed2992c3f926494d1e1f68c2aa68b14b434c5343900e215413a84190826079c20e9081087a026c1bc8346a6830fe45e0533f883a0de421e533d911e164a22cc4590d694cee1fc9262a6730fb45fb53378afe082c3104835906a20dc447877d0e62164299ac4290ede1e8a999c88b0b254cc62b284faa65f33d42ec8cd8a65b114429a84dea6571d3420a532987da0fe4603532787da301a992c3ed15d54c8e1f68c20a45748ac3d153218c060a2a98fc5691d594c762ed8afe999f176c667531b8826097c1075319856a4c5e3bb86a9262b3b3435d518f8eee1aa48c753139e064362988cc7d162607bc678530f8eda1d3a986c27504da2ab2985c4b323554c261f98c26a60f2304883530589ca14b428a530387ee2af2980c15710c928fe13a8a3ea5ff224c34252fd8c6e11e449048d591aa23048be52fb8ea61d545e652f9a07e1a7297bc7530eb2266277fceff08114bd6076819ea5e700c4019832101de13924c4c8a113114bc6019802102f14bbe468907ea5db00c479252eb8aca236a974c3f715814b9e2bc8036a5cb164c2c683b30b114b8e0cb9218a5c32e8496fc3f316b94b761f98b60a5b7)))) (q (q (ReplayFast.packedGroup 6 0x514c20e946b258a2f62a35d3ff266251ac942d28517ad51ae2b3875506fa528446b9255111e229c427843d04d24ce431d945b0b1e04fc863944b846e19fca25545b84d2528445385670cfa1a04a2f860d1c92079c36a94e104714ce699c8b90a6634c8c5dd5277a66249daa25c1e728bd50f62b39482a66317941cd94790e4e4e248f652778736514c93b920f248e50f45ab876d05fa079c5a4856716aa4cc4473875d289641d43d0863f0ce61e043c1945f256a228c460917d1ce6117423182b516720ef41168512a8972d543548b4905fa079c3ae870329820dbca5f88d50e320c7425e845d0a860a8c59c83bd0c7608b4286543da4ee491c17e920f03ce514c9ff943d1a22514c3aa94a11222229c46494db0e0641d431f945f19e550f6a2993ff248e0bf43aa88f11052537a93bd2770736526c93b842907e22cba9fec6730f3d49de214945327fe0e6c3aa927711ae23c44278829187e526413b90d514f949de1cd875529e249da9f1c75511ae244498b88e711921c6c19294daa4ef0fc4a4e4caf87ea32bc93b93e30eda4f9496f53e388524b7a46ac8d529b549de65783f50eda4b6493b53319142234c30794db264f18fc9364823869e208a93bc39b07e60fec86a8a6c995f0fd4a298caf168249dc5d082bd0eaa23c441483ed180e4f7417e8e8d198d49de3b6927725b310a49f25277980e0e6c86a94fa9caf1d545a08cc52942229c1cd82b51dbe079c74f8613190a18eca378cc687eb0fd472b927725b20fe4a0383f51cae49dc96092d999fa334c5e292d9280e30aa96cc5650d521ddc3aa94ec9caf395c1fc83f5264e395ca03942f25b250c4975c5e521514b661fc820527be17949318777040a4f7ca1790a89caf4c9c1fa8e5725b24bac2ec83ed280e3052975d2d9280e1d549ff88f9111e4c8c2b3858f027e0fb49ff8c1529864ff432081e70c764f8c8b052d9a7fe1d545908baf177649445eb94a10c82495444788a722c2517c5c890d904d2079c31d946a9caf4c9c1fa820527be50f494283f5264e50f410293df28da0fd4993943d040a4f7c3aa87770d52245c4608e57057a2d1c9758b2e9caf1ddc10293df0c5e4c9c1fa8e5707da2fdc4e389c325b24cc43a694d30c4950f610293df0eaa2db45d7925117ae1dac2b287770d5245147568463070e4b645c8532787ea4c9ca0392dea6f70fe458c5331840a4f7ca2594c8a5b3081431784cb2872504476f8419082a4ef4774842d003e0ac496c943ca64f1d546548cc517421ddc99381e7040a53746585327a7be4c9a60bc7751d5639ca1fac39b21aa0e6ca5183f526f64cc4a078a9d28b21d5460b856729092a762f485db1539305e1f98c16a663528c1fa945907361d545a58cff11ae23c4427882929324354a07933115694dee1fa839b21aa32ec1fd8a90951f0fec53843f587364354a51949107361d54a07937b07ea17941f983fb14d629c494c8a7887eb32bca3f81e7151e0fd4a7e537b8eaa4ffc9bd947f03ce530c1f88a8b1582516c555537b9952331c54d8c8523ba4deaa48c39b21aa53dca51839b281e51fc0f394ff0bca0fcca4854ff83ce18ec3aa94ff298552461fd8a71292229baa61cc3d182a530c61054ffa7fe0fc41dc83bb15862b045538aab149e0ad409f946f1df953de1cd90d529ed53f65fd8bf92986300a547ceaf151d53dea0794f729f70fcc1f88a9aa9f317942f38a7ca9ef301ca7ac3fb14d95356102920f07361d7489a879b13c520be3b58389105d532e31c82050ae2532c31292fd29a949563bb92548ca3034c4558650a9e71ddc3aa946f231d53c69c49316a82300c4a0854efa6320ee2998c3f1038a06e49988bfca9db236c48b54eb8162475aa74c45d26c9534e3178205099e534ca0554e7912a16d2814c2bd071240a246dc3890ed6236a975c3890ed64baa92ac4bd24a944ce2f091331d1d53962a390f4a9c7079c30748ef856a0ee2412c8e7104a23baa37c4bb06fa1d543be882b0666026c74688f11186441c36a845d28de3922a70c09b24492096412885529330df421e949929bf4e2474654dd9d5e3de2a6dc6a90db15366a6b8e72a26b44d49de54d79056231aa6ac4cf2815534e0af80b10475529e97e8471281533a63bc877719d151be2a1850c9cbf23c43548e5ea8970eb43ac863b040a51bca2589e3075218fca53826922c15346757945ea987530c7bc54cf8916116aa66c47327d5532e31d84cb28724ef420c8415003e009c018836d055e10b4078857125b1132e33784cb0c45532631d944b0752529c134874d13c618fca64875722c1532652b83f116b9512ea2593bca98f19cc24785cca98b14dc33b54c3914e5282a60c53916a213927cbc5531f2d52fe83c94bd925e1b5aa5dc0350b0152e6757860ea96f164491f917ca96b079c7bc495f8c7208144af44f1897a13c29c4c2b51da94a6625e846323a24a6444681e711a24e2420c544388c6510aa59c3890ad252c63b58eaca9574ef420c8031295552be77d88bca95b40b424854ab806a160415754a98eaa4c5aa53c2370472014c0bc54a58ed616d2a51c20528fd52863bb88f890a71ef442954798eae23e444790a90e5651e2a4fc3f3135952462b394911ef151f6897811b01de0e12a2dc39b12223beca3e945aa93b4354560549ba1aa293aa4cc41d05fa491aa4bc579261d) (q (ReplayFast.packedGroup 6 0x159c2b48ca8a503132c9408bbaa57b3c5ca0752bba7fe33c46798b4919de4ac638293e2a503132c3aa8cf11962332ca508565111e163c09f9319077900a60fe87a90e8a1604014844f08ae40a4912c42b277e104a814c7a90c6a21fc286822b015645ec528c66501e121fe2ae855501e1132e1e587a9287218d4102865d082a4ef49c3923d251a10ac013887f1de2132c07843cb94a20f2c9128cf49d3f1d34a534ccd8c72167a5e4caad0bc63332497c92f1d3d0f2e52883cb1a0e40a45e44caf8bbe17ac54f43eb8bbe32821e5c3eb14a20f2c1d0839b16c90fae1f583f907951b4e0f392d887d74dac1e58a5126824a021e5ca5120522f341e583a1250d0f2e52890290da633ac5e683cb195e336478383eb280532be3bb875912223bec7bc8caf25611b4e52886d3179940a61cd934094a3294481483a127d240a41d0839b273e294695d83f92576294495e9028a2a3058c8a852bb94a240a41cd92bb17ad4b0e43a84c2a48b0af49a491069ddb523497a4a51a48a3bb481483a107963c1ca018f0707420e6c52852459dda0fe4776902907420e6c9ad83cb248a3bb481483a107364954a0992c2a48b40a41d0874d040a18bc1e589e30c4a19bc9228163280640a41d0839b07961d3410289e30cde18bc312924502c63bb4a1794231dda4ec63bb90a88c231b5c49786109ddb0f2c7768f0720520e84a01902907963bb478383a1073650b2776ceed20520e849d98eed079618e4354877720520e1c3a68755057a4ec448b52458c72168c11d84ff24893bb61e586390eee40a41d0839b0e8e1d043a68755133a26647768bbb24520814312863f0cde532c26f92450896058ca1a947b14cd4b663bb93f0a0534b6481452b387ee2ad2814d0292566501c9a352d987f24ace1e590292852501c9cf513588e2168a814d2d920524d049fa85df0bd61794959913507962eac7838a62a5672c6c58c8f07148544d6354902927ea17ac2eb91350ef24d043aa83cb0c72504c783856f0b3a5284800845d10fa229c48b92b314a9504e35485df0ef21d54a109435299a1174a508917170621f445392b391824acc35e53f5a7ea0f2c814934107d63c1c52853f5a80e44d48149341258750bc9e643eba33a46042b78f070c721d6c3b8943927ba0fac96193f5056216e40b6859d089e504aa1ec5df0bca2cea96cc3f9205144d6a0383cb20524d0489a9254a05340a496c83cb20523c1c9a093c5a80650b2814d407278a4d04776943d03ce40a2a1ec6070eaa0fb4a615029a6824f147768779079618e43aa841905fa40a435494a9057a2cbca598b46a0532d548148c3c9ddb0f2c3aa8bd716da2ebca5086410ad222647598eed1722533453353c5a80e4d049e283cb226a4c8a9e2c3cb226a2eea96cc77125b144d61029134a7174f145dd5135882a1d6c2b892290f3644d29a0d42907954c9e77d8610a61317cc84352c38c720faca07856f210e16e49fa4f1f858e0b3401b4a8f87e62a3a671c22907750fd63b88f1e87970f2c67183f5244b4894960c3f9177948961cd90d507f62ab2671c3f50796338c912940716cb0fcc1fc8b64a44b48941f99407185d48962f294070ea61ddc48b83f307364894a1e8c18a44b0e6ca6a8563290533ee1fc8b9899c70fcca038bfe87eb0f2c65f83f5179a341c3bb8cf50eae23e444788a70da633aca318abd250e4e2c9ef94b519b132be21492868da708149ef928687eb2d3c683877719ea1d5ca5088d711e2223c453884f10520fd46758567195e33643b68ce3241e491c0f382fd20f2517c99386d31a12526433f8e4899c70e6c2148c3307e2435455e4caf873643647bc813f03ce3b7c1de43f587360814a298edf19b20ef409f90d887970f2c6718caf25860fd4a2994590eda33ec9a086a90eaa0fe45d8856728d64b0267dc3cb2586338c2148ce587f24b02671c3cb07ea1db46718ce525b22c9a672c3f32585338e65792c307ea514c1e594590eda1d54984920f03ce3394671856711f2235c45388e70c1e18fc3d3870327ae33ea672c6a9248e0bf43aa82171ece33942b3945a9ecf49a435487551222232436c852511ae239c1be9449244a4d6438f82bf01f614142318f670a994c262149309073651be3aa94eea893536474652c387ea514c1e594590eda339ca2492c319fa1aa43aa945b178a1aa43aa934728d74f7ca2593dca8b7483c923944b83ce0bf4993d4a11222229c464860f264e1b62961c3cb08524b0c96ed34717894b0e1e5842918560e6c1f890d5156949de1fc935a879732bc1e583f524ee4b741fc94530eda50c49f285e50eaa4b0a96eccaf07960fd493b9453085249541fc85e50eaa1de4961c8d71202460c961525587f24b721e5c3f5195e49dca29875527fe0f2c5908b49122e3c04a318a4f27164eca1e5d46b07ea514c9ff8caf24ee1d54a3c89171e0249541e5935d17b149565eb946307da2b049c58c3c87971d54a2993ff11e220a42b3876d24aa0f2c15e8e8d05fa4f7499c863b28dd0f2e92a86a906fa1d542b38b9107960f0c9f28b6c879718ec3aa88f9114e245c78088d711ce159c134945b0b1e04fca258e948787235c427843d07860f2c756546f8eaa23e445394f328de1c0c306863f20e951e6a2992770eda4f94998546b87ea32bc93b842928d651b69d98b20a8d70fd465792770852) (ReplayFast.packedGroup 6 0x1324764402780520c4c2eb83cb0996009c2eb83cb0c6a1404330901f22964404216842b050a4d2c514c02b268114063d4863514521402283c5070bb617a452445079676178c52345018a0e140243fcca50bc62a5a280c5010aab0fe45c945078bd2495a280c5e307f2295a013c5d707361b4c1e587a90c6a156434c86a30cca0a1c67180268997433ca0143138a0200a42eb83cb0c6a132c4b189650a0e0c4c74f874d0b39141e4b289630f52175c31a85071fa619847c1914b205e4dac299827e8a0f18d451488248997140401492850bae2c741e587a9248a15742aa905f09963f4c330901f0da64dac88244cb8796175c58e92450f5218d4265874d070e1d04951939f0f164cc415e850725ea4f14142869d047208f431f81e7027e183c94a83b489970f2c2eb8b1d0eee491482f85550aba1ea4a1c84cb0da6009c43f933103ce4dac97a863f1dea183a922c3cb0f52175c31a93ab0d453bd63aa8eae804f10549de802708312c761e5863506261d341c3859f0b3a417c09f845d1d3e28ac922899c86274d74189450187961564a1580290bae18d43d4902f0d4609a414288250a02331466f85dd158120965a08b470bba293a280d42b005214046038c150bba29f2280c39b0996140497a86a90eee1d5458e8cc706fa209438d870519852c7677a85dd163a2b0a77acce1163b0df41e145019962332c2ee8aaa805300a41e586350a023bd43a683a126f6167c0b18b1ca81f174480b85caa2bb438c11b4ef580521d6c1e5863522ba4dec01483cb1dea500e31a84730ab23c842d285730f5218d4351869904623b242864b1d963a4fd61fd92568dbb0bf436e53bf840a189277ac3cb040a48a420a93bd08323bc477a865b004f009c87953ab850a4f129bdc0290bfa0f2a36ec4bb0db94d965a982bd17a54b8614286a28a034b841e5863500521d6c3d4878b0e024d94189874d0b3e167497e84710a02510411486a286270f2c3d4863528721b4c209895906260dbc3d087450b3a4bf4238942692b325649a55365879618d4014875b0f521e2c38092e1163a10a49ae874d0b3e058c9e2535d885a10ac21483cb2872417c9a5c7a90c6a21fc991c6990d46199413f52e1879618d401490b5163a17fca0793c4a533116ca054f67857a2e425b5c6a90dad2c76a15802892b3009c18e4029805225641cd83a126762c744ac83a1073600a41fc935b0796085c7b38b6a963b00a44ac839b07424b7a4dfc463272d256e1fc8b6892b326fc014895907f2501c5b54959899626fc01492e112b20fcc1fc940716d12566a1c83cb07f2085c7b386a90eee1d541ff895912b62c742b3936508ce118494c8b1b0ec61dd460b8901111223cc2c7829d024a1ed41f983969ecf1ddc3aa86791ece4f8c9ae90a905fa1c0c9ee8f83285d4b869d5937b06fa0fe41e587a92646198499a92e0a6472e4c3b18775120e1ef438d870517354af61fc8b9e937f26fc014517b9e3e0ee24dfd46f137e0fcc1fd90d514f126fe1e58429203e4af2014c0290e820f2c31a89bf22bb1c047e851098bee45724dfc3cb277e44249ff83a107361d043aa863526964fd49918567272e23e422e888f114e163c09f89bf046e475c0f3860f20f218fc25d917b0f021564285517b8c6a1e2c283917a9fa70e841cd83a90e8e1d3431a86611f06407c215842d081a3bc47e985f9050a452a7e9c6352682067c2ea905f1fa54fd69ff8bd717b22c849f193f18e063e0a9dfc3a107360e1c3a683cb0f524a8c9cf86351452500a9cfd3ff0eaa2eec5eb8baf16da4bd435494b0a683006c0bc9408a54719744f1502f8f5240ba884c659221100a69518028a6332d5c15e8bd8a54b22fc95252bb87ee2e82951d43907964a6631a87a90cc21b4c9b5872ca0bf4a444cc4ef583fa3bd2814d4d70665395e79b90da8da710b40fe8414805300a426586d325764bd426593ff0ede1d7c3aa8e5720524a64a50888f0b1e04fc1dd9338a053321466184bd25b224440f392a28da7417c01492f50ef21d5472b86a90da60eb448b902925324ce49ef93dd0852512a814d2f50ef232a464288db25b24f846034e57998a4e6c64d46d3a0be00a426583cb0f521d5431a86d325322e443ae87010f151b4e97a8ba1190a1d7436994aa8053132c72b802925764bd426593ff0ede1d7c3aa902916aa2cbc35491d8a0531d5426593ff12223bec95d876f07961ea4a1c82bd2632079c0fe860f0c2618fc25d934108ba4dac9489028a6d710ac209836f0f494d063aa88f1118645148838cc4a6331dbc1e587a9287210549de842b085a1e6c013887f22f626fe14294028053395c1e587a90c6a417c3bc802916822d1c4df8a4f14530a14198c5591f7100a63bc875512223bec478882911864bd426583cb0f525044a1c82bd0662079c0fe860f0c2618fc25d93350f461e7c215870300521e14514929110fd28a631a917b04561442014c1fd0c6a00a43a786a50d7a11748148a2929e628b2198c4cb07961ea4a1c8415277a106477894ab085610b401382fd21e61e1443f83310cca026c3cf85391d854a063aa82bd2629417e72b84cb0eaa0f2c9ff8cf119622d2466594a111e226fc15e8565111e20a4555858f26460a1409f93dd28aa417a72bd2810ef2395c5eb8b2117a64ac45ec4e57a5ea0ee41dd813f0ef21d5427d8e56a5eb))) (q (ReplayFast.packedGroup 6 0x177c8ce896d252201b403583e7070e1d341f0841d00d2282486c813f03b6224c49987630bbe4efc0f384070f76210a9dfc93304d20a543428641277e18bc4bd53bf8c7e19049df550180d601a40f190b3052953fea7f892707f62662a7fc3f707f224faa7ec0ff00ed53ee3e38f80a9ef079ca7054f187f227ea844c7470e8a081484489e2a52353c44cc876f252153ce037806b134e486449554f187f20fcc3b78966a9df14a414c891ea16718e485954ed83de3de28a8c63922a153861c58406a9bf180486154d38da21c529dfc62112f5282e0bd81e093df0ad486d49ad8eda01bc035857729a524ce49989ef141626b43b8919b277d534e33585d4a9971d2c3a183e6a97f1dec1c587b8a93f01b403583991fef1dbc1f34a0b87e6282a755c03f225a3fda4c0c3870f7124ce50589811265277686d8eab230526065058981297e282c4ee81d72996527a4eed4bf0bae282c3b1806b00d2076c09f816913ba15942c7888f12121dd450554cb80d601a40ed8f17052952fe50594bf12670fec49954bf80d601a40f181e1277e058414a53bf941626061fc8980a5f71594507528f8b6623d2906d4db056a0bf41a251dba15e0c449dc50af8dfa42ba8ecc5a723b627a42ec8a0a9f27146c7c944238496108a7c2c3cd1f092c7605a8b1c8e4b18bc9df40f98dda1c92051c0f9014545de37d9176949318bc52450cd8c5643328b2c75925f542d631890b4a27f1d648ec51278eee4592305c7790c153d360318f4c8a1f0da41c2427b81fa09ea286c50f0f12143282ec3c723e5247e361891f1f4923d60d68f931dae23d4009800520b93f3e04691269cff1d5446b4a798eaa44fa4dec7a90c5252fa4ddc26d1e051a2ea69868a910f0b241dc468b94f230f41fc89bb16d2180c443853314f21a2c4de80871cfe078c3b6920d01d61c5273fc0870abe078c0f28fcf02aa407c9018667034d26ee7c18a790d161ea430180872526078c33382630f49221e53c868b0f523ee453c888716d20fe461e48879cfe3e0c6088629183a15a431a8ae70c62300c947868b137a26ec35086030c7e199c3329293010603c4a6581df027e05542c7820f110e3beca70860ea997072ca59c1a7073e0eea947ce7f1f061a2c3d485d70d4618c4a598c3c9cff30f4a65901f18221a2c3d486030d461a6c31486310c6a18cc31f8c1d180652cc5738bf30ad24a3c44488a123a2163c307860d043213a473f54cb8d161e74350468b8d1630f24adc1191ee11a2ea6594df240609643d4879f06ea10cc34589bd13760fec53c828901e214cc34c81d72146256aa6fcc3d0ea61984608865d183a15a43328667137a26ec1fd83f914f22da4142828915ce03c4a6f81e729c307bc5f2842b241d537e60e93fb0c7e52e2a6ec1ef17c953661fd8a78a9af17fc8fd54cb8e8a1d7c3b68c3d186a532c48088bf0e8e0fe45b483b9056a436c61754cb87f61dd453c85d729660fe48fd816916d153261be843c8d1718c460187570c524fec34582692992532c20e8259086630ec3be8855087a0df45968c3d07f22da4a6ac2c91da9532e345862927f618c4a658c02a9a70fec61e54c98f52532c1ba8f8329921e7aa65d01f24065326608875f187a530e2ed90a89e07159c0a4858f1e063c6aa60c369222952fe32e869ea96b09d434254b39806176c60854b1810e065c2fd81e09d0302540498e80a957024c04c8512a94f025404c8624a9474d0494d54a1831e0f9aa4ec19726e21d3484b549b8e8a1d1c09e5455a81600dc0a982010af65152a48c94107ee2672494c3fb07f224a2084c1090175523610f81e2a78b4fd49e2541da83a08d2a45c7710ba152163a5874307c951fe17082b2a8f7159c2c853aba8164eaaa3cc19503c551be2b885751e49267e31c940902c6267a9d5c6391d2e4eac01b546b826208eaa31c2551e49517e02d8178a8b7096411a5459806e0804a0d5455832204f2a25c7712915501611e823902b25012a16c3010659501604a8036a5db025404b84189d0b057c02f4e83a5da0c6a740c0d501be501272ac0992859394e13384149c9f393c7428e5506523a0a727ce4f064a0cac7294e4f9c9e0c9c7404a49840629228bfc57722fd51061b183690de539661b1831a8a0b09740d04047808e14120ddc2a3063d06ae72c81bb03563832a1cc25d0266067aa1ac25f1e4950b62258036824304840c3537ba6f62c82a14c45709b9509e3a683baa8430f9c1f1826303414a663a6874b253149ee3ac927aa82716cc8935411899e142a9d2d2f5274a32c2a01c1ff0c414eae951815b040204f411b81d1283d4e7e1f381370e9d4dee5bf830117ad4a6e3b8929aa6d7056401b535d873a0e7c01b534187464d02281c0570a054d2e13281e2954715dc5515341874a00da96dc7710af60e943a752a38c723a5c01b815b0b3d4a5611e823b04fa3c92942c0b522a949161f68be6a203065c1f0506b82c20efa82fc74d07c53f4e142869a9deb319c7498c2080eb019c03a4e9fa9f6301a097c12f02621d3a671c0dd01da0a4a59dc28325b52c7631d904e954718bc30f4a97853e207a524c57f0c41132618893dc805315f426f40278052175c264802690ff21fc2ed85e9154525662f18a9886270c4c7614501998e2b0c2ee8ce089930e84a1c83cb0f524f742148c970da60dbc4ac4313a0d6) (q (ReplayFast.packedGroup 6 0x345410e81f89b031d745e6814d161934ee8ec843f0896120428d8df69a47007c02e8cdb85ca0bea16fc7c110c247643e187e3027e1d6c14880f1042e0b7c5468df70a36120421f801308f63fe402e8db6951b1e1c3ad844b19b611ec30d947485bf1e1c39d87410efe11d42368037052e0b7c54684ff0476186c9128214951b0d3443091d91e8a370c89482d51bf20f1c1ba8de292ef253c09f84930bae021cabf494f827e124ca5885d702421cec3ad875d0e7e172c9a6875d0b16253c2f28ce4929f1d74a8192870aaa1d449544555892e348a249c1210eba124c4a785550b1617949288cd914a225dc46186b90d4e33724bbc7870efe1d443c2922d11e231743bc928d199515563ad875d0aa9253e3ad875d0aaa048424989770e761d043bf87510eba162c2f292510f7633645288cdd0d4e1ae4461922d11e231743bc9225199619bc59d44938eba334c1fc8ba48243124c1428121129e29463ae95968243175c09086910f0e40ba4a8c14d028a053c03c8d451a5e35041d991d9201234d46a38d3b05464b7a4a7c75d07e60fe45af842f2b3504862eb87870efe1a6425487870bae1dfc34c8559092603bc142808703521cec39f894f0b16350c6f7849d007a172c6f480790a4e1f0443087e723b212040908deb087e360426e862120a2438c212959a929f1e1c2eb877f0d321cec3ad875d0e7e12742e585548927175c142894f05021e1c3bf849314a21a6424e895094a30a045468087027e1a4425c853b01e200bcabf84908927175c142894f05022a34249895114a2199483845558aaa32a24a8c94f0f0e1cec3bf875b0eba1cfc34c85cb1d3a25e44a8814d13b529465468281050a253c348957d14a1253eac0894eaafb00bcabe44938f0e1dfc037849308921a6429d90712afa03c2331c6630d39566e39d87411ee556661fc8978ab2f2ebc3ad8ca92b2b05345805593829a2c2aac8c73b0e7e096c12b85ce8cbf197c396558fab021e1c3bf869d0d46198c74e558d8eb61d745d08a9b028e2bf2ac5cafd02962b6a492c13f0f0e1d6c3ae9409124956262f285e91565561e0cf958580620b92943c75d250e2f32ac1c73b0e7e06542e7825b03b955ee3a0957aab031cec39f806b00de1742abfc5c503c155f63c3875b0f0a006c04c851108f555ee976821e953f17a454f4a8d8f0e1dfc2af8a3785121a8a4ecc75b0eba296451b814d151925de3ad89ff0bca276a4a7c75b0eba27644a7814d12ed184625e8610aaf317cc2e7504d882241349f9550b8e0a542c8b7557787060d2a906c379241940d63ad9034a8930c04a24557588ae185c2725573825e00daab8c75b07c60f9c131939f23020682ab7c5431d2955b683791ef0c3d55ae8569082aad30b341dc5567861a1062ab2c053017d528ea518036a98314fca60556389a648f2ab0c76d0cea1e8a729c2611ca5557e2bb9428aabb1e2411c53018ae20e841059300aab715bc3b881970ba155663ad862b0f153b8e3b186411dc5555e3148635041d54263c48346821318e4a84404d809a04224a9c56f12a5555673a86310be2016c2ce4d8b8ad2362a9bbd3770831554e09681310c41554631c85a2aa9f025c1b7895aaa9b1e1c11b554b94820fcc519554999ba2afc2ee8cc2a0bf1d1482f55478a524902aa2c0f500ed550e38a853f0f4555061b78320aa7f18dc2d2553d8d32046434e553b8a520a64220891e9c1b285c4b282bd133907160d781c1038a3832a9cc2af063554de12f840f207554d61578eeaaa6717f48fd5531826e069a203c38d080d086e130820c808b086c02280a0960f2c1c13b8a3ca5334a64209433f867e0cdc1595401a802095c11b450582661412a97c53508a21242a96d073090654ae007801512351c3e295870eaa531c648f58b6aaa4f134c83755258c52197431055238256068a9a2c65b268a187a5adc3f307f22d6aa90c19703c5547e0b483beaa3b19043424fbb80ba3eec167551b8a32153aa8cc05d059d545e9ae803702aa0eeaa8ac75522821ca43939314aa2705a430085a0aa2305bc78a550f856a409a525c53709b9291e3a687470b9d20964128a4b0bca291aa86cb411696179c52748258bd617a459f45078a0e2092a85c4e90e31542674b859caa0f136c30f55058af617427e9c6031fa5483635488c311a2483435d47fd871a420420f87fd107e101aa27cec9289d4b7e02e8e54a19713f48654aa38cd62a8a72fc7551cbd48561a892149e1b495496f8ce50ace1794786550398720fb45e95501a0c214bc2e554ff862e0c241e54f5584aa025408c8f54a9e309541064faf820e3eba3dac44300961ed27c4c0611f114efe1e68f2c824309442d68120a6c3149c7fe52918b5e3ff27d9c11500d2099c7d951f1812e0dac07851d98a421114240519d826644c27f6c2511fd9457e220858b08d125ce087852d09fa02e401084dc9087151c78547bba2be1eeca78897329fe4a44036806b07da210c4e1515f87f21eea421c3e70e9a210a504c62b23e125ce3dd94ff252224cc8ec806d00d60fe41f689e9138646741f083e7139e10743a6877b12e61dec3ac806b00d204fc0a681db12aa09a48b0877d0c7e19044248a0329c218bc9b049738eb2457a3ddc7bb12ce0fcc4cc47bba52201b403583e70e9a53fc3dd897310871804a8047bb92ee24cca7f89990ec6) (ReplayFast.packedGroup 6 0x14a4244554d8a3e040438b901900f5546e0b1817c98c7167c859817c94731ddc6314a35946a28e42f28a40aa1b0ee478a805902e92ade1fd8ab694ab29541fb83fb172145362b795789ccb17a42f58cb29c2317ec8a645bd8b7a170c1564e0b9c1638440d98e649c17071c70554f98d4e1b326a0cd3d08723502a71c8252a1952f62e4874ea80b4d0484b54038ee2173a963c62f2805318e3bc877b18c5398e31d850a94ab2a2c1fc8a5489db4b1c73184ed1c5d4b1e27784e91c5946961a98f88923b040448e91a48f7f1efc2da528da3f23412943c2430b5e062a2a8c51b0aa14996029817aa4af1cec3bf879ea477016c0bd51a589d2546a8d1ced70f8e01e26c3c5af0b56361a8cec209241d463e009848095af106412f8412947b0a0434e414b947a2be40a58ad6a2bf098430a8210a1df1d3c20586f6a1730ad48f0502589a61bd2806c13904193fe613a8f1a9f530fe44c5497187f225c279bc3f912e93c360b78639281139460b094089c7f0e3420f8e4092bb0fe44ae49f187f226124efc093012a43ba4edc9db0bb617944f849db93b6177c4ef40df81be03541484df98a8e1a226fbc5650bb6163a6f9c8f91be320141104deb8ace05242c749cd860227324d7c093012e26ba4e6c0990126025c04a809d1ca238fc25e81ef139924ee49d85e913c9370e49b85e913c1272631a8fd082f31de43bd89c8804725340118093005e00ac00d802d02f136de4a08a0d129a27b42f380df00460354049802f0056006c016829304ee370c0bcc1751b6e05e26e1c093012a08d4730814912ad36de31794049b6b28343bc894101be0354049809505263a0411a8639027e27b43ab888b1af1364604980971f1d363625e94bd0c19360604980970f020d226b7c755231d352637f8eb49a8f20fc7494d3ba1b234be4448d23916252d268cc5690c1d2a3604b8095200d297e04b8095217129462bb862693b300d401983aa92ef0b24835495182ae06442fa81e0843700cc2be906f0436187a4a7c33706ce106412f80f0924b248c186943e924700dc105941a923f0c448f088638692043405c47f385920d123f2c66b1fb51f8e3a982248fa717ec84947cd832a26e232fcf7b11c5161e21a8d4085b30b645d0455585a21b2227fc3fb07f2297a249c4cd0de10b662318b90837f186c75f4123820203fc6ea409f85320b62024c703215d0006091813f00022494024858b0b0e06fc0a583f9037e175c3c3873b0e821dfc55e893f154e027c55f86a70d7222f44618efb245a2a2427f9591092618fc912866b0ce641c455594e30475124e55e86a70d7222f42eb873b0efe1d4439f85cb0aaa4e0c24944ff9df62af4353877f0ea255344a581e715561de430793830c7e124e99a94f8813f175c553893f013e2ad20dfc5d70eba49340df8999175e027c5e241bf8eba49342eb85e9124e296404f8a5c824700043ad875d037e048a16fc3b3045748ec48b41bf80021d6c0df83f915350486ac79591050e054204fc787203e3e0c817914b06ea56444ad4049837e027c00080490eb61d7449189250bae1e1c0908a57249a297480f902f043b10c42178e9c82430004090814d07f25632090c75d1a15027e0008121013d07e679b86b8824304843ae925682a31e1c3bf865f01e104863ae85e90296052456d409f80021d6c3ae8121013e048e0df8a5682431d6c0df8a34813f0004ac6875b028e4992024c75b0eba276452885e915ea051c5c940018bae04fc043800103c9010e7d48078807b457c8d28078800304fc3ad875d092652c49a68977129e04fc2eb80870926560c090858b013e00040018009000e00f402180491a8a350c6958d350952042c17582f51a920a4469c8d3d0a3608ac1a8891f020e12046978d511ec61e747b2824b1a81027e2c585d709261cfc39d89770ba2064409f94b12af6253c04395832b0204840d4875b013e35146a184a91a92146c0fc829101b603cc08581171a5634f469182df0896467423d8d2f09ce048c10e80a10fa21f343e98f630f8a1f943f9888502a23ebc4a8879d1aa10b7e6958d490f0e1e143ae8d470a2213ac16f8b5b029a2e420fccd431a2618fc13481a9027e1e1c3ad875d0e7e085c0fc822b1a5e13fc6a3862523b23c3443192870fc6409476744ff8a6e13fc54641f9842e34ac16f8d470a6e07e459d42df81f6476427591a283f31e1c11d873b0e821dfc30d92252529027e2c58977129e048404381a90bae01e43e087c310c21f3c04f84b91bd20464298900d0ac2476410b84e71bd6432c6b480f50141027e249894f0ce6175c0438121092625dc2c581a900f21f0425487c30fc61f3c42b873f0e7617444a7813f2b0652c43a8875d03f234946f98101013e0a4410b82df1ada08ac6c6812302a24fa42f2950325524a1a16fc2170142139c2758a8d1be1027e0d4875b0eba036c0858117050635b469182df1b1a087481280a1013e36d427383231f750b7e6b68df30f0e1d6c3c292c7233a181c2888df108f61464275843f098107e62eb80870242124c4bb81a900f21f0443084a90f9622143e187cf0fe61cfc39d85d1032204fca58957b129e560cac087870eb61e1416f80db01e6042c08b82831a4634ec23d84e70a2246740fc8d6f1b22087405041f98b161d4487d851b0a9a12042f280131b024aa43bc877b1a32))))) (q (q (q (ReplayFast.packedGroup 6 0x3ffc7a3c25704aa38647a38e1a9e9f0964131825f1c3a3d3c70c4f9d839e3e7470e55cf9dae1f1c03d55cd836637fa112ce3304ce096c1128e1c90cf22ac43355cb9c6206d40e182571c39504e0e08e1d04ae3f3e0d98e18824f049c12c8e1d1f9e06b47e4cf9d1bfd049e7138fc9024d468eae58e1c824f37fc0d98dff1c4e0d841128e1d04aa096c70d8e330a56468c01f8e1f05ce049c07f8e24a347095487691a320953f3e7e78f9d85da3e727e7c2671c6614ac12f8e1b011a08fc6ff80fd2b9a504c7e78e2aab9b0d54ade4f4f9e9e386aae5c4391c49049e093808d047e0f247a64fcf811a3f3c7d885ad008238c424a8e28ab93169c01a95c31c56571e2d995c58f3a38caae1c53d0921570613181a685e338741ed8224820f045c7de400586e6150c17882ef05d637fc7128e1f007e56ec715851b2b1a1f0440e88610fce215c00280ed020e55ea002ce2506e61c5436890e51c463a4490483c11c5a11148ec84c70c0e001470c95bf87b647d2002c5a71c4a37fc03681b3000a16cc7a38e311c66386c13091f10cee1a3c08e55bb807e150c24b95bb1c521b44ac687c1103a215c8728e23241238b427685190886130aadec2ef1c4956ee1b9853d0e2956e60e7957aab0f1114241557d87923862002c5af00093f261768fc89e6b128c71541cf894a38ac0e78e272316561c1788e212afa38d417b8e1f096a12c41e391bf1c5e38a440d851b088221ac79a8480839f0bc412c82f905ee388470f8299039e38941a891bf103621acabe8e3506ea004c79a8ffd096238a282bc49b1c5d3f2621a8e24839f387c1e08e2100ca0f3470c90571f92073c70d811f034a12c425284b5011a169c7148e2b1c5e012c28d84412056005aadbc4391c3956d620081fa8023093c03183d1233e3d947b6881500220b728cfc00b001a467aad9c3710e1a3882ad8c34d06ca0d9c7108e27053e0f44ad7c2dd0fda307aad5ce1907b6389aad2c11b1c5e146428d851d1c5a38ac71995a38b8a54baacfc1a9035a067c70c4f91869e0c947c88302a2d70bbc178837f1bfd3e4e2d385b32b3d3d6e25b8dfe95ff1f9c74883c107b638640d9818a92271714719489b9f8638822f6c6d10641129e04c8e2d096a38bc25281d31c55044e034811301e1089621b8e2680e338cc03885ab1c62074470e82471e8a127c1e081a900c203cc21b8e2707b6388403d87cb110a089445c800d05a9089606e80d901ae354c6ab83511f460d7c7178225122501c67198197093e21842f68e1d00e207944548481088238a444d84a71c5d226e12386558cfe19522f6c1a904d243f4141828903a238c433d85ab15fe3e4c7fe84811136111c8b585ec8c2f023c1ac8f64893f064c03581a90782145c24f8dff0c2e5694ad18e2b0a4214a47ad8e2d1c6a388404c837301e1568e0cb95a32b5312747174617832e185cad18e2e8c2f127c6ff8517032e064c6aa849b1c5656a429385210a5238cc7168e350d1a56ac33b8e210ede1e4430b83d906e61d3c3749542ab5b127471555ab8a86064c0d483c12b52389c7ff806b21fa3d6a7d1c35106ae38947d18e22ab53149c29491231c65127e0e795a91c5e3ffc713849f1c5614a400983751c6956a60cb95a2ab4b065cad295a781060792ad2d0fd2b47146c874c5191c5654bc7164f5b818a034428b85210a5238b471a809901e20dbc711829f1eb60b527ffc4371c393dfe22790e8807301b46aa80731f02387c01c82a1008200dc2278e2883a70414033851901220be471295871ffe220c7b28245048e090c1208e271c66386470d81332b42154471881d31efd568638b9122a34b0f6c7104fff8a32041403380912b0e3ffc8d28e329fff14642228f63090647642d38fff048a090c1208e271c32386c87183db1c42566e36191238f3a38d27ffd58700ce024428c81051172220425b81050a3238c48918ffeab0f0d44acd51a5848e19fc45c88810a361534891c4b12205041e0338e25020e00fc03b87c110c23d148d28e2106a20a647d982d51c6a0f0429f85391c6638b489191d904a209342d38e1921c6386a8d2ce25020e00fc03b87c110c2145c1bf8e350a7e14e47198e2d012247642d385b30b56386471881d12b0e14141ed8e1b1c4e092c8d2559f834e38628c7ce1d1f3b10ec71240138a4e3e747194005a31e38840db801310ce21ac76b87cb0312062c00280c11f0256761788dfe8027463c71081b705e237fc07f80730f821f9c0c4818b0026033c24051f5886a389a8c7c1b706a20f3414c91bf23ea205c40d8ed710d6463c0c4559b85e23882acbc6d121ca388aabed57d09621104714518b85f2389279ac5a72b2e462c70c82571e69462e2d7958e9e6b04440e78505034a462c70d83c106d20dd41b78373096a38947138e231c4238bc083829f1e69565e29f8e330b56563e25b8e30ab1b040403b55758a6e55d2ac1c19307c944e60479138ab031c3446ec4b51c5d1c3638b835f0d8614a4ac088dd0e19560636185291ec62054241957f802a3e927d9c10706be551a7cec5210a3638b471780991f653ba67c28e1890db01ec6ff482d9c3206d47ce470b8872389a1bfce2506aa041caa38e210e2e146c1758e1f007e01dc3e087c910da20b41bf8323064a388c77486d10e1555f617882f71c4253bc70f557b88763872abcc6c30882) (q (ReplayFast.packedGroup 6 0xbb22f6c2e71c4201940998e1b011a030c12583df1eca3d8c3ee8f330066408c71586c3078e0b767c682dc87bf04d4099852b0a5214947198e2b1c5a3b74a9742ed8266386c20e82e71c4204d4018834d1c460f1c176434d882a0c82176ca21102e212c21142e7ab0a0f6c1ef80250056003c17380f3020203c471785330a621e9a173c34d1c5604cc70d958507b6389c125808d018617b4717851b086a389417382ed1c3e37fc01f8f888bdb04cc70d958507b6389c1a68e2b0bda38d4012802b001e256c7ff45ed80ce092c04680c3004a00ac007852901a61fe4455916b1c5e17b407890fd0236463a2f6ce2f0a52092c08f8d531aae14b42988e2d1c6618240fb890d0ca616ac939434dab0a0f6c1ef819d0066570c248853b0f4d032626383ff0bd9030e1a6803101920b941e080c9019a030c08f82ef1c4a0d4c71383db1c321fecadc8dfe8ff706cc7a345ef806600c492486e9074a4a6cae144c5881e386a065c4291c4d03261a68e2106be38d406487151c420d74713835f1c6a571471083571c460d7c71a86ed1c5a1b441ae8e270196103c70d83ff06a23894007802b069a03240898dff004a446470e8fa31c5e034408f860918f21fdc3fd87c510ea131c2628009088a440c71584950fe238c2065ce2106a23894007802b069a03240898dff06ba389c01291191c3a3e8c71783571c460d7c71a80d1018600cc0188d5506421bac21983a525361e747e48e33026e570c70c928f1c550326710835f1c6a14e4716853d1c56111429f8e33004a3e8c71783571c460d44712835d1c4e034406680cb01920d3408f80310e220c74190833507fe103c70f8e1b0532182463c87f70ff61ec4426803f0ca637fc33f85ee9f470d7c71a800f0a663e8a7e4c7990dd61d3a48ac79f0e861bc2440c5390dd2449240fc4971c52193e33d8101038e3d643e58885103e114429a84910b4e19ec28e81011eb21f043e588a9110a245427385d30c0e193a328c0610cf6147408088b91102245440f84e708a214d42e986071fc619427cec1a903413dc61af85b30d8656ba7b5c06300ca469470c4f4f8a3e14a42928e2f1c5638b404c88f69e8f573c0c24f35886e045c70e48f58a3e0d847b2489d9c46389c3e08f452021207e08085431c5a13b428c854c90130da47b847f181fa070c7c044a790363d1443587c10906002403c42d383a23daa0e9c1d3044b0bbc71041d383a637fc28d810100ce003c3618e350a7e0da438a879d0da2389c1128f5101e2388c04a829f103e386a112c35d00d638641278fc283a7003c0e78e1d094e074c71685371f3e044c71083690d8638d2093cf33144104167ac8e28801f3d1c717800f0a3a0892007cf471c5e08fc0828e1d05a6389c131825f04ce38648768e33035e003c71885ad030e1fc44268e7c801f049c6ff800f1e690b4e0828ffe836306c47184127820a38747a38e2f0202049c71082d3011a000c0058e1b04ba097c70c8e27035a484c82347d580f61f043f38ff485a7041470e8f471c5e04040078e2b024e388444e8e35092e38a4169835d06ae389c71182672b9648247198f5909da19fc40442d39e8e38bc08082d3024e388411f87d4913b3d1c7178101001e38ac0938e2100ca08fca09835f1eca1f143f1cf590d0104167a38e2f0202049c710823f039e095c12c8dff1c324a7c7134101820204147ce45ef839e3872169c00f1c560b4c2a8c4a51bfd0b4e2a881271c420d741698e272b96573c7a74551801e38ac2a885ef0d03125c71445ef808256722a8c00f094238aa007cf471c5e049c710823f0a36003c70c826304ba099412b8e271c3638cc70e835d011a04142a88dff0bde16ac71884ad1c5201047c445ef824e38840078e1904c6389c1ae823f04ba386c0468f471c5e095c70e810504ca38cc032851b01a622ac32a45519e8e38bc28d800f1c32097470d808d047e049c710806504ae387408282631c4e0d7406988ab04ca38cc25b8e310b5639f2007cf471c5e146c0938e21047e003c71885511c3a04142f785b31c66099c1308e271c3643b41ae83d1011a3d340d68f5a8bdf3d1c71785511c3a146c08288f51bfe003cac745519e8e38bc28d81271c42073c12a825b04b237fc70d8e331c4e04042d98904801f3d1c717851b024e38842d7800f1c3a073c12a82591bfe386c71381011209003e2d78f471c5e146c0938e2100ca08fc6ab81050d0206c47e487f11ea621ac442889d090244a42a885ef001e3d941a887e29f9306c40938e21250e47147e44f479e8e12d46ff4f479e8e389c1338e332b96098c70c825f21da096470e80fd095212747148e2b0082484c8e34f479e8e386412b8ffe9e8f504c0938e2107a20d7411f91b31e8e387407e8fc2a3671fbc79981271c420f4411f91b323e603fc70f82f51c49572e12c82631c3a06b470c559dab96049c7108065047e3d240468e1b04ba097cace55c9855e0c82acec82d1c4d3f261e88e26824f049c7e48e1d039e095c7e78dfe9f933f240e08127ab3a1f9c0938e271ffe095cabe8f468207040c07f8f9d9c3a073c6ff4127ab3a1f9c7ce823f04c6097c70c90ed024e061c71a95c92491471611f826304be099c70c90ed238a38caacec7c12b3a0bbc1758e251c3e03fc0394f9d85d63e746ff83c11c3e00fc03c87c10fce3d3c71383c10fce) (ReplayFast.packedGroup 6 0x30c08f80331aaa04cc09a81371c3602340fb8273034a38d41b4837506de0dcc7128e271c463884081840100ca0b9c71587fb1c66205c7168c790a463d0a173c1f7034a38d41b98e2106ea389c1b78e23202207dc0d28e3506e6388403281331c360dd4713836f1c46100414f83691c4a040c13980ef011a030c08f8033102620547af87f51eca0c1c0fd85210da20b9a0d2c2ed102607dc0d28e2506ca38841b38e2706c6388c1e98e2b078e23f21e9c1f7034a38941b28e2100ca09cc0998e1b011a030c17683df0fae0f3e08095a885db04cc70d81f7034a38941b38e2706c6388c20083651c420a7c13980ef0186047c0198f5f0fea0c1c0fd86d10daa0b9e30384e51c5906960fb81a51c420b4e1b891f4834b040c1698e330a5606946ff9581094a38aa0d2c27300ca04cc70d808d01863d947b187dd1e66003c1738e2b0d863e9448c8015000e0f042448f490b4e06a40d242e784e604cc70d808d01863e24020868085a70b4c28f852905d90b4e032810304e607dc0998e1b011a030c01987dd1e660b4c71382730266386c04681f701de00cc1738e2b0d8647a2169c0ef06da388c14f8fa505ce38aa139c1f701de036c0998e1b018600cc012802b01820934120824b1c6638747138ec7039e0dc471a8dff1c420b9caa38e2a83ef04cc70d803304e607dc71582d3049a38cc173c5c509210b4e0fb8e2b05a638b40998e1b011a04d4061952f0b763b7424b849d094a38c47198e291c5e19446ff41f783ee38d40158025001e09cc07880f305ce38840998e1b01861b0c29483ce85a707dc71a802b004a003c13980f101e60b9c71081331c36030c29282d31c561b0c1e7c3cf1c3a0904a9643cf81e60d360e795471bfd0b4e1398033092207dc71a852500560094007827301e203cc1738e2100ca04cc70d808d026a030c2d38edd1c66093430480d31156195a0fbc02b004a003c13980f101e607dc71382e71c4201940998e1b011a04dc09a80c3023e00cc0188d550f321e743a78e33049a0b4c71685230c12034c3ee87df0ff222ac799887518f2195c1ff85a7069a0c847118fe71e590d3636884c72b86111471542d38dd221ca139c2e71c420b4c1a68e230a2e01940998e1b011a030c1e78e2b0a7614d429e8e331c5a38d412686090daa1f7c43a8272879f0b9c71082d3069a388c14f851700ca04cc70d808d0186047c6a98d57079e38d429f85391c6638b412680d31eca246c3fc8f630d821b1463c91d908063eaa1e7c29f0a2e04cc70d80c31f4a1b0c40d913910d609341e78e33088a14dc71642d385ce38840998e1b026e003c080828d1c5e38d429785310a5a38ac71986271c5a1b0c30483d31bfe03fc07e8e251c3a0b4c71885ab199206442ab903887a7040446e434d8a2e0b9c71081331c36030c1a6824d048238cc70e853f0a76073c71a8e2b248237fa1a6c51705ce388403281331c36023406180d30fba3d943ef87f91e663d8c43a80c91c6a0d3429a8e2b0d8655fc1e7c51709050d360998e1b011a030c28b82e71c42019406987f90fbe21d40648e351eca3d8c08f80311c5a0f3c19083ff18f20d321e7ce2d1c6a145c04680c300ca1f7c43a8f651ec61b441398609069b38cc29d8e2b0d86561a139c517098e111422186811c55032628b811f006214f429f85391c5638cc716860918f2111406441f785ce388403281331c36023409a80c3023e00c420e824b03ee0a343ed87f9069a145c29e853f0a721f7c7158e331c5a21d43048c79088a100413984c6869b1f6c3fc81f7051a04cc70d824b083a0b9c7108137026a047c01980310e1e22041e78e2d10ce0d347648e230c0e56d21e7c03303ee220414681331c36092c1738e21026a04dc38787db10961fe420e811f0062354c6aa86eb069a388c3cb840108461d3c0fd83d3079e1a9430546eb80ca355436887970e9e1bac426488183ee0a340998e1b011a030c12582e71c4201940198135026e1c3c3ef88750fb61fe420e811f0062355471988811c5a182463c84011c460d3437586d10e9e131c2228e2b0b92570a440ce1b10ce21ce27284df0c5a1882433c0650da21bb4426ca971c451c3e6aa870f1c66149c2918e2b1c5a205eae1888129791c3e6aa87fb1c561c3c2908e2c8ff71714ae147db83ee0a340998e1b04960b9c7108065011a030c06985ed1c661f6c28d85191c56568c71647db83ee04cc70d824b011a030c1738e2100ca0a34069802b004a003c28b80f10bda38cc71790fd1f6a468a387c7150ca71ba43cb874e8bdb147429382edab5238aa146c0250056003c079810101e214cc71741f78266386c125841d05ce388409a80c3023e00940158031001e38d417680f3020203c4717852f0a6214b47158e331c5a1b0c30485ed0b5638c40fb88df10e61c3c48782738da20d3471141f7820238bc2988e330a5a38b430480c50ff222ac0fb8653042e19e4139828d1c3917b6895886712190bb671a81331c36092c1738e2100ca023406183df0fba034c7b28f3311563d8c17685a70bda38ac3618489002a1f6a2f6c5a70266386c12580250056003c2e285bb1c6638c44868e7d0c0e18247178e2d1f2e174a176c1331c360234061824b05ce388403283df0fbe21d43ee88ad0bda38cc17686c31c5654bc24e8e2d092e38bc30491eb1c510bb6061870f0da2))) (q (ReplayFast.packedGroup 6 0x6cc03d4115822a0414715813322d638d2099c06501a638cc0098e1b027200c4172879d0265069629b81be822b034c71981890026386c09d81051c56019470c8063018600cc012802b001e38bc83085311c3a03c412181151bfe06b40d285a70b5e38c434686770c0e186c7168091088a1f5c7d8886f008200fc2608e291c3e139c82241a5820a38ac061807483130094015800f01e6040407885311c5d034e0c481a5078200c40698e2103eb0dc417241a581a638840c4837100ca386412881051c5616cc0098e1b027604e4061811f006235541ef8f6d011e02447118e2d081e499c17286ef07ba1d3a0c4c0d31c420f7c71381051c56047c0328e19034a3fb47a980d31c4209440098e1b0272018c01886171c460dac17281338ede0f92069c2e701a638940828e2b026638d4361818900ca386412885b30186047c211919f1ed906260828e2b00ca386408f836306ce388c71383d105da3fb2099c0d31c4a019470c8251020a38ac2d980131c36030c08f800f06d20a3408987d91eda04cc0d483c107a2387471381170866080414541138026386c0198031011e024471181131c5904ce0698e2506d20a340328e1904a2041471585b30186047c0d740d380ca386412881051c5616cc061811f0206034c6ff81cf1c3a062471a8133035f06bc3ec41338062023c0488e231c5a04cc37695408313040c0328e1904a2041471585b301861b0c06441338026386c207870a81a7040c06941138a721bb4190820b09c9034e0328e19018609447e140c9a0e654ac24440138026062471a80d31c42019470c8249018600ac0078369051a03240898fc31bfd03260c48e3500ca3864124808d020a38ac03180c30a2e14e429f87df1c5a38cc43584450b661202009c0651c32034c71083cd1c4a04cc0698e21020a38ac0328e19004a00ac00780c91c4e07d428b851b002603c487e8dff11da38720face250192389c08181891c6a019470c8249011a041471580c3023e571c7b640c98266040c0c48e3501a638840328e19049202340828e2b00c6030c018800f03f61f5c48283cf03ea1fd443785a70b6616bc71183ff1c6638c406483210da21bb47168445098e181c33b868f2b6d07ee0828e2b00ca3864012802b001e145c28d80f11c5e045487e8dff23823872099c103031238d40698e2100ca386412481051c56030c08f803301de0dd41b78e271c460f442008133079e07ec29086071c5a1c4c272418981a638840328e190492041471580c30d8614a4252852f1c4a040c25183d10312389a297c4a501de041471580d31c421b0c0328e190492047c007836306ce388c713829f2b6210041e88f710b4e16bc47e84a31c6638c440981010fea38bc8e681fa894b041471580d31c421b0c0328e19094a0f3421144a580ca38640698e21079a128e0828e2b0a52019470c82490186023403187df10d61f7479980d31c421b0c16e4423820a38ac0328e19023e0094015800f01e604040788e2f0a6214b47198ed91c59034e06983df820656f2069c3df00ca3864069836b06e20d947118e271c4a0f241e740d3884638d404680651c320924061806303ce0f7c0698ed7020a38ac08f8031001e0b941e083a522d63db47f6813d1c5e169c2d78e330afe38c4298868d0ced108e04680651c320924061806303ce0f7c0698ed729360414715811f00620dcc17283c1074a3fb4719879d07c90f7e0828e2b004a00ac00785290a4e146c71a8e331c5e0dcc4ad8fb5231d0f4e347829283eb041471580651c320234124811f01863db42d78e310b6638cc7a681a900c61f5c3fa843903ea387410b8fc4879f041471580651c320234124811f01863db42d78e310b6638cc7a681a900c61f5c3fa9009042e10e47e28e1c85cf01941e68e1883130d9c1b68e251c46040c89c418780ca3864012802b001e061a082c1052b51061e802811b1c4e3e7c1e88e20820b00cc082849100ca3864012802b0a8604040c48e330b6e12946ff81b5030e033c121824f049238747138e1b2232389424b8e291eb21f2c44295a10a9e139c58784ec84e70104080891d0a9e38b42738b0e830f00cc0828491031238cc2db8065094a37fc0da81010b4e386408f81871dae1f1c3f141898202019470c82510a3a154401981050922169c0328e190186047c0c4818704e61f620c4c0651f9d041608283c100ca386401880ef05ca0f34710410580ca3864061811f020a145c29d85350a5e38cc7168e2f04a202440808f6d0b5a04de2508e30820b01940c48ed70f8e12946ff81051c4204dc71282e703ef040c3f141378056003c6aa813706ca23dc7a781f71c5d04162528dff03123b5c3e387ef1e66030c18381051c4a031409b410580ca128424b81b5020906c60d88076860f53f40d8c00705a906260328e19036209441218e331c3a073c6ff830700ca386408f85a70b6e06d40c44307806612420d8c0651c32047c0c281b12b990b9e25081b48363073c25181b11c3904de0328e1900c6030c08f803305ce0d9c1b18e271c46093c0478137079e3d92176c7ed14410b9e0328e190186047c012802b001e03c408980f3022e37fc70e81ad048606147a682739dae000ca7d41f78a3238d471685ef0e290696032957c826f3d4c7f1818c826b0b9424883c10b4e307a099c7f7102a0a7c1e882d480cb) (q (ReplayFast.packedGroup 6 0x1b1436081d31c6a56341618e330a721f043e18e2d10c2215c4068091088a47648908eab0b6216cc1d787e10e72234409483dfa9b6182426343599c5e040428b81cf1bfe00fc6a98d570a7614d429e8e331c6a0d7c2118e3106b20f7c7e18e18884700fc33d82c31ce213b495443df8a6a38b4048853b1c66145c0e78dff00c2004400783590b763e747a443d387a638bc3c481cf1bfe0bd470f803f05de388400783df1c5601bc7a88349070a56341b3889c87bf0f4c7178789039e37fc17a8e1f007e0bbc710800f0d86074c71a958d1c66143c3e0834910c23d44904806b1c5a38642d991d887a70bbc16e8e20879f567c70e4359848e094470e8e190d2633b21a6c67b20325632176c53b05cf38cc24b8e29094238c40e7864f1bfd0b0e14c803f2b1a0b0c40787c885bb030471a86c32b59027e04f803f1e7907de4898e18839f56e48c541b1841a386a0c5ce2b1c420d4403381010a2e0044007870d1c6a14e429f8e2d1c660244222818b0fba22e47b28f330f823d8c2408f930b560f041768e3083170044007824704a2387470c81cf020a37fc8ec886910d63ccc3e5807b036206a40c6413584a2094cad5411585de128429d80611aaa389408a84910b4e17142de8e19036a07dc3e087cb0f8a1f9c44282dd05ca04d41e08e1b0316033c1278e272b4209cc34042dd82020dc41b583731c4e388c71a824f011e23d208ac4491c5201042288e2d0a76040403b891d0e2e38d41b98114855741047194297852e3e44711428d9c3e037406d8e250e2a4824acb41bf85560f6417241af86a2040c008800f0f8a205403d8307035206d40c6c3c1033d062671480412b42247471681878f9622142eb8351020654bc24b8e29103e38cc2e28e190276389cad08f85019e09241398e1a82773864127882c822b1f2c44287c110ae146424b8e292206110c7d784c329a638d2089c03f06aa040caa380771c421f04036881d001e0d5487295471c4647c471040c1822638940818533001e12d424e84b3095237fc7158e311c52071c03d844102761f0440e88611e8a061c08c81891c42030471180972a9e3ef408a8e19019e4a42060c1190a6600440078f2d277e0f0470c81a71f7a169c06084808313003c03691f105d61c547118e1f0da243920c3c113231d04ee081837506de0dcc7138e231c420f1c7968f450f8212d46ff8127838e01ea08ac06900d63ba46ff41138966044c034806b00da37fc70c81e1036a388449f83cd05ea24ac8429216822714cc71890590da20da408d800f00ca3d4404a8e231c3612d425482ef1bfe38a471081c70082208403c8e271f2a1f02082c011001e169c2d581a103a238c2069c0611d22478c7118e1f011e0d6401f8f48818b207406980c51c45034e29295bd05520dc4048837902060bac74883db1ed6386445c82491c36103c86f832101a31bf41a540c58daa56f487280c385d6387a032c11b1011004e6ff80c5019e034403280c1001e004c1b48fb48183026471685212b590196036889a80273874712879d0e1500466aa8033020a38ac0098e1b027204ec00885170a52149c2908e351c6638b430d865309c9004600880d31c66030471a811303120a340328e190186047c08a8e1d048606ba08ac1051c56030471a80d31c66073c6ff80651c32030c031828d0022062408981bf1fdd030600880d31c66041471581151c421b0c0c4828d00ca386406180c904860d3470e4011851a045471081051c56019470c80c305ba03041738e350d860044713836706da389471195b31e9638bc40d886b225655e471684f91c510306077828d022a38840698e33020a38ac0328e19023e030408081031c5e38940c3836906c6063471a8e230fde1b0c09342e7851a045471080651c32030c08f837506de389c711824f07a23eb216ec28d022a38840698e330026386c0328e190186047c30d8e2d01220b741738e3506ea389c1278f9885cf0b740098e1b01a638cc30d8e2d0c0e0a3408a8e21020a38ac0328e1901861b0c0088fa11c4e1b541b68e2285bb03bc14680d31c66019470c811f018204040818e2f1c4a061c1b48363031a38d471187e910de0b9a146c1151c42034c71981051c56019470c800f0b4e16bc718828d0202040c0c48e2f1c4a03bc346818706d20d8c33b8e351c461b0c51091b705cd0a360828e2b00ca386408a8e2101a638cc061828d0486093c70e8e27039e1e746ff95471c690a360328e19022a38841e6828d1c4e034c71982dd22450a360828e2b00ca38642d78e31022a388403180c307a20a3416e8e3502263d943e2881505db06c47ad42dd822a38840828e2b00ca386403180c30d860bb47b28f63102a0b72176c1051c5604541768e20851b045471081051c560a340478e2306de38d4176c6c301110a3608a8e2100ca386403180c31eca20541468e3506de3cb4711428d820a38ac06186c305b5045608a83651c4a0dc4713828d2b6d0b9e0098e1b020a38ac303861b121e38b2146c11506d6388c04780c306ca389408180651c32018c1b88e27049e1f7c43a83731c6a03bc0698e330026386c0828e2b051a169c2d78e310d1e069475f8e2d0c0e243a146c1cf1bfe04541b28e250206019470c83711c4e093c1b58e23011e036c0698e330186047c00787d903f706a41e981b4837f093c3ce8e268267) (ReplayFast.packedGroup 6 0x563204fce25001e004404f95bf033d027e038800501b635540cb80c31c5617042e4809e818706a400280f3039e37fc06187c100f5030e03881970352030c7198e25103a001406d800f01a6389c1758e9105ca0a5c70f41038a4e218424340d38a4e001407980db039e37fc12980d2818701c400280db1aaa16fc2e3809f855a0b92038c011001e069c0618e2500e256fc71040718186389404f8e2b0022003c0d381a1093e06a41e0800501e6073c6ff806105a20d4408186c3018a38d408e8113050601ec0d787c11e8a01c416a800d0f3a1dbc7b28e272446092c0d84103818638941a881cf1bfe027c7158011001e069c0d0849f000a03cc3d640c3813e38ac008800f034e068424f81a90782001407981cf1bfe030c71383db1c4201ec3e08f4500e2566c83340c39e6a001204fc4a10186027c71240c3839e004400781a1000a045c0f2409f8022003c0d3800501ba35543b784351c4e0f5ca564005839e37fc008800f013e030c71581351c5e062c002853b0a7a38cc71a824704a2387470c81030312044c718867b2a99040e0c580c31c56001429d8e3304a238640e78dff0022003c0d481c7034216ec71840058316073c6ff800f0252386412882431c6638740fd80c31c560014710818b025238641278e27001e01bc8798e2302061f047a293be8253062409a8e2f0252030c715806f013e00147108351039e37fc008800f034e06841e081a902061f047a28f2d05aa0b6c7118007012e54bc7f280f11c5a38a41b783d31c69040e0e78dff013e040c03d4127824e38c20c4c1d31c4e062c09a8e2f018638ac0e78dff013e0014710810303ee38641288e330b6e38c40da807b092e06220fbc1351c5e030c1738e2a83a7062c0618e2b049e094c0fb418b826a38bc09480c31c5601bc04f80051c420d440e78dff0206003c0c58e2303a638a4020813b1f121f04048800d1e8a38b416a853521e60f1c71341d38186125c715418b8252027c0028e2106a2073c6ff810300c2023c7b281cf1bfe027c0028e21026a38bc3e2813b1c52030c7158495035d04ee020958c826f090c70e4135818656b2094c0c31c5656a409b8e33013e001471083510206073c6ff8129026a04ec71380c31c5601bc28f85191c6a38b404c8ec6826f027c0028e2106a2040c0e78dff025204d409d8e27018638ac037800f0a3a14ac2918e2f1c6a38b41ba8f56826b030c71581351c66147482b4135818638ac2db9057018643a2094c0c31c56004400781350252068209ac0c31c560044007849f034e04a62e285ed1c65044e0e881a0818b1b0c06040c3818638bc04f80051c420d440e78dff0206551c060c0c11c69030e23e809f000a38841a881cf1bfe040c0078fb30316146c71a80c31c46025c1b780f100d63864062811301224824716411380c222e47b28f891fde1f0440a800700f6060416a40c5849e044c71340c3800a38840e78dff013e3ecc71a847d0316030c7138375018a044c70c9021012a386c12695c482270944ae241058c2a083a062c0051c420a7c047851b039e37fc04f835102060184008800f11723d947f787c1102a169c03d82d50352060406240c3800a388414f808f0a36073c6ff809f06a2040c0308011001e030c45c8f651fde1f0440a85a700f60b540d483d1018b068470c40c38a36073c6ff809f000a38841a881030022003c1278e1901860b5440d8f450f8253f403d8009035206842d3902a818700141e38e20800b0014169809e800b01b400780051c5e3d5c71680c5018638aa062c0052b51030e0028e2f00da027c0e78dff001e0314719853123e2388c0608e350daa044c06140c58a4202440028e2f013e040c0e78dff018238d41aa80c51f12040601f80c2818b073c6ff8011001e04d412982511c4e3864062819f0f820fa2002c1011c56027c1bc81cf1bfe0dfc0028e348203027c08181cf1bfe0bac08a8e1f1c6600fc28e81011c6a1c5c1a681368203027c0e78dff05d656ec70f409f820238bc71282ed013d0406712849d013f0894715809f095238a422080c11c6a53bc074c2f51c3d027e074800f1c5e04040828e23012e3e7c04f8e20820b04147168e2b1c5e089409481cf1bfe3d744348f331e9504167158e2f0a36073c6ff810101d204a400780991f3e388404f81051c45027e09481cf1bfe003c1b18f51070a01ac19a8e191c3e0f3404f410586ae1eb2074ce2b025203bc07480e3039e37fc00782f505de387c710803f03a638d47f8881b1e8a21ac3e091e71c3a56347178fb50a5a38cc71688fb2256041470c41d3839e37fc01f8011001e030429f8e2f1c66040487d8f930782027a094c1cf1bfe00440078d531aae0bbc71082f51c3e00fc16e83591c561b0c36286c11c6a03042878e2f0646040428d81d30586563471987c10f8621847a28857101a41748908e27075e122429c8e2d012211148ec8eab0b6216cc7c987e10e720f0446881291e5a0f7a244c6c31c6a0da46aa87150f26108e37e878a86b356a4176c2ed06b10f4e2a184ed123a110cac687050f82215c261435980de073c6ff82f51c3e00fc1778e21053200440078f511c460d5cac687c11e8a0b549df83c11c32069c173c5c505cd0b763c481cf1bfe0bd470f803f05de38846a98d5707a603bc28b82dd1c5e04041c2832306920bf41ac8e2b0d86)))) (q (q (ReplayFast.packedGroup 6 0x44e0e28e0a820717d48434101813a4d42079c4732a7d03a62ed80cc81a7079c85040cf856a441a066c56508c61632065d15d03b5032637e83110ded031e2699014818b035ca1b811925be1442061c6fb0dfe0f2a060c7830f02142c289809f821e02da03ac2551d06428c09693d280e71de43ab94d080e31bfc94240398e961d0c1f14013835606dc0e38e068023147412988b8801f0dd488b400d8f0608f2004c25f28b5001604980b128b1000e0e7800d000600140048e25023a0d540604009844a002470c81cf1bfe003470e81ad0006033400280d700220d447d1835f06ba0d5c7128e2f1c6a389c711800f1c36103c88d9111042e387c13d867f2b89003e0048e19000a073c6ff800d1c3a06b407987d4801b000c00281171c4a0d4c713834f1c460d5471a83511c4203340048e19039e37fc0068e2b001e1f04ae38afe801f00140e78dff001238640798132801b000c1a98e27069e388c1a88e21019a002470c800501e6037406a81cf1bfe00446aa8e9107aa0f74a5681b30b4e00e457f87c08007002470c800501e6073c6ff8003019e003400790fc801b000c0e78013000a047400695ac8027000c06780091c32001407981cf1bfe046c717800f9136003471581cf1bfe147408a8e32801b002470c8005039e146c29485271c5e43f471a80131c65000e0048e19039e37fc0d9800280170e6c1de40038012386400581370016002470c82511c6600340388e21000601cc00780751c55023e068926680eb001487e81cf1bfe0dfc891400f800a43f40048e1904a238cc0e781151bfd002e00680711c42000c00280f3039e37fc03081011e91000e0048e19000a03cc06d81cf1bfe003c047808d018e000c0058e231c363e0420787c10fce3f9c0c24071801238640388e1f053201d43e08f45079a0b5203ac0711c3e073c6ff803f013d01c60e78dff001238640d980751c4a00340048e19000a073c6ff80c300e209441218e331c3a43f406287cb110a03247158fb32245032600280091c32090c70e90fd04a238cc1248e1b001a037406b80d5039e37fc0088d5520c6032471495a104e5032602e8449006e3b2c2e18fe4818b001407981cf10d901c603880048187002470c800501e6073c6ff808f011a031c7118e1b2392206203ac0091c32001407981cf1bfe045c70e82431f8501ce0048e19000a045c70e824300e303cc0e78dff00c23caa006c0091c32001407981cf1bfe389c0068e25022e38740d680711c420f4479c80e8801b001407981cf1bfe01840048e191c4e093c0068f65102a22e43e080711c420f441834071839e37fc08080091c32389c12781cf1bfe018400280f30fd600360068e270012386400280d7039e37fc008808f0122000c0058e231c5a01c470f82a325be38a403987c10fce06cc8254073800a03cc0e78dff0022003c09d8f8121fa0f3a038ce27039e37fc0048e190366073c6ff800b00123864127800501e60f24039400d80123864713824f000a03cc06b81cf1bfe00441e0800d1c4201c404780910016388c71682a900ea38a496f8e1f018643f470e81ad00e5030e008808f1c460aa40488e2d000a035c96f8e1f011a386c00580030782002470c824f01e6073c6ff854305de047403981b501861f043f38a1d0b4e12547158fed1c661a3c0d240c3839e37fc04fc00501e601da039c1851e7601ca03ac0710016000c1e080091c32093c00280f3039e37fc03a8e25022e38740d6913b1f0101d6038800b00123864127800500ea43f4adb40758782002470c81cf1bfe01d43f381b3030901d60e78dff0f8204ea038c0091c32093c0e78dff07820bbc3d98e24801b002416883e0801300140e78dff0012045c70e81c100ea030c71080c5001a0d74065400d8186388404f8f4500ea0f047968e23000a002406280710ee2032408b8e1d01e6073c6ff806105aa003445c922304821312064c0052b4a0022062c0c31c42027c7a2807507823cb471188a9000a002408b8e1d023638bc03885a701e6073c6ff91111c3e3ce48f995a5019a0d7c7138e350f3a195471940c380ea0014004811705e101d60048225001e00440cf80050012045c03881cf0186027c43080050012045c70e811b1c5e01c42d380f3039e37fc008851b2252476471a8e2d2412388c1ab8075048e0aaa061c1e50b7638aa04fc7c1000a002408b8e1d01e6073c6ff81c100f5002603880091c56171471985bb1c62073c6ff8e25013e388400280f3035e220c0618e2f0a3a19ec2a68497220638a471681870275030e7128005023255ea004ce25013e38841a880710b4e030c3e088611e8a002406282d7002a1212004c0c91c6201c42d380c30f8221848ec8e2d1c4a027c7108351039e37fc00280f32a8e38d47a2881d01b6035c008800f1aa6355c717851b1ffa48542408e290d8a1b040048015088e0b5414692df0546388c1e283c70fc2389c468879d1f2a38cc8b7834c8193030c3e08f4510c2389404f8e2106a2073c03885a7000a004400785b91c66149c0818481018a005408e82d503a20632061c1cf1bfe00140798011001e030c1f4819e8187073c6ff8e25013e388403885a7000a03cc1e080c31c6616e409340c386a2073c6ff80050a4e030c1238e1d21fa563418380092056206a061c00501e6073c6ff8061019203147178fef0006) (q (ReplayFast.packedGroup 6 0x151c7718683176e18fc91446938d4e0f1491f93568d1b35241e546818c723c22336c6a70d5e216232bc9110cab20fc20346538ec242a2328d1ab0795193e85487750e5e462230ac57122a1182e0b384770b4117be13b85e70d0906960d28bd68bdb1d5c27d45c9aa623fec2cf45c388ee16922dfc5ff0c62385a2ddc46f0b3906960d2898f1326199c33283fb07e6298c5b485bb25ae16fc21780f10102170c5ce85ff0b8f058c0f245c3834a1994333898f0b76264c1f98b690cba16fc21783fb14c603c404092d7176e19845d5856928621d4c2ed84fb027e180c0f245bf8b760fcc5b483fb14c6069432e8bb70cc22eac2b487630cca1ea431f8c970b7e417c1f0817f0b822e742ed87be8b8317fc85945bf85c61c522ddc3f316d21dbc0d2865d0b76069432e8bb715b219845d5856928621d4c31f85b716f516f63b785bba7be0e8421492ca8b6f07bca5c45b38856105a2d8c543218d06963d481a483171d5c0c545ad8c064ae22a7c5430d41087637f878a834b2f5c9b6821d17ae264c4c781a52a7a1a7434c85ad09db14cc007421d8f46153c5eb41a597aa18c43148b9d28621d5c0d2869b0a862f5c10e87a50e0623aa10ec98f13260fcc10e8b68834b2f5c31494310c622e743ab8917120613b434a898f132606942d78bab0ec64a0a2d7d01f001e3e0a0d2c99301de2f3c8c185db17560fcc0d28b6889db1a543188b9d0c522edc2b38633171a1d5ca18863515b20374144810b09c2298c0bb814909da4a9a2d6c54f0f3d15e62fc85cc8aa30fec5eb454f8ede498a2a6c42f192d14f623185650292461229dc1f51d22104a29ac14d044114be15e90da8a571aec41984948a47498428ec3ed07f230fa045c08b00c203d48d74139874204e4a78451989a61e0c3c086f70dea1d243c8861e8a2f19c428b86230c3e097c3a287a689f313e428bc7890f06245227cc6230c3e40ec3a2874925a61e9c87086f889d719b496344c7813a3a9c19944c58ede5082260c4d32ada15fc0ba805b00a645da252c6370b39128e2e8812b281d127e18c82b2892b0e2c1da448983de09b420f8f1b2162101a243c1811af9114e25e892f0dad11160f7840687d31a9c9ab42998df63ad213dc27b0bca490c13d85e5287a19e4a7185d7088e2cf43bc83f91632426c78b94b108522b1409f8275053109ee2298b210cf22d04a71827b0bb22d1c2eb83e9165e121c2238b4887d31d5c5a78b53088a0fa459b448792ca258c0cb909b1e2e531c20e842f086210a456380f1166e09d4041843d03c2213c09f87ff1e35114e33c8b410bb22d1c3ab94e304f6175c0438b4f16a60fb459781972962078c79484532552431c47c845d0b0a150c33d8189114e143424284bb0c1a2d22229c7790ef62d2459b866b08525272223c66b26e50f4647393da84f70f442f285d9168e1db41e885e50cf22d4c5a786a729c6021c2ec8b4712ca258c3ab83790bae111c59781972962078c09f826904f622fc3ff90db0d720ad422e82fb05c6114c2478b3b158e0bc411093e1166d114e9719061097109ee33c94e3010e175c0cb81e3296225944b183791162232c47384530e32150c0c484870ba212e423a827a890f065c043847d091a1b2c16883f505f601449a044858cd6492a229cf2904d219e4a71819712ca258c2eb87030e0a1c5c5aa8687298e120431f8431085e1e7c9b892e31d8203c43c087830aee114c13d86f124b61372223c6790bca176422344818e061c5c8b387a6888f0fa459b94e3168e1d5c22283ed164111164b289630eba3b541cd82b5059a0b1ca8b94970d624c5c5aa43e98ed21a9c3ab877b071a244495485850f710f7e15a906a87bb19ac1e9c57713e90f465a0867929c650f45a083f907e62c6459181b5079f0e6417583b8878f031c3a49526878b1764066437f8d4e1d9c39c43638ae2134cab685a286bb500c8b8819d22150d663ab93328427083410982610c3d0d5670a84eb1c250d3e71c8e68869b007c0188174866b036c9ba414b82960cd40a4814d14c10cd654a814717350c1e08580bc85e31dec46b42ed9fba1e8a16ec5d305ba12e2173c26306e210ca16ec52d09b90b6e07680d90ac10b5e11c8053046d0b5602c805504750b4e83291d88587096414880db086509ee2bd8579006e1d340cb812907ea0dc4150902704f50aae180943285332d0459e8ac516621d4c1284297922e1cbc35c428d88c652da13dc57b0ade05eca638b3a84e704c497342538c6205a42cf874d0ae615d478f83bc84a321e478d424f825a083a126c10b0173014c05c424999ca4b72123c6fb2359090e01a831b063e0dbc8f24241a0521aea112c6fd06220d220fdc5470e3107deaab8fd083a705ac00541cf83260e8495041c788f247520e2c7830a2907061cc8165077906de395872709f5014602c805103c106d61cc83f483630a2435041af8a861a6a0d6c37d2992214c38d41ab8732221a0d2c0dd203e10c433087a90bee1cb434d94c70c6a065c145418d8bee17320c5c14909f506265ab8b4b0a8e2ce209ad1dd026a17a42f58c9e830f0264036837326a5061604c8537222504ee3209132826b477409a8cd2826f156475d4135a3ba179c654413382662ad454d85d9154d04ce0998a9d152104ce2f2925e82531d143a683e4824f35646ae92ac822b1a9c38c91690d71) (ReplayFast.packedGroup 6 0x1c62711c2470e9227d2356c7810de119b6356866c9c4315c485e4e1f8e9a332470ec3190831386e02d94749c331bf41888a1f082e1d043a5878b0f2642ba70bc755255138562b88e9a9c271d8c3b289a69c231e24705c6f10dee0dbca9c480986da2022703c6390b492c263828b090e311c2e3ad812f0b2e1c2a5a1c3a514492cfea1e8b430bb62cfa047c08f068537fe3198fc69b1b025493c4d7d897a4e8a6bdc7550eae32fa6acc5fd0c6216926abce970b453556a2594a2826704d40994d538ff21682699c2110279342e3d38c7998f219da676c12d042e44c2672c74f199315fc2be8036993f30fc20f8c7e869f38e41a78e3b09de39b209bc6ff026d31e63d487a0983f1a8c12d869897af165c7624bd58d561c146c64bcf8f52480c34e84ed0d3116b679084730ab216b42b9902309712f063bc92a8976f176c32945098a1241b25d5c0c90a7242ba5cec37921712e365e2849518d92e26144811c90330fe440c4b7b95860fdc5ec4b759d3233fc67085d9198d0d5e74882fa860b0b8417d429f853e0d5c1824b698dfa1acc18786f296b30c447c74b3d85920efa4acc5db12b1146e28d906920792cc604b9234881b097c206900c961f1ac435987f8961313a436b4aff9dca519c4fa4add8eb6402a56cc069009e55ca564c3db03e92b162bb85ce95631e2437b4a9d953a2ac453e85db14dd2ac62ee85e918292a765368bf90bc6301a54bc5710afe05d2532c7a129821e8a10ac21504691efe23687be842b464410a4a638f121e049704a618eb24f241134a3f88c64cf49ab46198c3247bc8af859e944302d437f930488a715a40f78452943b0c3c359947e94331dbc32e920294170c3c15949a18e8a1e7a4cfc57502e521362ba884c9327180407949918e06091a4c7c54708761c7a4c6c30f0d660aca4a5c601219d24a63b48e6a84df09bc2f38f02923b1de43bd8b74923707bc43949198eaa0bc248ac75526b1244e2b381ef0ef601cc27d867d04a1243e2a3871e921b021ca9044498ade040c2fa87e70ff211242ce49058bca359247ec1971c2123ee12c956091ef4d0401b86b3230123d63b686610f46452c476c25905d9237e049834291bb04fca5841298ee204a200cc019004a01a45054879a3fa21e2423c847080d236e2e994290ba104a62e8812906e21b5246cc4970fcd22760709341113922e65ac8add029a2f72456d385159122ae3308fde91530b141658036913b1dc47989404913715bc8694885aa7a0a2c34e488387f6295a440c8812b1605240a38ba091032a6c520814d14cd21e65bf83f7151121d69598bc490e7107c203486f84ea4582436ccff0bce331a435c4b30a1521a6685886907f62b6a434c3f71a15219e5de827515a921661fc8b8890a715dc33592050eda41442e7484d816605ca425c2ef24ce0d0a41acb5b267120ce83683428d971b2c584826d156120b667f8275162920868cb861e903f26841da481b9f0e175240cc3fb14c9205e93f8bca8b7316e482890d09027079c50c480d89fe2af41fb8bcc90131d1c3a0874d2b911fee33990fe8427084c31247f982ae059c01b44ed823213b22d6c6330b591a3614c868c8437133c10d40f78ec253e2022c0f700891fde31493448feb3c344cf44cb8bfa132a3f7c5212351182e300860a8363157c0d8451b8a363ff2173c3db05cd1fb608d850e8fd718dc89a47e9807655123f3c5f52ab514b629690ca8fc716ac9b0424d8c562362118c231049909762b79554842b097410a47e18eae456a3efc7591fa91c8e3bc87228fbb1d746bd47db874a4e7a3ecc77727c51f563ab883480c7018c8ef47cb8eee4ac23e4c75911b51f1e00e8f9a8f7f18b4a0847b392525242198c63306611eb631991088e7318b4a23472d8ce24e1a387d25526611c3608591d28e17016478846eda02e41d40d1436586ca4452117c17302ee016c866410584c204b411781048dd7186c76446d58e8a4842365c277147d1a563bd8fd48ca3118c2f2956a8aa305a408141a5834a2f521bdc6830c1a07662a184bb1cc506965e78bd7034a2f042a88b9d0ec24bac008cbd7034a2f042a88b9d0bca26344c887270e6250c49298a0f0eea04fc4808907121222243de88b70b1a117434a86891bf21a142a185450a962e343288ad90292298c5e7835f0022369436285fb1eb22eac3e08649117100460d28bc117ae15445ce85e50e4e1dd448387bd179e0d7c3988a0f24a6242445b9431027e1a546fc8b8d120222242c6845d0d12150c3288ad90292298c0a1854b0a8a1a144c68991002217ec0e881d9175619247b287c51eb234b41f98f4c86bf0dec384871a8023150c22e87270eea242c42a8907119e1cbc04384b91a9a11f47ac86cd0d8e1f041af8717002210f2362cd33096e369234ac1a5178209a413a894b15b115465eb8753034a2f0434a8bab0ade154453185f51e0e2b6413a9001171a151c36094311e1618fc9b892628d8319ac3159207265a236234acbd7034a2f042ef87630eea240448487ff116e1b1456c86c1171a1a5492990a88d8306945e08bd70bbe1d8c3ba89010ffe242445b86c50d822b62362c1a517822f5c2ef8275296a1a24a8e863f0a8e2edc5048b8d0ae218ac0f384730b4604fc92e46c197ae533496a46af86f21a862a1871e8d2b2f5c3b181a51782177c3ba8909116e))) (q (q (ReplayFast.packedGroup 6 0x8ba7d8c9b127c93ebe0b490849f5b1a946724fab87020e0c0784eb981b63ae2702c7a504b240c2701c0dd01da0a2a277cb310f410d5633980f0869f18e4861859f0aea25520d9c34f03660d5470284e909de380a7d1d4351e4a199c901495592aa08ea7d0d4352ac23c92757c7591d5d3e7e3208f0a8a07058c31c87a9050a17fc11e86a30a06381a4afc4d312bd1abe35791aa9f3b07940f0827d034d3e6e05a92949f330e141b383690f4d002600682ed00121e8a7cbc2630ba9032e17b80ca9f2b50e4a004f9382de509a7c8c2e1006d3e3e17082ce9f1b1bfc6be4ee9869a0ef270fc6351dd102f608680bc8033006470f470b80321c2a6abc0191aad2cc600c8b309b1b00646c64ce580323392664c01919912f3e00c8bce9aab00646aa4d538032354a587c019161d112600c844891ef006447b4a65803229921b2c01906c922a600c88a88ff300643fc489d803222722d7c0190b5d13b600c84ec84a70064129418580320612139c01904e53e2600c919286bb00641ae4005803200127abc0191ead3dfe00c8f7e9f0f006496f406580320192007c019001d253e00c894e82a300640a8492580322492491c0191245048600c8120821300640844f85803250fa7c0c0192531256e00c895a9eab00647aa4f71803254027b6c0192a2d3dae00c94589ec70064a2a4b3b80322cea7afc0192755395600c8e549ebb00649514f5b80324d727acc01926813d4e00c8f969e3f006478f4f518032502a7a7c01928353d3600c91789e97006488a4f49803243ca7a3c01922093d1600c91189e870064838427f803209fa79ec01920c13cee00c8fe89e7300647e040f1803203c274ec0191d3900de00c80369d2f006474b4d238c7e348a79ac429203d3cce35894969e6310a49ef8f2d8a0a0f92512c3a108522892795ca13215d3c4618885189e1315942ed94829e0719744fa4ee980321ea49914edd856a52a2014c65d2a4a00a43114e578d4e1d9c72b4ed9a076188a76bd0dd235609a49be4ec7a9ee08da760c43b1bf13ac623186510e521cac8ac86b89d574e548414ea7856a3a0e09f908486db0c84aa0836d0f4137ae05a8b1d047612ec9f34a018bd2062a203c1ef1bd62804203465583de195273ec6ff016a0d226bec7bd241a1c6a201c3011d19033635484bd0ace118c6be80cd0fc2223420192ee83e712f486441f183e207cc7a04e71a11604fc134809b046939be01894ba9cdb1a9c98f4e698e961e743794e3b86224ee406447ed8032256c3f68d9a9c73510408683849c6b38cc20795269c671bec269879d0de938c64fa95630e92031a4d6c9ad27ad26de398814d136d031e31684d3018e54dc3114e2f8c521db45014e2d80323324a8380369c2718a432e87490e86187c37489e29c03284c3a74d2f8c7e4a2a516c3f90349284e00c8fcc9407006432e914f179e278a4fdc5f5218527a60aa89d493c7197487349d5803245ea4e7c62d1f95270e9ab923f019926de697858e936300641638f1f0d6233924d6ca7911cd269e21587130f41268e0c08d7e933319743d4869c92f719ac2e7496d808203f48754967861a18ec05a8967089a115c82749678032516401b840f28d5258e00c923913c60c346644955a8c608f24a3c7791d61250e23884a4927f00640b5936a834304ac0d0435586aa3802499c7270e62283a495c5650bd9035e06b83bc924f159c0c547bb8eb617063188fd0867b18ac85242958e0a4f5a09cc7150f3d039e7a287c129f9039630384dc81af1d342d1406f8e0a0692036c70327ad01ae3bc891680d302d437f834a804b0cf4446401980d601a4493802507e60fe400c896700da268c037894702c241ac0ed81e1056a0a142fd89b11266384c8f6406f803200941f9892707f2259c03689a300d601a410b806f0bae180c2fd8295134e384c0ed8565027e283a037c02507e6006449383f912ce01b44d182170352039406b806b00d250ec0f1813f052226dc3b080e71c5e269a036c60102d250ea00cc92700da01ac36a806f0032180ca4f87ba8033249c035806d0daa01bc01283f90ea60394034943b03c604fc134876f23360f9c3dd83a100320a144b6951b12861deca92825112f5039e2ed92fa804b249c036806b00d2009497b899907da270c36a806f0f76180c00c943b03c6170409f8ff712aa09a41d08139139e54943bd8251140501be037806b0bf6522a012c92700de01ac01289fb0bf64864716943b02c2198414a4025945a249c035806901ce175c300860313d224cc3ab8565004a24fc49581db214609a434a89ce927f01b4034837906fa0bec164896281cf28b449380e501ae01b403580692876078c09f816902c209a44f482910aca009407394c9087a258c1bc82c905f524ae4938025027e05842c791b91122215421e49279256249c1fd83f7293e2662493c92b127e0fe4a4f8926867b1a9c73740e780de01a442788890b22117425c855913aa118c50940258eba0394036806b083a0f844e1841f139e428c76a920f248e04fc0b081e7049e25544d689fb004a24cc989925c804b039c07280d7004a1ea40fb9055067a1e9437190989c5f1984a794e2d80d601a42fd81e2803301ac034801903c538ae0b794272aa100661428018925738ac1f983fb125538ae4e183f1127d38a631890ba9c4f18c434c4e258e0a) (ReplayFast.packedGroup 6 0x492e029804f10960bea924c6ff05922cf4443839d2492400c05992438696490c1a452499cfa01a4921c381064141ce83884df01da05f4839512b8e9a44aca925241889e11ee02d847a81ab03540708384a4731d342ba857323e73c7c1de4bf9a3e6363a4d4c15d13a9094e4d4825317f148d6786916708e238aa90bd0191e3e0efa0e3c39d2032071c7ad52158bae1a8c09952138f5223d27a3c42d08563d1a906d0a90e561d9490652118f5219744de88ed91da480a7b6cf5b1ed9483e1f98a9c95bf0fcc1034a0187e6468a27dc753122e230446b89010eea1ca43958765140253d49ab84fb14d6052456f4a018eca1cac5ff8a7514022b8a906c3b907760ad409f95150bda2ffa8c8cf0d232147d62b989d4a3e711dc23790191d2e54ca657c45d1bd52f266578bc8a33f18e48cf4f6d9eda00c44ea51f18f020d128f7c1691ce91a6e330869a9fcb17f47f251ed8476338c6c651eb8cd646128f4c5f72055479e2fe90cd219e15c43fb913108de137a8f1c03309bd27a64f490a2994f4a4c13181e2954b1974126495992b2329c2f48aa4a3bf151c93951a3a34617942f58a6c840f477c1038bfca3bf17942ef8bf8a3bb30a42f28c04a3b330042ed8c0e96c72d8c2f28b5ca3a717948e6c5db1749472613a8df89e473c8c80f4cd797fe176c6064cbd997a176c66b51c7978617945cf4e159c2a10628e2c1e50256078a8e0c5f3212946e680c83baa36f11cc28a51b388ee01642d251af9d2e16ec0b9803708de355a2ddc6010b3e18042dd87f8a35b09948d2c2630f453f6e33a8fda994b2ef42f28b98981717942ef8ca4840f176c605419b8412066c311874d1ca5066e1048624827b0ea42bd819b040e04f224dc49b08b540863b680f1204219d42e744eb89d619ac1764bf18e561d943b09451234a2fc21f5d35f07d546a63b29380a34b4e6c61651338ec244ca8d1ca730bd22ff28cfc16f26112d9e1f983f916cd466e9bf8b9a984b30942f28c009ccb0fcc6124a939cca2a4a206c40d04be464e0be83baa32305bc715918f8776462e23b846f1eb546269fa80871e0e461e0b1860122a215d47ce5167a2e20b341639166a30b13ac2bb8a49279d45ee23187e0a2f31d341cf940ea2e30ee41df816b1eb545ae59d87d28b9b099c13185cca2cf3d6c49f83baa2bf021c0b4860103ca078412b8290a1330e6c76a9099082545760b494dea2b709d434a4ee9873a3ba289dc051059d44e630090cca26b0fe458b4c778ef61ddc63b51338ec61d9460748218c522082872d0e5068920863a188208217042c1a35131a0e2430a53dc3f314f544ae32e840d240544a6087934ea24b17d42b786371286040e3fc810283ff3e8c0ff865d05d9448e398858ca2430fe45af4eff871a3bfa88dc0eb27ed4466764879e90431d2432e882113c506660cc83e4a22f013411e50c5a18a557288ac4312b05444e38884dca22304bc0ba510b80aa016411e5109816a08ea882ca370cca2f3a2bcc1970af1440e330869ea0a719ac82950ff9d2e167287eccc90c3d40a6821932d205132e621c871c9533562465c85eb153143ee098945ea1e7036c0778560a1db380c34f488387f2220a875c7f929ad321e2f285db190d43a662585df189d2bde98e8af6960f54bc2864aaf960e09b413a8aaea1cf077c0f08081249d43969a78346a1a703740768290a02f3bcc0974ca18ede10c433387a2953f405c54f8ca0a1a3434465185e3152943462f485db1541432e2318358a1930fe45c550bd829a17b285dc5eb0bbe2a8285cc3992a1a404677992da955b1804861901121992a4e55685e5152542962378f5ca14348fc35e509b87f24f02841c3f91751141628283e098e31dec6385073941214dc83844eb8aee13aa838c5710c5641b6109812d0c4941a63a4861ea0cf1d6c2b8874e996707bc96c43eb87d632ca832c19307c1109e21780f0884b109421380f0a0c7138c23a80b3260941862be857f09be53c4311501982e2406282ec63720b2167c2ce84710ff1416631b85731d2e1fe423c85a4a0af02ac0785055927e3c52827c28103c5412e8258a570bc62e4a825c5db0bd22962802c5712009411e0af8f58a07b099c0784cd1829206da2e3c2850b8d248631c874d1eb211dc4904ab3a07a33442f18ab2a07b17ac2ef8aa4a0770a2400750398bee021c1429520a05719845e750298cb24de280cc15d006d062e2b2818a946f180c3d48fcd1d3a28da501c6291405405e2f185db1525404623787f8a01b0e94a504bcf8f522f3a70fc7a90c6a180c70f8fcd1d39402e2149194a0130fec55d50058eb64eb47f04fff82b6355a7fbc3f9174d3ec63b784291f6216f27fac3f915a9274e2be89d298e31ddc6384ff187f22f2a7f7c7db2841207e2b2814d103e163a0e0c2cd03812f1e1fc8bc69fdb1e242ce4fe9825a05d27f3ce971285226e26880c084a717fc12945f18be2226a562c65915893f960b78f9323f53f8e05a863b047137ae31d8dea9dff0c0477f4fdd84ea3f5604e81269cf31d5473c4fcf8cee0bb2497c1ef0ad224ba77fc4bd0ad207bc77f86129f9b199c51e413b897a04ea7e2d1870c2524be49789aa9f87550c3d04a37946e03c2396c7a90e5a19744424fc18e9a434a7dec45d1d9d3ed63c4834a979f2f3c3cf4fb38c621ea42b890c32a4a197497c422faaa6)) (q (ReplayFast.packedGroup 6 0xfcc899912117e22c9c89985ad06061ddc1f9892d0ea642a446b88f1122a52a447388d1056a3b548b989810bb62c928b9c55908ba175c31986ff026e0ee4a55850b01663d6c228914b810e12e25f8d1330b5a1ddc1f98bf12243335c8544bf187e644cc2d687770ea61aa485488d711e2245447388d117d62fa48ec8b0918092fae2ed846317d526061f98980851b15941464b278b5a4d3418183f3125a2c9c5ad863317e230662fc8c018ab240ba5f8c77722421d8ca614b27a6aa2d922d6c303125a16b44d2c169284e535a2d6c303125a2d944d28b5b125a0c0c31885ff122a11742f885590b5a021c4d9c4b90dfe54bc28549a596ca17fc3bb8753122a23c422e88d1219a495425e852322de2d9a181c3f30eee1d4c8b9830311ae239c4d289b30bca2c9c612829523b926ce3bb914b22e61d4c46b890117e24acc4d2d14b22e60fcc3bb83030ea6235c4808bf1122e230473982b51daa23c4468898196462f741808c00860745cc8a5830307e61ddc4968753134a26cc61186a9122a4acc48885850ee6260444349b3925a0fcc181914b22e626942f292b313662fc459e897729aa221c480813f02ca2b8c5f187ff1ff23d6c10d8c18a5671ddca5490a9056a1cac1df92ad827e17b24d2c7770ea626945fe88f9167a25dca6a8887100a04fc0b28ae117ba3fe47ad821b17f545ce8a592ad0605452e8a59172a3131d8c2ef90a8a2970c0c1f982492296177c8c4514b96ca0c0c1f98777125a2454854845d0ec6452c8905189a00244828b9c77704924d3483fd2eb0ec22d9a5edc45d22e50c0e3a98777122e240c5ed830317e30fcc1ad918318590c0e18183f317b61ddc3a988f10f7a234435494a9122a0ad41dc838717de1dcc7568585184a47745848be897df2fc48544bdb8ea61ddc1f9892d06062f6c48b890311f220140b48f051c8241fc5718c2317de2ca45f193b7185a07bc8c193cb183141fea5482b52a3d39060b48b3c97b70c0c1f98777125a1d4c0b088f11052435483590a3070e0ad4a548be3167a2ca472084352859202e5ee8be117c63ac45ed435ba71e2ffa181d2b30eee0fcc3a9918911f220144968303115a0fe41248b5b16ca09d458b8915013a11741138601010e04fc0f290950b42078412b953086071ddc1f98753231223c446888f9114e20144968323115a0fe41248b5b16ca09d4a5489150096117489c860124aa12f483f8b6b1d1e0d6c14d8b5f05824254405813f103a3c6c1815189a3124ace1248b5b16ca3ac49a652b1a71229e2956c92d254f05a44c952a39202240c45f8296a54318fc9cc49998c5226624bdc5770eda25ea94fc6b90e6a164294dc5e50d111b6e2b286da995f35948e8813f195d4a6604b80930691464e3169052a09341248c9528f8c6e1542536c45d14d9452e2fa856f094913ae3b684ea981f17e41428635229507562ac86330f520cc434c8f2903aa1974607850ca3f71e6c31348098e8e550440487a099073c340b487eb038e4352640cc830bbe3202409d4b5102649728e9d1d31726177c5cb45ad8ab217fc31885a502ce058c04384b90b5a54bc0604a7782c64bb453b87f89f832f5c3a74f2faa5e12e2607cedb09712a062ff91fb03ca07842ba8281034d29de1d3830d14e3106456b824e94db0ad43574a698c820dea496c92d181d28ce3d4863101e6433c79084730ab215cc7138c1f0d463cbc764850c925b0fcc1fd8a7507f60fcc9478a3314da468c54e892d122a118c5358a5d8c66440a519c3f307f64a3c2eb8a7514ba2a049fa90b514661d4c5398275122a52a422e82b5219a425476a8a71027e09445344a5d87e60fec53a83f307f64fd453b928f14de177c53985d714ba2454522845d1f82221a540ca8127e929763e58a7a94af295c2f28a5ca52b1d149015291a3563954038528f87e64a3ca6c46af8d5e01a2600cc0528663002947c3f30eee42a41fd876114ed4a2e9f893d6a50f3bcc9875017a02e05d287dcf831e4614cc70190faa4ff17dc93f52858c6a440a93fce3d01c63c8a93cc5f324cf1d1c8bc848d1eb50d5633a8354981f0fcca6c4b259826303c14a8b24a4c730c459482951859498605480f094634da451851e99d2e0c348cc512b87f6552a7b8c0ef1ee1071e3a681c6a2071db48f449e9873627a287dc7a922053f363d48fcca0571d64a5f45c78bfe171a71ec76d2055258e71e89629d6317947584ee38bbe3b8a5ebc7472255165e2cb90fa955b2534556444d889a2f5a826c3671d6d1fee3b687fa80231ddc008421b8c5a086a650c7a9194135ee3a98d7a9013102c40447eb8ae61faa16fc75905bd396e207904c8b6f1dec2db47218eee396a14bc755052d09463bd8250818b02ac06244c18c5a13020dbc721036d451e1cc950c929f024c4a74f81a82e3e027b8c0e31ee11f768a387dc85a701041694e5f8eee397a1bfc75506fd0d8e316836298c751bc6314923a82e248a48fc6fd123d04862fb8120a1a34344aa44f938eb24e0a3dac0910f693e165b39502924b505c4924b05a82e3e1257bd5231f291b7673e86dd163928ee9868a3b04ee2c12518ca3115a52bd657b85e50bbe2bd2666c05b2005312e1f983fb14d12a060b78f93199929fe53f85db0bd22a0253fca7f0bc6312a92fc38105f5496e2fc87a9203e19844558263148d493e37f80ad2aed) (ReplayFast.packedGroup 6 0x1de473f4927a5ce249a9edc0b508da04da9e9ccc51682315c8de8c06a79f05245a053cb813a0cba9e4c46f20311fce37e87f2a78331fc58a8c3f1586331c2038cf2a77f2af465f8ceb18ea26ec5864fcb8c6e3f2a9dcc74b0779336e77484ab895612b466d8c1f89521a8a255c085095e12ac60f53ad87e230e260fcc1f05161a8a9d5c17126bd43fe0b890fea6974d2c9495239a472168a9d1cc3307e22af29cfd0a926b22a2a9cacc7506022d3a967d395189146168168ed12959114616682c90c6a1d343a3839f076e1144a2e86598cb22552862c6972189396672c82faa0870edc1648f25873e255498a945d0cb302ec06c8f24819718d40b0906b050a032a228c635294e410c32c916708a24b3c8c2539b840a18bc2be84db0c494e662318588a72b2fdc59c91bd1935435e48a8d0c8d8f1a9c36390d70d7530766628c1d18ad30be3a68c2e9ca33944740538f813211448b3458991e20d648a288c30b11090e8b386b104864be26dacdb514090206040828903c54e2618b92f888b7136c22d53879976331c2a38c84a70b01d412c8ca68ffb07bc3fe51d987e64762431c86306894e0e82d8356a60f245c983937ea6f31d343a3839f26f1447e166911ea7030efc1dc81650e9a1d1c3a592b8a6ff331464d944319bd4df61f9835aa2fb1bec80a917d0de14de63ae8e110132136c7b64e119c22084a95cc75d23ba1bec70552b187761d2c3a3874d0eba167c95887892572382a9bac94d26a2485a9b9c629266d4db63e381a2a6d7213ca644cdb866a3adc66d4ebb8ab21bec75d536987e230fa9b0c3f118554cf607580d926794d7e74b8bf8a6bb1a9c56e4fb5a0b612c417c8fb50b394d661f88bf6836706cc8fad35515e511c63a691f4838f11c40e3535598922fdc2448c8ca6a7036c172531587363d6c121931e95bb1d5498a4a75957a0fcc53a489b88e2226c56e5351806618ac26d8212870b03ac06c8384a69f50e47ec8414a68b0fec9a0c3f115d54cf61c28cda9ce739cc86d8d0c925f2b045208aa715562a2455e8a8b125e293a71bcafd18ae2d046428cb1184e02740f78e36a6774e9c2f65339954e2ad454d8abd157e1a4c5455333892212e2986cb57261a2b0a96bd3230eaa4b5c47888c321b6337467c864119dd2946a5684b88fcb1db438893fc8dd31d7433587e51992294426d86e926633d6c98753238ef21dec63352d791e2458496b88c3241b436c67a4caba41a54543bc893319554c7e3a592f91eb531863bc877b18c131963bc877b18c94c763ae85f32372499c799531796ea331c68490cb1939330668894a91a113256a548ecf192a436c2318cc080eb0e6c2098415062e438c03a81e293b7276c4f68a0d0bb227fa989d0f3097114f65aa8b131a0e337c662853d19354c3664e8cc7162a342429e8ce0a5bf434496f4f978e8e1d341338f96a0af11b47a992fb2a5e122c82b850ca5f70bdc25c49318bd6179449852f989a2405297bc6b10df14b6e96d8c9aa5e732ec6488cf5147e33e2977d0db15794b9e55f8cc30bce33e2436c86d1585249e5888abf1986249c67752e3993a34246878a3f198d4b7664e92dd1a124b862318cc6a5bf33bc6b28cc284df2c546638cf318fe2b0c1378cfea5bb331c9cb8cf2819b28e46638c3f1a1231fc6798d0f1a221da406652db998a343451f8d06a5af458467c4f578e961d3425c845b05b70b6c7ab51798e8e12cc24e9178a5ab40b42e852cb8eaa09420e6c5d5039a172a776ceed0066138a963c3cb0632491a95ccc350132112c8dc52b384620d0a8dccf5b23714ac6a1385a0a4c718dc28951dd813213447b6517d86de0c6a8b9c6f30dea0264509512180b644427b0cf151d493af689990a89d4b52cc0f04e41806600840ba4ccda0060efa641c757122530ee7b08e72986b016c02e83be838f071c4ea4c2f8e96116a613cca90302301a60ec3011681304608c856098070ee41dd80591d792fce1b4871497e3152c7a04be58ef617b25b5cccd077d2cb60a48a3f8d4e28fa562c7710bf2065c5624a338ede280a4d9c0870ab226ca0eac7a908e63c8451980f31d4a0752106cca10ede18a4593865d13c63b6429c84df005200cc1064b2788522862592c76f13c52b9e45f88d322fa52045b549fba0a648142678203006d24b6034916d235601c4151809700ba112c7c38f6b14924bca1efc1b721510c0e18183f30d160f7c1f98303184e24b46178b25254e300c2f28c352306194c480877b25622f921efc30307e62fcc1ef8ae7184e24b43a98c2f1d62300c5928169164e2cb45f8856f0bea27ec2d093fb183a11743be8ecf100e0ad49db800b29b92fc649683f3060630bc5928bf3184e3ac46018c112266177c78290a90ef62f92593cbf3184e3ac47208c0287bf0c0c1f9868b07e60c0c613892d164e30447838c030bca30bc59283df2a292c9e1f98303184e177c3b1877512022c9c5f9892d185e2c945f883cb12322f925f8c6ff016a320c36d8c02964f0fcc1818c3b184e24b45938c111e0e300c7588c2e964f151c3b185df0eea241c48487bd116e1c7c21d868889d7514c2754b2586064cea4c0c4350e3516b679480b70aba1a8a1b9c3730f410c0e4c083f3164e0c0c49685ad0eee1d4c46b88e724c6221ca6a925a93032c9c49694a9056a0c0c2d68ed524b60ee22d6c5ad0eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291448091830eea31dc39489170efa23044159027056a1aec6378d03169a100c6804a458ea622fc46b872f0ef61ddc63886bb18a60ad47418932947b06bc22889b58ea626d48c187750e521c9c3b1891719aa328c46086bb1d4e06da4dac7531202241c48488d70f7a22dc3bd8727136a310c6238c73166a18fc9f193d6936b1d4c48088d7136a1c9c3bd8bff18e526d63a9890111ae1dec48488b7073226d4499813f077a0ad453c8c4518d2472457749b5989e2bb48e48c4091f72864650865d164a18a4217907b1db123d6a9a8e3288a307041cc875d1e6639147b6435b8ede0e643ae8ca10cba2c948a78e130c523b646729209058e51fa0d7c75d060606bc52f839b06b650ac8b390d51e66483c228435b835e3b5416390a314be0d6c9d58451035e0e6c76a82c706060d6c52f82cd15d2428c538875d11ea3fa40ba841502623f247c1920e91eb11440d7839b1daa0b1c181835b14be0b3457490a314e20bf415a87530eba27a479991d911ea1de447888c31052436c65e83f31d1a2ca247ac3f317c511460d78ed5058e0d6c52f90a3275606bc76a82c706060d6c52f82cd15d2428c09f82b5073632aa0d7c35b0f520c0c3ae81af0c6a29d40658253232211442eb88f5241d11465398bee84a718d432e914f1492459c01a80211c59032e86a906b08a2032a0d7c35b0f522b942eb89b5035e29cc85a89a514f644ac3a983f307f6312c5478a4514de0bc40f7837d0ad2239ca5c871f0c7e150c71341af86b62b942eb87a90ea628f41298a7b241e1db43308f8305da1c0c47d81af11d5094e572835b06062b8412983f319ad2b863ae8ae084a72b943a9835b060628f42eb89111df6245c46088d711ce476404391b508ba094c37d86330ab21d96797850a84a7175c4da83f317c62fac1298be9164615a43b284e928c12f8e5fd85db181126d63d4865d0c522664501953d136a0cd470187451b1a5492572c35b15ca42d46118b2b94e63af2572c35b060628f45f78ebd0c6644f48814ae1a03e496c7998f8b223e3db251eca7318aa27be30189b58f5219743148a0310a628f43a2952521c605f48ab485197ae266450183bd0fff1d1481f952486b70c0c42887ff06b6090c53589b526fa1d4c48b88c107e6468c61289ef20d526d62eb877b0ca22fb4903938f1545090e31d8e5104851d965fd8bdd15c207bc309435b860621443ff835b17c61d949be8753122e23041f983032346309486d82b527011d961818ebd07ba1d4c46b89172152213c4588f010e561d843b29451228a02245728e65165626d461b8c2d18363594230846724e652d413a94952a2a050c2a2854b0c8a53241b082b71e812f8e181877b0e4e29cc1ee8bed17c6310e3ba84d322824a8c15a845d1dca45dc04f801f00a64ee48be4c3590e64ff47494beda1d2176c2f28c5a901712cc2568ee486b70c0c42887ff0ea630d462c8651122e1df4460880717de1dcc1f9835b184a202c3538bed26ae2fec5fe8ae1164607bc9db4bed97d24bac5f646518ef21dec3938c61189a310c3288c5e98b3214c2eb8a6b97de1dec53548538cd61db4429897b0f0646941764c35a2661d4c535877b11ae240456f877494d70fcc40547ff860621443ff8a6b0c7205bc8488e2b1e1a0eec61a904294d729ac18188510ffe4a9c8008a7318b23af2535c30310a229ac6358f0982d217d4781c3bf058e4ac2635c60102d2021c8af80d91ec129ce3bc877b07e62f7a535c30310a21d4c53d8c4b05e2239c1f983fb14e62914a328a6a98b30fcc1fd8a730bbe29ba62ac77b1895311e63494b515dd2f262b8862b02de41b23ffd19106062144614915d060621443ff85d71792433422e8c4b0ef6385c85d8e648fff0c0c42885710c5625343a9913322561dd44808909120622fc3ff88b7188e0bc414b845d247204fc1f9881317c1178e3bc877b1506178c62c472d8c621cb47d94c478ea6240446b877b17c530c61018f0d1c5605bc237918b23e530a631585f310a5308e2fe8fb298271de4398858f189930363bc8652980b19747098f03018e4a525f1c3f317c52ffe6238c6b0ca23152574c65d0c524dcc7164a758df63a82428c39b14be214486a916728563b5415a875d07363ccc099951514e92b8e100941e93030b341638a5f1c5611bc7af4019a112081400c874e90a30e6c52f8851083a1054851812d13aa3b54166875d07363ccc851813f1daa0ad420e841305fa10540f389811e0a2b8c1f98c2918262ba4602925d1e122002571c75d07363ccc5718adf2a292b8e1cd83f3165230345ff8e8d1e12209a4c0ca7b0736107420a90a314be104c18c8fe91daa0ad453a951514f2175c47393c921fe1e0c08287a50e06260244dca5f02e2406437d889a90a33b5415a936b0eba0e6c52f89e91e663c1476a82b507e6081ca8a82070736308c5948ae3186230345ff837d04ea1594a41885108794dae53a8a7b07e644ac1fd8a73148a09d453c936a94eb0fec53a540b9c621e544e7540587e2293aa00ce2319d54ff617e81e7078d4fee136827716154fde589926f19f9164e6b2859308c632328d8c56f128640648d842b194e20ac4127d3bd063a093a9f8ca1320cd0c76075831d15ad4f9e357845d23694f969eb8b4ea7c71c0c71152d188c64b449ab53e1957e33e4687948f19310636246818ca5cf) (q (ReplayFast.packedGroup 6 0x2a163288ebc8bc713ec0d681ab05923b542f1813314d5178e53f82f909f606b459e81ab06061bf4164838307020de41dc839f073a1d2c3a68ed5135e1d4c0b893752372462c59585d71566178c7ab952f11ae0f4437844fb835a29fc16483b90e961d1c59e81ab06061bf44d784fb02ca3db451e8fab0cce0a0490182f90c06329a27dc75d035a06ac18186fd0b820b241dc8bd71daa483c53984fa94ff06b40d583030dfa0b241a593830fe528f626b87110de1281e48f8053044913e628b84f893e7037499949e18b7225663c19560926f1bf443186f70de6008488949318f52407c2fb87e52041103683686710f061e8c2068626921b1d7485c482582e23f9c80c445588aa07322c0c76f098a3bcc7f745058a723b6222dc6b525390d762828414835f332422d41ad8b0206bc1ae9511035a175c1cc875d0ede243485a91810d4a2a5415a82c7059a24c48d888250d8240445478a3905d62b741f18a3b083a24da498d0b51c8a2a340bc8add126124de804875311ae213ca648f18926b28e47664931926e17ac503490d835e0e643b7858106ba243454a893105d655c2498c76f1de621fa486c581035e0d743b78399152a0b1c1668825005621fe1759420904b0e643ae8a87006646e22c0c1af15760d72228cecd19290d7622881af280e06bc1cc95690b0211440d681af073221fc1dc82b5058e20941ae8a39121a038c4988f2307f624d2486c1af035a0e641dc82c7056a1dbc2eb875d22ce355481686a5259a198456e8a9290ff16040d7876f08a21d7480b8f14904b29fc43f8a9f0a0e51244ac4581835e1dbc0d685d71e2e07044f98a8f035e06b42eb876f13e63c5c1cc84510eba2784412802d005e038c35a874f0b023c8c06f890c904b06bc0e08825146b00d47b641398cee04e2412c45113c228e40d781ad0bae1dbc4f981c1073227943ae8037089e40b454a82eb07ea0f9c1f1882504c63a7497d49f38732055451e83bc93cb1dbc2178f72904b175c3a98e99104a2cfa4f0c1af1e2e11440d685d70ea623ec22383eb13b62fb43bd89e103823c5c10d8f6c93c3245c460950f192911460d7845110cb219476a493b94be4e6c8b348658ede10a49ea4825810e0df42d884b888a306b40d783990eba114454a82b5058e0b341ae88651e6620948b3893b02f24d746e14825835e20940159146904b06bc0d682c7059a0d743b785d707321d746aa8f1f0e9206742e790970cc21e544124865835e06b42288a95058e0b341ae82b50bc62a7c9ae90d086bb1dbc2eb8a03026619ac2bb8e4506b920963b7875315322094549837d07f628d4432884f11ce4f5c3818c970f3e107431f843d04ea2a445548a8503de01ca432c2f11cfe1de45414451835e409c22882eb036911460d781ad0382114481382c71e2a055415a876f07321d74432802f02f227942c0874f0d4a2b744f08bb713e521963b785d70ea6219401b8a130f121bec5a882eb07c63bac37c87030f3a2f3c74c8b3f0ca2525251ec18f201a0ba40f049f7942621943a780351d8927964f285db13ed2196509803716a21bc437b8713063511460e08f170ede175c1cc875d06b611444ed9027058e26c46648155031e439c43249a9896e0bea22cceb705f506b60d681af07321d7422c8a5f21463c1452289a888b306bc3b781ad2a220e643ae8ab7152a0ad41638abb147a18ac2b8906715ca11648364ae5929a419c19e8ef31efd2ade5728ab7152a0ad451e49b5936a1aea572c1af035a2aee0b48f1495731d8c3b08cd4956f2a5416681af0ede06b4a888399129a18ac2b888d326a2057491c8e21208926d64618907136a1dd2550c9b521512a5681381ae950f1dbc509874f149b55c41708e9691a725349f841ad835e0e640d683b9058e3c5c3ae88d314be4154522c76f280e4f7c2148f331e59234e46981af073206b41dc82b51e2e28f6a8a8c6121521d8455b42438eba29d412148d3835e1dbc1cc81ad07720b1c78a816b02b23c5c3ae88f5143626d44694a1ba2fe116455149b58ec21d8c1fd8aa091a71dbc15a87751202234c4da83fb1576286c55b49fb9c8a27ea50dca87149a0aac55c49b58eea240445f8c170d76436c50d8fac91eb18bc1dc875d04a63a044d8472987321d7426084d3077a0b1c8be87490e86549c4fa905111ea52120d6c1af147a06b42de93df0416451a0d6ca3d035e06b43a98a451202460c3ba8ab70e521c9c3958add056a421409f83fb0bda2a52374ce251e4e423a201c6a70d9106b651e81af07321d7420181ad22fe19ac72286b3204e3c548a382cd1fd2554c202c7830dd106b620181af0ede28f41cc875d136a28646508b25229e0d6c709841d085e1c0c1668fef210a3a74168813f137a09a457284050ec61d840d68b4495cb1dd485489070e5e1dec49988cf0d92314251ec1af038228f48518155151f3b5452f83990eba3ec2537c8ef21b528f65478a3d14de06bc3a991830eea1ca439384050ec6291448b88e71182409c15a86bb169a4a2c66a4ae18bf238f2547ca3d035e1d4c522890094df06bc1cc8753148a24048c187750e521c9c3958763122e1df44608f01100e29bc09f83bd056a1aeca588cd494df163c57c8cad18a23fe465a4a45917e222446b872f0ef6318435d8ea7182528f60d781c1147a0d6e1ad88fa947b28f4201c1af0ea6) (ReplayFast.packedGroup 6 0x68c243828f26461d3420683730bae311c53e8a891897351c4884c479f6a044a1b9c911107e311c1b98a7c988f4fec9ac94e526c130b657681ad14de0e6409f8489073a30b2576c1ad264629bc1cf839903460e743a68b3d077e0ad495885d72a66121c9d188f111862fb496b4a6f95da29bc1dd8a97827e221c0d68ac307720b3454b8fe91806549414781330c0a4ce49fd8a3b02260df41798e76988b1dec5db4c418c0a0ad425992110ebe2b0c6bd85d70966181459689bd0cba1dec19a8e0511ae4e7c38188e71d3e4e649f24aed94de221c0d6875d129a310409f956502ba05c45438c23051e2be4520934115da4d62620ca6f0ae24d441de9045067929be1dd813f188206b49918d7b184a23e448b888f118229bc96f4c43a64635ec6128a8b1c6e47d447c93a708c64aaa620c3bb027e06b43ae815d02e23104543894192ae25044e88a17140a09b49654c418776221c1dc82c7035a04fc2448c2d894a55949d58c2c986f444c37b4c2d851e2bbc5204c2599b22af49df85dd197d2b0e55b8ac280074d8c15a81ad264635ec48b88c117d64d040018e9e983706b49d18b3f15ba11743538a2724712a2e5458abf153626fe2318e1690db3274663886d137e33ca60bcabd19d632fc54a85670bd929ae3d48a6a965b2a2463d8c4918ae31d45968af09827101499b4c09869a093a5f1cbe325b92ffe18e83cb1dbe2fbc1074bfb8efa17b442493d297df15ec9434bed97d609dc9068cf897d74bbc55f4be98aee19ac902906d02fa097c8cb907497c74bcc6bd88e914012aa69ff933b122232c46628c8519862324a3840cd950a03345548bd595422af259acb3514f92ede9ac90cb169b0fc46034a998cba1ea41148a9914f526ae5f38c33165e30844d58c3c966b2a241c68b3486ff4c8c6038cb11952330c65f8c5727a64bd41c6884906fd2d1635e91070d4e343259fcecf27452cd653e8a8b157e2a9c54d87690d4e15948bd4b2b9d7e29ea207c40f0f321be2594c30f10c52ad65618a8b157e2a9c5558ab5158215a43208bd486e73a4c54442e595162afc54d8a3f157907d617281f506e52c0e9fd8b0116162c0c2f092be96472d1c5a48b4b28324afa57cd405165d2bbe8fa828f26822bb69fd8fd495cb4d649a093fb1c9a398404e93ce805319743148e0320c200a430f91e329e114f613680030a7a32c45a08c8518ae4bd425e81ef013a3f12001c1490006129404e935495bf2b1c5898b110f962c3255bcb1504da4c32520ca4f151629047ee8ab4905b20b47ea4ab39a22327461f8ce116ae2c546798eff18fd2a7e6498d071a0a33d4382854711d50a3614693ff1af62a845548a9d21a248543b486a70a862a7c38288ea95534ffc6bd92db0d52235c48b89111522239c78088c9251a164c5848c84954332fc66c93a70bba17b254fd3ff19e231f497a838d1d592a663a29524952b32fc2f38cf4851b2a2c5538a9b15820a3455e4a938eee36a46d18d9b0e2e344209dcc9319d63364683813b19e92a4670b90d6950b1dec3bb8c7c819b32740668ce094ff4dfc3548d7b11ae244448a88e711924a345848af3190a33449cf4a7b85da09643d141c7834604cc0e34a73867a12b48614a6b9e46407c33080ed1fbd1e363a1878d0de113be21984ef05d907fe3d481ff2a4928ee59c8b53168228fc5a74a018efa43d442a882b293206224acca4f16722b1c5a094e3165a2d3a474c7790e5e1cc46468ceb25a232c2243c28f0eaa336451d8abd090e30ca435c8eb292a0622412d36915851fce18d8eeb01d603bc3898d0a8f9b5024792440d962a31fc2068ac28b9f327c28093c081f354d407c87a0896f1404971448992ae25044e889c709122812252cb37149e2cbc56384891691103661f848919e50d5e14781332672071e3028e08835b06b40d583030dfa26bc164840d07722cf40e381651eda477498f8357066e11b4617849d0a190d5e0e3808706ad071e0d684a5070210343e682c907720e7c3a3874d167a3b543ae81ab06061bf4750924f135e071c6668b6b098202cc1a484b70fe60d542e791791fae3f644ac85148fe704cc5398aa0896f181425984a106aa14342ea80f91fb21bb20e3c40d035a0b241dc839f073a2cf40d583030dfa26bc31b9217104a071c268886a894b10343e681ad05920ee43a68b3d03560c0c37e834b06ae02cc25884b7094a400a3e6c75d035a06ac18186fd1d420b2492789af0ca302d40348e7d07020c3c328893f09a211b458e46518c7647b48eb44fb806e09cc09585ce881b13ec0d681ab06061bf420682c907721d2c4d79171147a2cf40b5909120d604fc24692670bae12dc1ab83791f5619d47cb90750e0629ec38d88e711d2222448187750e56163ca284357835a06ac18182c906ae1fca27dc1ad03561d7418186fd081a2724164909120d604cc76a8a6a881b29fc0d682c907721d2c3a3874d167a06ac18186fd135e103427d81651eda28f47d586750f9913ee0d681ab05920c0c37e89af167a29fc1c08383081a13ec1dc87470e9a3b54542865110a619ac4f0c81b1fae3f644f04651940219445f74a85835a0b241dc839d167a06ac18186fd135e178e0b8931c89f70ee43a68930881b06b40d583030dfa0b2459e8a7f07721d2c3a3874d1daa26bc27d85e302ca05a47b68a3d1f562b7c54284db0819))) (q (ReplayFast.packedGroup 6 0x41b426a81a28d7f35ec48888c911ae239c96d916f1612389435f885c868704fc55485d706861cd611880b901b24a4a1a1d24310961e0417d83430702329c7e1453d8e8e1ea440481f510c61e24043925f08f50dfe0d682810006008c0b48a85027e0dfc6bd931711f2223c2e0865510d61c146628c9b19be1a4c67e437f80460a04001816902ca06b43ae837f07321dbc4f2820d19420d5c04386031d3a490425c902d1ed90dfe1408003004605a40d689ef06fd0a06001802302d206b429e82c902ca1bf443182fd03560a046bd87230ef6312c5fb8c15187230cc603869318550a0629e86fd110e1d2c1ce8003004605540b289af006e28f40d582c910c63a443a380870c060bec7d582810cce329c901453d8006008c0b2853d0e6a0d6c3b7839902aa05a40b281ad0eba1c8c3bd83731362409a39ac53d0006008c0b481ad027e27bc6bd87230ef623c448b88c31e02170432a90db056a05540b281ad02d227bc391877b06e6284c9bc83b88e4731ec62e8c4918ea31b43498c568d7f24ac645465599ba330c64c83c519f1170666c8cbf21b233d229ec003004605a40d6815502ca04fc3ae93231af614f41cc876f13ca0dcc50989f70e9e1e24762845708f6409c887931725ee1c0c435453d8a7a000c043802302d205940aa8d7b035a4c8c09f84e3122223c498b883f118616c486d886b0e06170415a933d0b9e45cc3c083b90e8e1d2c17694c50df1173e7488e588b8305940168a348b6331ec5888cef123630e229ec003004605a46bd81ad264604fc27184ef056a14f49ae928c8b034b8464e453da646143e47c88f1111e230c35e87350d4e164466144ef8c061ea404383b90e8e0e7499e81f51ff64a4c17d8081221a143c3d044e3a64631d45868c3319d6138c32a891089c731d420f8c3282eb35ec542891111e22324461813b02ea2d1209dcd071a12341409d94328957324c6838c75161a33ac09d81ef094b12f439140239e2a008a23dc603220911c69838911107e4b3c23193d288b7341c63a8c331c7e2d3a09dd3951a0d008e001813b004645746bd81ad150a2cf448888f1107e230c96793d3077e0ad41db846316890ede1db8c3286ff28e46bd8ab306fe2b7c488883f11924b3c4d583b708c64aa463d891b19dd0ede6838c75237a2d3a09dcf1502750dce4f68a2713ae26fc50b4343a1a62caa09dcb3d0006008c1df83bb059a1d2c9bc40d7992631d46848cf50ef6458a014c86b27ae1dec59b4023835a00a406b8b3d2646008c1df82b50275071e66e8cc30bb233e209dcd7b11e2230c09d8175a1b64a3209dcd7b0d7d035e00180d7010e424c1408ea481af180c0014029800626946354023992631d45868c3319ea33ac5a7809d0ff9000e06b800300461d741cc876f00522a5c8398b5120e100a60018023073205d2011c029000604ec0118133035a2a1409f882505ca29fc9d14149851e2902011c003035a00a406b813b051e008c2b8862b20e600d40ae817120e239542ce9523090e175c26a8a85104a052416488870e8e071c3c0886305fa0dca0e3c1f51352068e7d58bf30ce21e7a0a4c28f150a04fcab28a4102924d6209dc02901ae000c3148bd70cba453caa9813b1c82275209dc7a923cd00a659e80d7000606b45428029051e29cc099860527462cd45728811017e00740e34029967a035c00181ad0f522f5c01483bd1332479c62040d7835a000c0d181ab0686559409f80d7125e0a3c51c93fb02761d544888b0316462324093809d193a326462482ab19350d5e515895713a225944eb89cd14090d0e0d18399000605d63ae817483770bac2c041a381ae000c0d181bb027e28e40d6826d82664e8c5db8b348377068c06b800302ba548c09f828f147206b424493a3090e06ec1648471156a20948fa891111ae23c49fd88c911ce230c6238a911ce6175c35b94e519f22c2467e41bb827e55942528aef125d068e06b8003167a0a3c0d68af9125e4d049fd9359013a0efc9b181bb1c8e0fc461e830117cd05269d1875515f220941be90c707e2151c61540d781ae000c3ae814907321dbc2c082e10346390422d41a38eba05241cc800302eb16041759084829306b406b87a90006052409f834d1c82548c271847b02ea0b244438ccd1012014c027834306f216c20bacc25125e12948fa837f08c64e9c2c88891100e4d041369390829306b406b8003167a173c1bf892f1af628e456f88f90a7a09b40a4880526dd035e0d680d7110e2cf43a6839d027e25045fc40d780061d7438085c081a318c43d483bd01ae0e742554003835a29bc1cf839903462bb40018175009e3134537839f15da000c0ba804f0732068c0d68c4314de0e6400183b7073e2bb40ba804f00a60d5c068838307020de437e83491c821d743a58747224204fc0d181ad0f5213bc07684dd0b634c8c61285cf1af62a2c2d881b286af000c537839f15da05d40278399034606b41ab8c4d97ae310e147860502264ce21abca6f00060e641db839d073e2bb40ba804f267a4124029813f034606b4621400395da29bc1cf839903460e743a587470e9a06b43ae8b3d00062f5c708809909b600dc03f8356800729bc59e8aed0732000c1df4aed94de0e7c1ce874d26ea2bb2616c0d901ba3f3a576ca6f0e961d74576813f076e30b437e89370b820bf40d68399073e) (q (ReplayFast.packedGroup 6 0x436c55041b19af64c8c2878bd482930eec1df82cd0f9904068c8800380063b541668a5f058e040466490a307361d740e68149261e1db433581b1202e115435a41b18cd61db416682c70736297c3ae89b10416304a0a4c003214604040e68ed5058e0e6c4438149063a501c1668edf1fd2082c3ae81ad056a4d8c0f38d7b027e1c040fb808703624a4c1348cc115be08846f988010eee230468690db1a0d06c66bd813f0bae075c979824d15be4b6c3bb926e8293000c0808ed5059a0b1c52f8ae9039a33241cd888721461d740a489e902aa1ac426d8a8f13620b0c17e83170362437c8fd41b1835a000c851839b110e3b5415a936302920d0c09f81b1010e04048ce92931d6e0dfc5ba8281079b09ec5a5437f9bce10d46ed4343827e175c0eb824d050228ea161c419081e104a140c1b10e5e3a3441388c11e021aec2e0424d962a32744168b56829306b40018ed51af60e6c44390a3027e4d8c302828f0266052455b92f327f6369450041cd8202000c76a82cd058e0e6c52f875d0c5646e40e6876d17ea414a0e6c281039a000c8518f050736221c76a82cd02ba2a3c1638a5f237204043ae87012ab20b0c3c7879516a20932161ced50736221c76f81e7035a4d8c851934f027e05249fd8487051e0b1c84c924721e64fe41b78a9311f237c49a2428180063b5485182cd02ba0b1c52f91b90202284c9e490cd094206ba0e6c0031daa0b341638a5f26bd04060018ed5058e297c85182cd020209cc1cd8887049e29c409f9363035a1d74799930f0eda3db48dc8eef0dca3fa47c184150c7a1e2c3ca84fb0292175c9fd8be283670df475441018366040431e878900063b54163839b110e428c1278a71056a297c0d685bd039a27a40438603270a1ac403a8ffb252628f40408f4c839b35ec53882fd027e2b0c47488f11d3e20a499d8e8d0a0d06ce08080030736221c0d690a314e20bf476a813f056a06cc47481b19af606c447888f9251a230c44790db0b8106ce3ae80031daa0b1c1cd88872146093c2de810114e20c5c1668a5f035a3f4437286e70dc606cc4f48a370916155c332854083671ea409f8fe922221054216879b11d2221474f85d7267504060d680030736221c76a90a314e20bf4163813f059a297c782935f26c6052414782b50b7a14ec9b6848727f604043bc8d7f1b2a0f346104101a7f62c0c59183f102022fda0d8cd7b0a1e324c5868101169d068e78f9026805331ec588825119dd008e3aa8fb68007000c01181ab110e2cf43a6802910a619ac3b685fb13c100a60148023000606340d58a39110e0e743a68b3d05921db40d683730346021c0b28f6d091a073433986751f560bec74881f50f02218a0d1c1ad004606ac001802914d606346bd8a39167a04fc443839d0e961d34164876d0eba405c8908eed081a014c027917924962a7c921838115161e047e18fd90365063659e813f110e0b240d581ad2a3e05c424492788053008c443874b0e9a2cf416481ab00061db437e8937135e3a441858029010e05947b682fb091a0632014c0230dfa26bc0d588870e960b2449b8e910616000c3b68b3d005235ec0d69323027e0e7c1ce874d0eba39042068ad905f60de41c1835510363f6446b83d10dd906361c18355039900a61ce951f0bc5008e01481ad004605d415a9027035a00a454280231af62444464813b107e000c9e992cf08c6063409f83590bae214c70b85b0831b06b40148023218205d2098c76d03ea4cf417d82ed0ce62fcc87b87a0804706b40148023000630a41ab84ab0eaa24d4098813f02d255940a4818d204e0ad4739418d950a12ac3aa8911119220fc96783f1135504c62f9856f231e1682014c02300061d7401483991e663c54098816502aa0fd447e82e101be00da098c029004606b40988f152aca04fc1cc80030eba0d340a4818d22fe3914813914717d20b340968404831b35ec991826f182e249c46b88f911e2256435388e7111e230c74a81bf270e179c9ab8c90826300a4001875d07323ccc0d68abb230230a409886b3027e250480c4029835a06340018023034617ec429932306e635ec2718911107e16c435381b102aa059450988f11186235c473808715ba46d415a845d0b0200a4381828103c60654161878122e63db401a85ce85871db43cf87a10b8a4c4c219428190a61db486982c31e7e1e8446d86ac837f164c51d93871d2906c6043909322ae3ae475b8add056a0ef40df82fa8347000c0c68d7b00461db40d681a31c8a15dc42985d7165a1dec0d888f9027e559443e814925e64fec87a8189270e0fc49a2835917ee30fc27484f283631d741dd83bf0e960e7c70884db1e3d068e6bd9323124e138c70b8a8b1d3e0fc42318bf6831b000c3b681ad0eba3c242b78c290be604c409f815d02e2128c4a08a13091a4cc2098c5f31e05008e00187a9216a19840118a6b1e461fec2bc909d228d008e00190b5035a407c7c183750cc21ea43f28023073232842fb8a3326460dcc07881b11e2a451c60181312805008e001901f1f060dd433087a91f1622ac06c82630bee06344988a470af62752001c2810006008c0aa816902ca04fc0d68a8506fe06ac16488870e9a1d1c1ce8d7b06e600dc29e808711f223c444788c30b82195486d86a7236a160402583430c0e1afc2eb87352486212c3c0878905f6) (ReplayFast.packedGroup 6 0x339a0fbcca9196253b465d41cd98ae317486c8c6c836306bc2778028835f06b405d8d7b264623c43be88c310920efc0cfc2b502b905be58a8c7f193e30fc2228cf282bb16c40ae90db161905762d890db01f331d4619891b19d502ee01492a7000500a6001802901f2057405d83dd121902ee0ae80f9000606b43ae80bb056a05bc3198a7521f5057606680f980521dbc1cc8003035a1d7405d82b5058e0b3407c815d0e52086c47d86b50c0a36dc672415d9af64c8c6128ecd17d6436c63d8b11198633bc86889ba81f302ec01483990ede3c540ae887e8177409c014c003035a1d74014819f01760ad416382cd035e05bc316821b1d123d6c07c416f9af64c8c0d8822b124d02ee014876d000602ec31688530aee19ac2dc881a8177067c0d68003005206bc6bd9323017609bc493891711e223043de81b1236a11741df834d02de39043b6800327ae3a5438185430a1a06fc28a87810df644620dfc34d0eda1e0c0fa8fdb0f4233342198367009e0bea0d8cabd152a4efa0d7c5f70195067e01480cda002000a014c1ad000603344128af900521814099819f043636dc0d881af059a3d6c1dd41b1827e0d34a9184c1063e052460e8a9b184e399a0d7c003043618b41de874d073e3d6c109807f08ea017ca9784fd0971067e0d680cd005204cc99181af056a0efc09f933b1d3d00a60668003033e0ad416380290436253480c8e208053000c31b81ad27461d549918add18361a9c09f8aaf0051067e0018637035a033441293a315f20efc09f819f0ae22f2426990cf0bae2a143aa8e7f11f22b7c4588805102633e43e58cfc833f03341df8171027e06b49d18755104a2be424480d1835a4c8c3be884911f2201409f8003292a16c438283b9262a2b7c63e8cf11ff233f2066c1ad00061ea4068819f056a15640d7865d180a03320d7cd7b2646309476690db275a2faa0cfc00301a21ea4319855919b60efc1a68e4102de3aec286819f17ae0ee20cfc4e51d9243b20b7c8112786014c17d9353016d034600180d1059a17f40b780f281a3000c068817582e205be3d4863308e617f40ea85ad1d7505265428757122223244958cdd18ba0aac66f40f987ba086c06bc5770d6a4c3a05dd4e3017503364de8e03066a1c5470240cb8c66484a05dcb2f166e2b1c5a08a4f1692107c203404d9af602ea001c003009a428c0ac8ed5059a0b1c1cd90d5110e297c8b3875d0da629140cf80cb0eda09cc799902d079619842ea40cb809a0e6c44380030eba033406583ca819b000c026839b21aa1d744438a5f22ce291485181ad027e50ac49d80cd1af6428c09f8ed5056a2a7447488f111860fc45f540cd85ca0fc474f8c3317ee28fc61c404d8006035c59e816b027e221c1cf839d0e8e0b248488977035601340d68a85019a0dcc8b3814924ce12342eb91eb01f105269d18133176e4ce2066ca85027e1d1c3a686350f5229ac0ff8809019a0dcc2eb8501179e199c3328fab25660a3206bc04d000606b406b9511204e0ad40ba40d7835a01340a482b502ea035c8cf800281af052415a80d7035a0134001816f21aa1d348a8817482df06b40268a8500064e8c3aa9191026611c20a4c0d7009a000c1df83b920d605ac3a68747029205bc8b39267091a12b461791eb1dd905be0d68e451b6905260d6800321220efc09f906b009a2a141364101953226f206bc04d00061d74065c7011391013600180d703560b244438b3d12ee1bf409f816b135e000c8b3839d0e964244065804d035a499c24685d7095a06bc07cd2f305ca35ec9918c1704ee43d447c9387111e164a06bc00301f205640b58161009a1db406581ad0eba035c1cc90271e6623d41638db520a9035e00180f902b205ac0b080d7009a1db406581ad02920ee447a82b50201052606b800301f205840b5813f009a1d340a4862f1546529c26d91668293000c6bd81ad019601349918db511ae23e49338c1711ce223c2eb81bf10d903e6001804d07760e741cf83bf059a05bc0a487890eba1db43c1874d0e96382c07c91730e260ad478a80d7019606b4991810106e6459c51e916a82df18bc4ef866b1c5904066bd932311e2230c5f58e9f07e24f8486d8c3281af000c0b78e2b0c72052461894768197000c31a875d009a41f40d682530f5227243b68f830cc24c8c3f286fd0e261b7c1b981491f1204bc71e816b1f42431205dc8f12676230c66190db197d01360268101000606b405d81ab167a25dc0e640bb8202000c0d680bb07321dbc78b8f15204e04fc0b58159056a23d40d840bb809a040400181ad019643548358161223e1d1c3a5839d073e0ad40438d7b0e463e743bd8373122223c42eb9167107e230c06b87890f0618bc51e8c2d0fe602ec0fb917281af0e7c1ce87cd28ba38b40f3863f10e6035c86d8c3883ef1c4c59d941c8197013408081ad0196073609f813326724e8c62287228197013408081ad077e0ad499c93a30e464d645a6877b08c62cfa026c0030c6a1d7412989c90dfa05240ac804d02c20e641e784c4809b000c31a82530eba272437e814902b205ac09f87a9020206b406581cd07721d1c1ce8fa303ea013411c826914f619949918d7b06e609fc38987a1083a12dc74f88d72676213ca648506809b01341a082fa839b000c06581ad056a06c66bd932311e206c4461928d17d6)))) (q (q (ReplayFast.packedGroup 6 0xa41cd8a5f00ea39041a68c09277a082c4ea404d835a0064014839b00063c14026847301f204fc9a7848700b60ee415a8edf03ce23e448b880511822fb45f582212689016e14787771582337c61e86cb1345013600c80290736297c001804d058e01d480c824f099e2a92026c029000605d4005401980520e6c02690d50eba000c53a805b0c0a35ec31d8af70da6297c00c82cd00ea056479d8a132712415a03ad0a3005100661cd90d500b604cc3028a5f035a1d7400581d3027e05645098019020204cc47c933b1132301c54d8ca9197651cc658405b8736260485b404d8052535400186fb00520e6c52f875d00b627a488f91dd077200cc02689cf0f1a26c2026c0030052297c02d89e923ca1c0c1cd83b9056a0eec09f81ad0eba29d405d8d7b02261de402688f90efa23c42eb8b75111e215446180870b8201d486d841d194e2d4c13494c8822733cc5a489ad19d5016e0d6875d000600a453a80bb0736297c3028133214604fc9a78e41069a016c0808ed5056a013202dc62d09a6273c28c940b03360c5c4918f5300b63b92080c7791b0a30846658181155502ee3ae800300520e6c7e5847301f202ec1888f1114e103e652f800b0fd647542ba8f1e81771d747e5839b02e2226c060831909a629c2027c7050e4100a607c80030052044c08081ad02262a140278003005203e431d875d01760e6478b8f15204e04fc0b58d7b056a0b1c50d927f1ca2355448b86a52442305a05dc1ad0052044c54280f91af604ec05d906b056a04c205dc0f91af6000c014804f022629ac31d8e51035a2a1405d83bf027e05ac1dc839d13f6499c2eb8bfb1d3e159c0aa40bb81f235ec08981ad150a0ad448b89111182232405d8beb07e22cbc61c8c3f055630f2027c0f90052000c089804f020325dc924404f8eba00a40278399204e3c5c08981ba809f06b40898003005203e402781611d3e02ec09d813f150a059408088250266052457c41659d3e4e9c2f68a9d21a205761c6892882ab30841f88aaa82031564080404f835a000c0148113150a03e431d94091af60eec1df91670e9a0ad402784cf20de079c09d89171222230441f824d21b621cc61c413b876e211409d404f9af62a140278131922e230473941138052000c3ae8a75048618ec72882c912ee493c32840f9800648d401440d18ede4452065cb510a25013e9918d7b18ea341465f8c33076e341c9d38769071a3faa014c003035a1d7401481ab0592221c59e86ff0e960e7409f89af1d42013c06580d1223e3db46bd821b01f24c8c37f88f10efa230c42485b1236a117404385fb091a524c25c84d112e6490a07ccc75161a33ac67a80f921623fe2068c0290eba000c37f8ea1009e032c4438b3d059206ac6668b6b01660d248bc850d0a2a48240df40cb98520632027c0030dfe26bc59e813f035606b402792a7223e3db46bd821b2646245c3be81f711f1013e59e813f110e0e741c382c90356000c0d69523051e032c9248ccd0c0a04cc260804f02264c8c553892b1535032e0d681ab2746548c24380030dfe26bc19184e7075a160c80c843f043602ec991815d11e21df447c88c31092229c0d891b5009611a442f880f05820a6c20493231dea312c0f78aea81772f9c1f88a888053000c0d6875d005202ec3b6928f01960e6424281b50382065c17094b1027e05546bd80d1026209cc01b85fb25a904c64ab89ed13a228144898a0c81a318cc60c40cb817600a400181a302ca067c01481a302ca000c05d928f035a032c3b693231af60574478877d056a230c468884902de06bc3a6874b073a4ae422d85b1236a117404381310f021e0c06094ab01a212ec8b78b54835f06b4014800301764a3c6bd88ef02b9068e014800301764a3c0d68d7b077e0ad4166815d033f18b410d8e891ed9057699188f10efa230c424815c819717e406540bb805202ec0e083990ede000c0d6819f04360d6c129813f02aa05a40d7877b034627fc4f689db125506be4e88af1166e31fc63681cd006e09d444882e110aa0f8c20e94c8833f02ec1cc89e50ede00a400181ad2646094c0b48d7b11e223e446188a704da0ad4126819f035e436c0d8419f8c66067a136d0270175094e78a80ba83632c4466e8cef29da33e20d7cb0d19d63364a768cf4833f067c86d8a2708f5067e50b847a8177067c15a80030176086c01481ad035e05540b48f1f229e27443bd8252835f067c16682c7056a000c05d862d035a06bc0d882530ef62a144e88af118ea315c62e8c6d09a6332453c85d91a46187a129cd7b11e2230c126877d1092094c13690db1a1d09b686d8b1118722d4c67c841f06fa456a129cc33186a116a126cc7b21b631d20d8c0bb22ba00a20d7c19f059a0b1c05d8029229e3324a9290e30c06455a0cfc029077e05540b2813f00064a9c05d81ad033e06bc3bd8a8513a22cdc63f81cd0df6134c509888d0de21ef403641af9af623c448b877d0f7a3c0442a8849042607340d781b119c2436467f41b1836209d486c8b47182a107ca6441b199f22d2c6158295186a33f20d7cc07186a4f4a0cfc0290c06214205dc1ad264602ec6bd88f10efa06bc4618849033d06be0d7813f035a02ec6bd9323122e23e43be81b103ef3c044538849039a07dc109cafd1602436458541f783ee07fc48981ef10e630aa0ffcccb21b2) (q (ReplayFast.packedGroup 6 0x2e005851907f20eec127c0030f5232843b78753066a15545cd8b9312ea180c0438a33173e2e543bc85690912235c4888e6b08ba239c46483872a1627940d2847b1d3a109c3c3824e8aab000c23184e30bae176c5198ba309122ea21ddc003032e17e404085f9032e2b143a983bb0ee632843d48f35203e3e0c330891d085e1c0c9b8857911ae1b5423e87fb11960b4407886cf13150eee2718b9b12ea1d846508f8303460eea213cca10ede068c3cf8c970cca109a005c5190ea6000c44183fb09c6175c1ad8a331e6a426c0058158884b118c2c8401d8742089448f8a1f214e4784212801d04be083caab8bab0cb61364834410588521dbc1d093ef212a1e0c08241118eb62a34214876f074218c465090b50f52480c2fe8665192e269c0b794ad03463a7408884b88a831d6c2b888211f8114661fc80030a32092441a8eb1269a4f1418183f3115a25ac13a80870a4613bc2ef85070ade25443058a130eda12dc2a086fd051a2ca41d5454180064f14124883507e622b413a86010a4613bc2ef85070ade182c2a3896b162e02fc1be809d0a82358c6b88d5d022e3dc42b045418a8e000c9e28601010e0c0c3a988f92312431c8ba887d0a0e0de422e84f3212a0bec9f784bb161e3a44558453d95a244e4566453b972e44e45d8451987f2000c1f7d3c50a3217fc3188835216a3f342e48081010e2a04949813f02ce055c1348b6707e64f1431885ff1f9a160c1818753115a25ac0d191af16d22c5c04e82271002201c460877d236a1de422e83ee8a33000c41a934d09c6176c28c850787f2141a28cc4e30bae000c28c87791c5e495228cc0030ea605645b3450787e62d7a1f7cb5d24362d82103c3ef040d1406381855489f319bc26c84f889f72b347588aca89ef0af4a8a44ef8ea653946fc87271125138e231826e89bb15a42db44d586e20bea262c6310eb6000c6c785a50e8a1d342ba94ad02e601fc25c449f8d66127a260c57126a112de3ad941489571ac451e44a38d624be20f8c5731285023604681f0894301844b6448b8ef252e2244c755178107e63aa81f8890f008483144718c763e6a0c5c5dd031511a60018fe088b71d5472b40c58c76031222ac09712cd112e2058e68888b1dec70b443f9c6a38c2212c10d129d08be315822f218508fe11f8676881f101c5c7440d85e22dba204c6fd206a360448781fb0a8e0de4381834b16d2026c057908b09ee3a5c25d845d0de255440ad8a12851b0c4448f828d140e0074010833d08121d2c98d8a1e881303245d584dc880f2f0c7588b9e8107157c0418b88880b17e481443f187f250921e8c3f917350f3e72a90fc877f10bc1719100877b02bc74243bb863e42a21dcc3f924a50ede64485df191d0e7e21489250b7902e602980b8873b18ac614866b20a64eec8cb92d2873315bc2fa8d5286ff0b845054373891e1092137c75304de24043ba872728ad09be444826e86b70fe4825434d82961ddc57d8932829742a41ef876102950d0e854877714590d063d48f230cc21fec2bc43358ec61d84841431f87f250c218ec5fd02dd0b960bd81e4859b44c486190cd089641ca164c3db05f50b1e2568c1e85871de43bd8bde85830c647af42b1896212b40f291c524750a6e32f900e851b247c02b82248503098407841a783ca078412b81a684df448c46b426da1a6077a05cc8630172036c19042538c521882127c0dd14a106ae0d5895500aa1962126cf530a29090e4088f292a41084e62484bd18cd074e0e9874e83ef00b401786b4839b07343cf41d58ede03ac2188fc283a70acc74b41cd81b250320e0c629220506fe82d870d03b906ee6498ceb097a341a0dac1a30de906c618b80f0820b105408287a2835f3b2c81b41ad98da315c2ec8c5c83570b54a2e41a38e261c44078419f855e0db20cdcd7d11e106363bc815883031dec8c441758bfa07520b8c56d1dcd05be74e86a280eb01d464840cd819a301a0b2d32f197d0586269862d2a4e188c3a48791048d03360668c1482b3118c95441558ad239aa0a4c641083e211a09dc5471dc504c60988c150ece30e2098c7690ed63372089c021204504066678cb681f3337c67e85d91989035e4cc87ff140503362ec8c2a8177176460340758bb2322a02dc7790ef62cca026cb0b15fa176458040299976118c64840198c762882005c7790ef62a0a001c02910ca00a41cd88870006013431d80190052002c93f83ca80170e6c86a863b14be1d7437d8a751e660a640058f1f1e762b8a005ca5f0016074c0ac893f258e0c643c99172809b00a4a6a80190eda00a41cd8a5f00061d7402689e907763ccca4b8bf523260ac2026c0190052013402d876d0736297c001875d17de01d405d82c71e3e2ffc5fa919281770e6c3ae800b1dd2390406b8c0880eb18cc87d405b835a006400183dd00b61de40aa405b80321d74026805b056a06b40018a7507ba35ec48b88c11e022fac03a813f1d3e0fc40aa8d791855016e76a8028809b033400cc0290736221c014839b009a43540d680190006009c9d1404d80520e6c443801900520e6c0d6804d00b60eec1dc813f056a3b7c0f380bb0eee341c6628d0d19be33f486d923f21b102ee6bd88f9122e223c46085c1042649bc86d8cf880b70064014839b14be000c319805b13d20eec01a824f0cba274a02dc04d0032) (ReplayFast.packedGroup 6 0x11a22d8c201083116be26880368b5b07c431d84731e4203cc2d6816d1cfa0c3c74b45ad858a0b2c7ff88a88a2f1d6c37d857112be134c97e952713ea080c50982470f2e382a0b0c6fb0c76058485f851682c308140b04101981604022c9c55b1e3915ee29c85370f3d15e60c292308adb4bc4a2f93048a7b12b4985453b81e23d4ca224519a3ca43c418c80368a2f134c39244fb94ae17a42f58b9689df117490e44058346476a161c4051ed503a6207890f170102065d28b9701d22e1a00ec01d0006020412482c30bca177c277934c85870fcc00e82c30102000c12493f52002141c3b18775121222dc4a5850724aa547413a88ac85870fcc001934d0606007416184fb081a3e1415a89dc89f7000c181801d226a09bca8a845d057a148c27d942f0eea4f3448392550a031ef40d844fb800644d4a8a82bd060600741ee925523524f32161c003010209249a68303003a13ec161907e8103000c9fa8303003a18cc28085d71f9a145c85a85c9010218cc23989931d7626cc9e845178c66000c9fa8303269a44f42ed8ae10a0d140600e8303180a000c92a863327ea44f457085070ec64f32249c6fb0346124a27dc3dd22663af43bd87311172283c5ee44efa002141a0c6c18d1cd5127e2ff86a2887f05341da41b189a618b437d8ee522ee52ac2a1810f0e321c0c71185170dea19bc0d8440d8df60c4411280b3015a128c0498f51160a2b5c7a381a3099a1bd2203c6a71f25101618c8b0487df0c64538439d8ab218cc2398e290bfa363c6ac86a32aea3ca4286439781660d2a173c75511ae29e448e82bd00b50a76059847522ed083626980c91c761d2421f401d80062d6c1fc83f312d64fd4181800b056a29e4a8a88e707de09245b185df0eb6141c043856f12a2182c50985230a8e07ec74a8703162e0b1485788a907563cca005c00300162164001801d001608341fc8ba7177a219c2ef8396841b002c173829d003a1d4c1fc8ad5174e06943d4820d176615a47598cb30c7e4cd45bc42e780160a7400e83f909fe2e9c3b182e721521de43bd839c85cf261c2ed82e717310e765d98b2716f10dce1d3849e85cf18c42aa401d80060fe41738303003a002c3a981a50eee0dcc5de886709fe254c31f8f0b0a8e2f2a1b9c5bf09fd0b9e1fc800b003a261c14e82e709fd0a760058b64803b002c00e83f90739007600e830300161d4c1fc84ff15aa261c5cc81a5032e17e420280811766159c7598cb30c7e2de42bc83732939007600583f9073a0fe40058ad516ca0a743a98ac517661de43be8807296223f409f8269044e3c6c04e8b79003a2c7a1cecbbd10ce32941cbc4ef17950c1617083f485cf1f9c2b794b10c1612340ab88f6853b002c27f40b9832e17e404087a9084d022e05c92428017002c81385188017002c52a85190ea6022c14e8087066a1dbc1fc8acb170e2e0c5c582750bbe1a9c8c192ff1202241c485863f119e215420683a125a6140427d41d19a9a0744362429d8116002c4b88a550a3217ec04388fd29623ae48698447073a0fe45c08b8717162e142f28c0c8117002c4b88a550a32022c31880870ede1ea42b6408b8116002c52a85190c060cd451983f917022e0c5c282718bb64f32045c00b14aa14642df800b14aa14640cb85f9010223f404594b0831b0ebc56e408ba98e16bc00d802b02f5002e28c90270116002c28c875307f2063418285d7080e1d6c13885df12f21dbc14e87790ef61ddc5d18b73034a15c41d093010c16380214ec76f17522b3c13a808711ae244495488b111ce23245d6854703f6542c4878e95034a0de42408b1b05f610c4214842f05ce1bf40f1834b21a63d0a138c75b0b061dcc1fc898515a62e943b782710ef21dec3bb8bb10a762ddc0d2857108ee0e849808e0084e31dbc5df86a7010e25fc4c183c10ea6235c48892a915ba213c46588e71df6117429d85691d5a0e1c5e1835f053a16ac326864b01ee0b448df84fb102a09c47b2429d853a183424585b703da0e5a27dc2fb267e0f8a1cbc3970f69101e2038eb10bbe2e4a203d1cd172d0c1600583f9031a022c2718305080e138c1fc84fb0ef21c9c327845d227214f45dc827509dd13ee19a90a8880f2e943b190a90c9e1de422e853a860b138c1fc8b97159a09d4203418d8a32002c045808711fa3ae486980df060a1464045800b296204fc47e82690af617ec1fc8753088e466c0c68eb109f62e541288a2516e106365cb818d176115ee04583f909c6002c28c808711fa3ae486980df0af60c163f3895311b212347a58305073115ee47e8269172e101e2778406873b1f9c4a9895102ce12347a58111860a00da045c519204e022a071c56f2302167435289388117002c28c886907f20fc45188eb11106426c045942309de2062045c3f907f61d4c2f9839d14b61de43be92a9100e117484a8105027e3fe48fe400b8a32002c0888faf0b7e1dbc2a087a907f206a431880870aae11ec4bc8753012a00bc04980e3151a262c4b7894512fa2654248817905e207bc2b4865311ce122c1af85ab0c9a192c721808b1c1d15b623d8557885e0b8c64b836905f515563d4876f08f6036c213411180161464001876f0a8242d43b787b310d218c43a983fb07f2296452d85690ef224442fe8efb179e426c31f92a91b1616dc22e8a2d0222294a1ddc5f90d35))) (q (ReplayFast.packedGroup 6 0x22fc85687bd14da436a094c6ff0c7652c447e815302be09f41418129005a52ac25492908437000c10d8635207228a4881421b80060dfc00194b111fa04fc0af827d050604a44b883f90436262c51f8974825317ec0cb8129298e03c210dc9850bca25d2094c89d091a04a2074c05f0032000c07483351106206484d835b1d561dd435389b514aa240448382b5117e1ef49f340e9810e017c07486030c6a454c14291c503ca057c10d80e901de017a074c00307f20cd404381a900be00641918755005e1dd448180e909ce02d429e8917058f35d414d8d4c81d30cd4040c02f0eea242445b89070f7a24044448755010203a47558f770ef21dec5c2900b16dd03a62078b811d8203a210dc6ff016a15649ed89b31d8608e49488fd304363d6450e86ea81df021c3018285238a454c31a87a91c3e155451985c9058e03bc2ab89e509c2127461788a885ef42a4a8a83b312650a761ae829c80bf017c17b831306bb18cc2fb8c008627017c17b86ff0032000c3aa829d11061ecc84d83f10ec217943ba8901215a0bc4a8a845d056a493c43c83a127be16f44f282090c5a14ea14ec6ff000623f4a5880df21a60a5c17782eb06960d1492792651e9a2d0a14bc8fd010e0d3c8808f4505f504de37f829705c60c4a02fc05f00060bdc00c829d05c618cc19a86ff0f5204dc189c7a90ede1564319860308f628cc34c8093227a0c4a14ec05f05ee00643198003066a1bfc3d48297026f220c3d9881921360d6c3ba8901120e42b43de845d026e1ba4056842714590a5e65087a90ede156431986ff0c06021c806833113661a64144846d0cca086c2ab81851e863b0a10dc6ff058a3e1c45480931d85017e001833505ee00640178775120e233ca8a82b500be206484d86a70ede0a5c19f82d104361b24206870514590a5e001876f067e086c1d0842906b9017e3b7805f010e000c19a801905ee1bfc18f82ef05c60b8410d8a8d039e4f7c2de924f06963d4c078820b01661efc768421b805e1dd448488b7120222fc48190a9052e0d0c3bd845d07f224744b78b7704362bfc14e857f006d0c7e3b7800305f60de418f836d8852488a18fc02f0eea241c3de8901117e240c854829706861dec22e83f9123a2df43508ee480bf000c00c805e85ef006400582f505d60bdc00582b500060e5c18f834f21361a9c79a83f4863f000c19a831f110629541ad8eaa863f0e5c001800b058a0c7c4b8824f87f2093a18fc60300160db4301800b056a28cc2aa831f0eaa11421b6c6290f061e243b785bd201a48040f28289084e0db487243978006002c095834f06ff220c52a8eb107e10d3e3b8800329624034900412b8016017e15a9515005f0fe48e94019825618e401786ff0a7a11cc0f890cf295616b400c402f825600bc02f407f812e237a02fc22f00061fd440c909b14aa1a9c3b083f10a8e017c2eb85f30eea26d44808907056a21dc3de84091c4a28b202fc05f0c72000c08483a305c20b144c68a2d0e0a01fc08a84ef067d01fe3a287430b3a0acc22e82fd11a9017e05782cb00fe11dc0b6805e867f00c41d182e1284104268528108845f18e404393eb0c0245440b1847708de1d243a6857528123d7445482e105660bec8f4911d069d074e790899f01e5068623991390341066674b85ba8257000c09586370dfe400419a81991296433c40c909b0bae202c2598775145a24043828ae68333066409541a18dfe18dc23994ab010e18044c9859d03e2055c3a4874d20b222a4170837f05f60cfc98241998dfe18dc23994ab0eb6000c3b781a11032426c0e985d70966142c28a84bb015a02cc8478a2d099a13447ac89e5150e03c4218819883a706843b786ff0c6e11cca5590010eb6000c2ce81f101e61d243a685751fde05cc45482ef072d06863b786ff0c6e11cca55875b010e18044c9859d03e2055c0b387490e9a4164454837f05c2074c982833705f504ae001800b056a0b1416582eb034225343158aad235e426c1d2876121b6230c48387750bae430c117812b07c21e6c1f341a18006002c17582cb056a00bc0d083b721361a9c2de83f595ba1dec43c43b78fce23f41fa848d01be3d620d0c00300160ad40179515034207361fc94228343000c017800b056a52a4a8a8a2d0dfa175c53c88e70ede068417582f505960b143ad900d09620edc25491290b3a54243c180971c023d642558c2f0ac248240e644b180160ad400194a90ede180416582c50eb629e4a8a88e7145a1bf41db92fb08ba11bc7678037073e05e21dbc33508fa174c8c2874b0de21c0c36383b707f22f440fd8bbe834315d42b985ce805f17f4001802f03421ecc40c909b0baa1174258847708de24847ae82e1058a0bec4c68379145a1c148fb91b48bab06846c78d590e8a1d243a685750ae605b47c895708343021c2e3402f8bfa0684519802e834317f43188003200211cc79080f3026e26cc426402f8baa002c175800b05960b1400185fd216a1ea47148665005e328485a876f0c621d6c8d78e970fb64034a9981a1299500be15a802f151a05e42488fbd25f517562fe8003095215646c78d59219a1d143a4874d0aea15cc2e793eb02da1ecc52645cf8006002c15a88a9151a05e456e86a71f51172631a82851f710d3e3008163069d171637d84d108da398a2dfc63b016249622dcc2cf1cde) (q (ReplayFast.packedGroup 6 0xf5417d41cf8ede2ab40e783a305c2234c1f184291509093e04386010006430c0f281e121a6095c1488119031e4b240e4845d08de11dc028803726464ffc18c9006841f1d5447888c321b601645e941cf800644e422e80508393168474584b880a31d5402892a916a5016e117805a82f70af422d417996962ce40c48b57131e1a1a02dc0190c2a016c15a876f02c618e43ad86010b3e16943a6857508ba3dfc76782a327ba4c8a02dc1630c7218042d2805b08ee0422028c755273a4aa45e940198032014400187b280330064028801b005a000c167802b02f2072479b81cf0bb6566481c817b2961073e4ae801b005a0b3c049809701aa180c72741c9a2a6002c80091530016021c239808082f3000c02889f103923cdc2f2805100060724015801b02f205eca5889f11e6e3ac44b88099012609bc22e850d0a8656643b18ee305ee0d0c8bb897c82f3014400189f103923cdc75889710032073c1079599144a05e4975872b11ba17b2107c63b0ec61dd448088891bee04fca0441cf8c7627c404c8097012a3a1c1e3959907960ee48c441c980a227c400c801b005a0b3c4a687f500160724480820f0bbe073a107c7750ec6073e8009598839300640288a8d05cd06063aa8f688297321c640412989a63b948bb917d003e027a093c2191ef104765e18b7d03022eb202cc7550e6d014600180510032016408e81270252220c1fc83fb1486052c2eb81c90c6638f20e6c5590c661bec2858ebb0976026c4a392a1044d072644188690016295415a8fbb26c602742318d6b1d9d052e2718a5d14a904a612e8e7502e600c416783b6824f016402883f907f629643b1812706b6014402c811d07f20fec52c8763024e175c43487550c621dbc3968bcf14b618fc2b485b70b7a294a093d0a90ef21dec52d8b2714a5047602c8051024e4a141fc83fb06b60472093c059216a0fe402883fb00b204742eb85d508de11dc7ae876f067d047652c876321521dec07b8a5280b301441f8811d051e006402c877107f20fec5188127110613ec7588a5502960d343bc83dd14b5049e1fc83fb148621a43ad856f2002002c52a9363013a049c234813f08ee470208ec05107f20fec0948a5b0ef2047427d81cc823b016431c811c82530fe402881c909f6402c09481cd8ca6426a0e4c62f00b2047690e930908ba11bc23b815b122a23dc516405980a2016414781cd07f20fec5188a590ec642a4a8a87790eee369415a8a5b145a202c00540f78ede0e84798405980a20fe41fd81cd14b21d8c3ba890112061d54035891914b6402c52940518006014402c80f70c662b8207bc11d00320164074812b00a2065c1fc88fd296217ec75c90d3027e0a5c168848503921dcc8cd91c7144a0b9c18d88cb01ee100c23e87030e0a46ec87881a48393072449983de83932e5460683d08357065c3b894b10bf6054c0af803704e612342e8412b87460c12028c01900b203a40cb811d00160ad4a8a85d700a23e3c1a7411d80b2044e0cb83bf11fa17eca638b3a81d340042b785f51e0e1d6c0cb87710016014423440598006016205bc76f13ca11ea040c5590c0618cc3b284b90f02298ca9783310d321434089938c80b3021c02c83f90ede020431987a90aaa11ec0d28edd0aad020619a8081005e0fe405b93b1034902de00c808107f200bc19a87751202545402c89070f7a02dc85686b708ba0ad447f8ef7119e1dbc0438755007203a4168811d0d921c0c46b82e70ef21cc41d0842925a62e8c69783e4823b450c5da40e9856a0c7a01cc6fb0ede021c31684d31dca45dc2ad803905c60b8429d81930862073ca42917c807300e417d40b7917e0fe41e88b19257a46d414a8e9508ba06942a18ee525ce2e5201cc10d1c7240cc01c40818032020402c86370c02264c239808720ba07c4790816705c21d2482f86d5032602fc81980b705f60ad415183650df643c41ba824c817f03742ad93328103533402cc00300b2020405f800b056a180c3b78a03049e432435383f915ba1de45c240bf80b2020400c82850c06021c0f2815f0ede1ea470f8a030aae27943a085b88103000c095833507f2020202cc059003202fc00586310bfe46cc0cc83a305420d7205fc631050a058c88b85c680b32aec02c405b8c02021c170805b05f501768b986f70a72003a02dc16321660794826905e80b3006402d82b500b1016e00581630c724fac8a8861528ee11bc23b87490e9a15d474b865905c20acc16083ca80b3021c300801905ea0bac02c80e903c2079486187c700b618e48a881ab0852417a02dc2690032083c86982910232016c010805d09224bea02dca79109e0b3c01a83a31dc2124425c876f08ba0f8c767841d18ca532402d405982c6006453c88e706ca545402c82cf05460a9c1d18035017e18043b7805f27ba40141f3870b05ba072437c8703034604742a18719231a31942ef8add0d4e33da1dbd00100150e5e04b8093068d0dfe77281a486cb52a4516435d8ede11ec21783e2833318c40cc431386ca3d14a4e421b889218ac3f385bd091a00dc74b821a845f5334117421b874a063c0ab80d11a65085636d877483bf02bc0af807d042a076a094c77b23f903a60c981df04b20f8202fc43120c90066074805f0032000c10d863b0252220c3d9881921360c4c88183f0862717948c18901120e) (ReplayFast.packedGroup 6 0x1d545e98cdd038e02243bd877718f6132468640898aca24ac85e813f1dae2c4202ac4e7000600645d089e713d632a46618193008f1a9c3b38add00960ae41d78e6b0ad605c201cc00300b600a408d8019027200e45e28cf919a62d2c35385650ece0af486d88bd118e40ac4158c6d1d1a0bf49ee40398032000c02d8029020e117408d81390352011c3bc877b011204440088bbb16fe00e477291772016015404f41118e66021c22e81a90222436c53c88c711ce20dc21f877b0ef204945a48b3720162b1a092c72f06fa3a54120901d1a7e0bd469b41118eee1de415a82bd169200e45aa40898e661dec3bc8bd319ba071c9b28cef18f6207c8058b10808f119c230800300321d541e088f9122e223c460804721b602244cd83fd132e2c840b38baf10720adc2b2876712561eac0928e6a81130af41d98110808f1d54478882908ce118422e808917a6288c66e81c716a64d942b2892b217a0df4746814516220ccc17e863b27ba026c63d942d05fe34343d886fb22ee1f442898cef008e12ec9f6413980062e845a08cc3057a1a9c86d88c7117e20ac473825d15ba1de4658411b80321d545ec8cc71a1e33845ba86a70ece046c09c81ad8aca06b208dc56500322f643aa9319023606b69c9892a82371de43bd873319e631fc40f900b1629041e014805b0006006408d8273020e2f1467c84451c2e31b448a81790ef233f40a68ce702c22c2a083c00300b600a408d801904e606b408381d5825606ac14e41078032084c3aa81c7020e095c3bd8777056a31ec2068d0c835b000c02d801904e606b4a58813f03aa05e45e941d5a96204fc3ea80030eaa086c9b281d4835b006414791b51c2e05e446287790ef61cc4447858d0bb206b42148ccb232a56540b3428f8eaa4d940e3825684e7000c5d08cc3236a231c45f882b11ce385c22289150ef2315c6628cb1041a2d0412ec2bd06fa0a5419693d7198a0bf438186fb2049095e2c4872f0e62456435e411b80b6000c00c8cc71a1e046c10dd4b1027e05e20ead3c70a1d05e635387550d724aa446287312555046e3538019198e2dd467091a1111a230c00c8bd902361af409c931882371d541ac83b30b1100a602d811b003205e48fc800305b216040ea86a7003200a410d8463191601d42b2824f0ef61ddc62484c91935093e56e83b30bd9086e3538019190a32a42a387670332064e3bd87770326315a0ccc75511f22b7486388b7075e10ec3438ead0b5243d20bcc05b0236000c0bc819903ab04aca5888fd035617ec11890d3052e0c4c047c2eb144a023a0ccc01903320754109d1b51c2e2454462877b0e62223c2c680f9099206b20eac019193233e45e98cdd038e151c8e78107272e2c443bd8cef201631ea0ccccc3088a315c48a8193899233120bcc0190eaa343c95481398ef61ddc63f84c91a21046e02d80190236160401491f90d4e05e40cb8a250bf625ec991813882f30064001811b05b2160401491f90d4e04e43bd873102f229e486d88e7118e20ac0c98b41168e1a4c59c41939d2a3a342a382fd27ba31220bcc2bd07662d049688b3882730064001875511e22b743de81390e3e0df421d8b3904f6539208dc0190006046c0cb8a250bf625ec991805082371dbc00c80030236071c5ba86a7236a385c45e88c5118e22fc3bd8727115e22dc41588e7035a10a406082d10d921c0c3d3863f27ba05e417e8167057a3a320b3cbc524a22e8208dc1070e5e1cc408d81670d7a231445f888f11ce163465d8b4128ca32120b3d365236a2314447858d27522e8209cc1890a8e3d9a08dccff19c23274663931921420f12083c75511e2245c4618f01236a041a088d0d9168d041e66192e517a503063b7836c8117064c827405b80b6017e02f81670c6202dc1d1819880bf17fc31894d70e8a1d346508bcf13ca199407882892b4d016e083816702ae016c06081a10032000c09f875500be07242de93ff022200d48d787890272022a088c05b0006006430080c103421d54083805f02ce07249ff8911107e23c43de813f02ae16f408886a9049e07543b780870ff222a47ac82e107c6046c20e845d04260bf443191991fd9084e8468213097a3fcc5dd41c98c022ab41668035073d017e3b7816702ae093c0d08601010e04fc3ad80030dfa07242648573095613047009323070e245c48888311df6017c10d82b5076a2e345d78bbb15b653b45bf421b85f60d2c1ec821a80bf3eac177805e849f04ac3f3848d006d086e11881e28393055c0b387f911523d6450e4111a6464c449fb41078182016c300808703c207940c781931d72434c0838291023207242378477115204420eacc8b19222bcc6248c8d0c8213720e7c2c51439046e00182fb06f2245464d81a524ea243c68840c180b6046c3b78601010e264c4a58f2108e640040f8905d02ce16f43a682e101a227941f18f530972570ca979023018240c209cc2b5041d046e02d8019049e059c0ab81cf0b7a046c095821a8237000c127813f02ce055c0e780870c021dbc9918051041e117415a811b0b3a1e0c12b85571f86075409c80dd21a640cc16481e284af18042ce878902ae059c043876f0eb62c3c12b80d901da382c2b085d30971046e2b98e9705c20bec82f9033023627ca12bc76f0eb6167470087890f063d6470584ab0ba619dc25c87a3225e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3c00c93030c020df408d8c7501820b84556905d19d6324c3bc93d882370064682837d26060bc491688e711a20aac6838111121e324a088c601010e11cc82e86370df61d941d18038820f0fe45d941058ace1de49cb8f6f128e11740ec40e9803213fc0748cfa81ef05140a783b1234219b447940e38d5606b2068c7570eb22e62063c3790d2900a6382819a8033000c01487b30031027e0f78bba81134d2486d40818746073a02dc63902da386caa8405982da11dcaa8405189ae11bca6740478a8612ec7e340198032000c01480d1008e016402880810d4e07049c5856722064a14319811a80b30064001802901a201440238b7b0102022402d87050eee1d543ec89151ade0564475805908ba12ec52a85431bfd022600c80030052027c04086a701a201442b280470f52328421380db1d3a031c9c587790ece15943aa8e1702b2022422e8a5514ce3aec0c580ab10d1031e3d4842701ba036c00c80030052014432e8a191c263e2444080c70221034602390b5005203dc00c8029008e000c04f80810d4e21e45bd8c232716034402d870501c605d452a40e38052000c0f9845308ba175443440d18032000c014809f008e308c9c58ca10f52020443c842701a2037406d85690f5218c4001886903de17f474e8885098a18fc22e860f295e46d2068c0db0c620a1c18e40478032000c014804701a2041c43a80e300b61ddc08240e38032000c014805101021a9c264805916f6038c3bc87312716402c1ee811b910204469688a5481c70144353875511ae385c0ac8add11ce117452a82bd03621bec92680e32715041e01480f681a30064001802901a2016c43c877b020b1d5446b88e712222324478808116f6385c3e587052a1601647c68a5481a3034400c8003005221e402388750ef6014404086a70eaa2dec70b815915ba1df446b845d14aa0ad440388e70df60f749c580e3249a162c15e8ff900b21abc43440e380a2159c3aa88d711ce22c44888efb122e3c040ac8a551c2e119c230845d0d4e2b742c7824f027e22044cd899714ce37ac1bd835f04ee050402c86450c8643d415b8bf081a300640018029008e04cc04f887900a221d42b2800301021d9c3bd86a70eaa2dec70b8e6b049e235c495846108ce0e4c1ca899b132e299c45888e7037217bc1af90f50c92191c5f8409f975e0fdc5534047808e027c1d085f3020a10a4060846f08ee425c170819d006d027e0238019000600a45bd8875200217cc52a85470ade1dc401480030eaa21e43bd891711ae23ac86388c111621c0c21d8f0b090218fca01879f07ae1e0c0714047805203dc0234081957e0fdc5e940478032000c0148b7b0b0621d43aa88790ef6245c48888d711822324458804717a62ebc5338e1721b6178413b845d009643d46fc951d10ba150c52a938b22de0dfa023c7550ef6244441f83f7246e2a9c49e8abf0d4e385c3b381990a8e011a031c1f11eba11e40b685a480b74ba40d24059949e0fdc5904051a5762a6a014c051005200643aa8a8d13a21dec02c8ac5140a23f481c94b104d2255c09f825080b3289c001899d13fe1d9c02c89ed0aca022202cc767000626744a68a050ad20222028c0290032289c3538003133a025c3aa8a8d13a21dec02888fd2962037c09f8f070a5627b415a8e0d02b239f44eb405193fe1d9c35387550ef60e2c0288a05129a27b44ed81ac80a31d9c0aa4029805201441d08b2713ca387c2de40518052016c00180190c061dbc501932301724e940288137020e016404080d108c6018c6454081a3f2034202cccc300c632a2028c76f0c06280c99180870006027c02886330102016405b405180a2041e5bf8bd305b21112028c75511e201444618b390a5e326204fc003013e2e82028c46300a103463aa92a917a61d54767891707662304780929e817302e41a0409f99862d0462b86a7057a1dec56e40638ece022202cc46d08ea3d6202ac3a1074a2c7405a917709a2411c238403981a227947a94029820e1174014805b0352000c00c83c10072169c0cb812b296223f42fd81ab027e09a4869829705a20c4c0ea82432276015409c8059013e083c0318bc5057a2d2a04fc485144a4c8a031c6a708ce118422e80030eaa083c03182bd0f960adc4cd83fd132e069456d883b22ee37cc3d781ed1775018e48b88cd11f22014563827b044e06dc939851b0d9901665a9936506fa36bc107405580062f64a58813f025606ac2fd931904860164660877922ee33ca01cc05b0052041c0018019007201540318bc519f2334c2b2876701121dec3bb8c6d099233f2044c6a70319018e23384610006046c22e81a90032022404f877b0eee0444031801109922dfa088cc5d0992337a031c0870032018c2ec87770e661dec191808709ce06a440f8111016a14f416340638bb21ddc3bd832309ce06a400c82b507660ae486c888d11221ef4403835f0d5e044413a89b7239e088411386470a960a6c03181d11a59044657884c91625027e353845d000600643aa83c111e22b743de82b50d5e027c4cd83fd132e059c5d78adb107a0d7c939886f0a8a152c3248f64813f1d5447887bd11a223e444788050d4e2b7400c83b30572436458082751be6089c0f3809b013e4f7c62e409fa1b227f44fc846708c211747fc81eb03fe1ec48bb887119be1c14a9440898032) (q (ReplayFast.packedGroup 6 0x2d40698e7c840700b404b801b01320b3c37e86f6839f557c0e74101815e0d1a07cc10101f107b600c81ec83ff158c30941ed97fa0fb40018b96838f18bc0e341eb83b209fa0efc2ed085e1e8a0ecc65d13c60dd490141d58c0e13920e8c0410fe1073e2e985ca81eb403c07a901a82cf474c0b341c98eaa24420c2c1851e7a01c2069c23b05fa034a0e3c2051c31071600c80032699070600c8003049106ee101857f2a4d011e319804683733d245988c78809f1aac02741b7a4fa2f620d6c019252506ae001812a83430c3418c8026833b10743d187a10c7e1c0c65c8f0a833700640018f8483331bfc7a985bf2521065e7a98070832715a43e4418f8eb20bc20c6c0192699062e00c883482ff2bac0a68c0682e30c0c8a4415980322d920aac0190a0e4a5c5d7414f8c36292a021c531207900562cc945e800f14a436184a71f4a005400380430905051e0b68e96828b150c4c4404d95ea013203ac0751909024603380910a423d920a0c351237d04ee3c081c48273024c04c8510826f006400e412b80324f12092c0191f09046e16a810b8546000c16741078eaa2454a5488f108ba0ad446886dc81a30344575816117ce1dec083845d18661d549548c38820f03445758c3309a6271c58e8b2f01b205845f3877b00062db41c583dd0a2e30e40988c15180e15940c040d1820e30ac61f8c3300060f740688b6d187230542b18571180e05342ec817921b22f9422e888d0a022f9a068c217187e042c22e89f52a4e134c37d89c7000630e406887030f2e046c80a8c331c2e04543bd854317ce470c10580571425046e085845d02362f9c3bd8e171865046e085845d13ea549c1888319165e396ca8c8c3301b2346c70b40d180062db437d84d31872042c22e952703ce1bd461982fd236a385c85588c70e662f9c41b8311165e036406883b48217549c4fa826103ce134c37d89c70e723b948bb810f01e2000c3898b6d0dea0bf418b90ab17cd041e10b8c0481ef287c3a580c881df365c1838d5e81c71c146be40d9857a000c5b640478e32011c36b40d1828e29f409f814d1326301a060c5fd01e502e62ac91b6816f036c06c8432811f50e42fd90e281031a3ca788252805f165422684b88033000c0178019130e0fe450b402f800600ba02fd01303b5015608590e4805f00bc02a80190172203202ac02f016e006402a880d025652c447e81ab0462434c02f829705de023a02fc7e7091a1fe202ac02f0032203409581ab003200bc406812b224a0a7405b402f818202dc00c802f00aa459440b813900be038c3d48603028228cc07787670102109c67488d711e2240446892830107341c0dd916e8103180c04383830512020c0f291c524c9017e060805f00ab006440b8055005e006406880810271034600c812481030064068808102821d9c07180f70eea216448389090a8e1ef445b890f08764a6a07bc5650032324c5e68547239e2c3408d8ceb201618bc63a877b0bda2444a72813f107e09a421b8ec681c733ec65f408187d6176465f4055818202dc117802f018202dc00c88170272049402a808110b204ec0834081a2ca324c5868ceb0a8e09d401c4055a2722ab423b8081039100e63bc8f9e805f030405b8137016e030437f8019028a02d4a668139028204943b38039005e085467d4039803203040a2813902821d9c09294cd22ca2f3465f85d90072038c683403981820514a668019197e02dc2738141024a04e404084c918ea1dec07b88b1029e077c86e8153252200dc01c846d00a9053e2ec826904fa0a0c342951d034618fca0040f791121d9c8b28bcd142a284465f85c10bb2159407b4145816e030437f80190342205c09c8141024a1d9c0a28ff5005e33ec3ba8565120224245078889116e05348d0886708ba1a24a8e8543020e3b941a14145979a2c3465f91cf029a09d42ec854321b22234448888911a2201c45892af2a3a026c67591c30976134c8b78d0682832f1c68241399fee3362092d2c119e9030600c880c816f030405b80b9024902de05b80191fee02dc3b18019024a0304301805f146633ec1388106824b02dc00c84fe81d318c424f40b78182006405b8bcd01724c0a05bc019018203a431a8bcd26060a14301808703ca057c3d48e1f016e155c1d182ce81d3030400c9165179a2d3c66c8b0d2606180c0928cbf0aca34243b787a9146633ac3bc94950e061e7c3d0863f085203a2092c01901822f3402f930282371de4320916282231764320810481d316dc63a40c181d2030400c92c081d30444060801909fe3c4c074812b032e0efc47e85fb296206ac51285e506363adc89d82431c9d044606080191e2600647f884ff15722f1c1fc8ba706fa177c3ba89070f7a3a5414a890f0a86069442c811119f64bac137877908ba3b945d940c1803233d400c8bcd01821d6400c811b11fa04ac2fd94b1144a09a40d58447027e31d4586825119d5046e00c930281c71ddc07140c18032342400c8bcd22ca33645a79303142228543b78d050ece046c65f85d90aca049463a83a1085203041f282e102fe063c09c8ceb20162c3413a90bd029a1ddc4db85c11a0e18fc44488b1028237e46494141807218b47728475079d04e63bc864111ae539a092c5650bb21d9c1be877b05e206b4495914511ce053c0a2890f0cd9046e8b28019179a) (ReplayFast.packedGroup 6 0x4fc22e827f0df6055c534880b0499055e2d38019034e07940dd82692a3a0932081c1030382000c00c81ab003a055c0c68f0702aa177c27b41578bca13da081c0030506000c0b98019003a06ac0e0810304fe3ac42a3818d1e0e055477186150499040e00c801d000604f4081818c827b53340d541038ec2000c00c801d060607042f287751202241c85687bd08ba39fc08181298ef2093208ec63b0df6398c28a80b10581040e001816107ba3b94ab7811c81bf06c409440db8442227c68c409f82b2093c5e640839e0e06aa040c09f16fd01467be834a805706ac01593ef0ade544c8b2808701be40042f991c122720144040878900320c0c0cd93ff01b61234a4984b90d4a08cc1a58911056a232456e80831a11036e01593ef200215bc783878901be0e5c8e081570c161d6c1cc88a901b6218a06fc02b27de1e242b7860b1e0e40043ad80df091a0bd494c886301b60e6206fc37900a200ac2b795132272006406f854322ca0c0c9ff90c70029037e2f9802b22950206a4485d32295014601585f10be600640408051012a02646c880df01ee0bcca464051805644e42f990010ade014409e8d5280a3021c01585f10be6400424691c1161e01449f7856f2a26006425c8233225e2d644ec84b6810300ac9f791c10f1215bc2f8860b1e0e400400c929910c62c3c185830f07321234a498e91052e021c17d838305b500ae2b7860b1e0e400400c846f0056040c318862b0b3604f40b88081032a00dc93590d31da60a944a841958206166c31880df0fa505c60c892c9006e395407b821e827b1bf4359813c82074c240ab875b0056108c37e846f0ade182c78385f3200200640b88b0f02060c3c5b482b30f26249442941718dfa006404a8097013203dc8b9821f0f22020209ec30f0565036e3b682ae80571db42f9856f226e3c1c2f9900101b600b4015856f0c161d6c0ca876d055e0ab443187892612072c17d84971f5619cc2e540db82e211bc00c856f0eb6036c73a90eb23de055ca0b83ab0eda07da06dcaad1e0e4004015800b02e211bc06d85510206505c51c82cc81b700ac0b8846f0ade182c78385f320021e242cd8863058e064406d826d0279036e3c492430642036c284413d83224a642b7860b1e0e40042f98f4f027a06fc7d5834a805705c4237856f0c163c1c00c875b0056067c7a8892517de0a8a0cfc01902e200ac237856f0c1617cc3ad819f1d9600dc3fc8191054a07820cfcf070be60a2c0cf819102ae526c30c82112432095424c81dc833f00640b8802b08de22a2015c46f005a00aca0b876d0ade1d6c0d78003075505c600c800302e2067c043846f12a222a20cfc497033d0b368b2807f13ae28bc506837927b1067e7839001001617cc360876d08de11742b7860b0ba20644964819f0592066c50b93ff1c2d0b2601b8f512acd067e3b6856f0be6172c3ca85cd1e0e400400c875b033e02dc87b883285474bb4151803683ef07dc3a742c7a61247043c48477253200da06fc7f501bd0b167a58238858302642d742b3986e1bca152c499095e5412151c2a505464c6c77042ab893a2c1a144cf4514c903a6144855d01d10a9e31c8f0b1ede09a42eb823d1c0e0a7604d8bda85333d1c2094297810e17ec25c42958402128c14c8a130df62c143c986f2851f1a9c9404127824e5472145c5711e420b32143c09b2a1103d600c88ac807700ec07a40518ae60142031c63900c50a0e00c8b6684ff00645ad427b8032495212ec01927d1093e00c9288826344cc098424d80321c3a124c603136508a6a55824c83f31a9c23181f883d711748e0414185fa3a32073c03f01ce05020ecc6ab1cb9075e44488a1041d061e2b8833d22ee0d8c116952682fb006412441779ade23ac2748e7881af1d6447c40818eda453200ac00302e5004e00c800316ee0fb45f0400f801e09fc4cc400fa29e19743d48629001e004c14382292a4a188c3a281d90af207aa009c6290cba003caa987a90026005447680d70e8a020200ac6290cba1ea400a87450c3e54940bb86991eaa10ac3d29209245505de00781d70355005600780030c521974aa98a0303b2278c0eb8e0302ee00542a0825d0e29004e32e800f0f52328499a801302fa2824001817680272864592865d0f524cd4650914f0c520a14282903a801f00648a7865d0f5218a413d800f24061e9480f87450e06187ca9284bb21c6095412781a3030e0a0c34b8303096a0bec0f08013056a2b0461d8abc85071ea432e86290d3209fe30181aa801f093c12c914f0cba18a4141800f06ea1e6429c827f08650a0e0d58f8313c61d14a9290e30c52197404382830d2e0782141c7a91f4d09ee8a787a9022e09ec88682591e8a0d9c14189e30e8a422499087f6850709648a7865d0c521e6429c827fa47a11ec145427b822e19743d4862924061e943a283690c3e14e48a7865d1b1a003c94a952484ef16742d2874d0ae60fbc3fc4273892a00645f3406f80de2f62138c1a31e55090e1218b2e84df18040d542618ad2116a12ed1770ae20cf4096952684af18c42ff869c84a7180c9a5425182fe2db2127c2890355090e06c8c3283b7076c0d54231869647c4059830d006d08be1848198843706a40d540d181a2308210ac61d1d3505ce00c8522825b014c096822d02e5084e3aa8946841f159c65740d38c76))) (q (ReplayFast.packedGroup 6 0x1c5424785cb0bf64d3c7ca408f8e7e1cec114879d1036098c87b877f05de08340bc84eb05ea03543c3873d0f0a1f940d183731e8a043411c823d21c20804a1c808f02be1bdc0ac81ce845308340bc815105ea03543c3873d0e761dfc3c28fdb0f3e43dc33983551e963eac086823907964384379420d8e761dfc1b383690f4105e60d585fb02a206ac0cd82f9041a05e4110c117052105e60d5820d0eb61d743c387850fa64714158813f24ca08a40c5809f02f206320a8c2f501aa17dc1108151049108863c3877f2b22198a090c2f501aa0bbc3bf8221049e04842fb800b0f5a56440a88eb6849f1d7405d42218e7a1cec3a0878506ce08820a8c38307020542124c7870efe3adc0b742478eba027a119c75b00910886a2083e30605083e69c8d450d86354206ac78525320352106d59128f105de3548176840f14348e1845d23a206ea0fcc097013240520f9c63b015650dc11c41ed874e38720b8cb3b0355056605586fb0582156c8aa40f78c761bec1008095052a0c6420880cb006d02be18886fd015e0d245ac83830596056407b809902e1056618886fd015e0d241658b59070602540ac40af812602a4057817102b308040fe8270809301240ab81458006056209cc63522a628a2024c00f000609ec0248139181e06aa09cc1c5028a000c3bc8138828b000c19a4139a152176c0aa404980320122093c6330ab204e2024c003003a0562023c0470092003c00181c50ede1db40a240478006049c5e68127000601240078bbb0ef2011c5c881c9833626fc0e240478e76012453a8046828b055413d85db0ef23af2093c3f903360714024800f0ede1db40dd8779024e30cc1478e17137e2cbc22e81ab17ee18cc1244127838a012400781bb0eda4e940cd80470ebe1cec0018a7507121de4093809f0ef207e2093c1271925011e3b783030092003c9ff876d274a066c3d4800324f61d7c39d8015008e2f345dd81a500de52545908ea305b207cc5c840478606066c0a2800f27fe011c89f8c32808f0c0c0cd8145001e4ffc093800f06064ffc3458c210e0a52540f68e17039239fc5978bf708ba2324473804683db1c14088c96103b1037e31a84228093000c02480bb82ae0562024c11101be07b430380490176000c93d876f180e03440cd86ab0eee1db43b78c150aca1d7c10390891f7e2f9a0f6c0bb0ede04446038bf718661db43b78c1503361a9c4e1417b8e861d1c110411187da012206fc049033602ec3b7876d0ebe4e9406f8111195230546658779071205ec3f086a719b105ee645846319b1044606f876d274a02ec3b78111180e30ac6108bf70c8205ec2c68889116248cc61f417b88c630ca088c1bb0336044435380490eda4e943af8779227d04460dd811101be02ec001927b0ef2190464991631a11044602480df0eda4e940cd80bb0ebe07b46738c9102221a9c67a41118ef20e243f0846319e9037e3b6804900061dbc0aa93470336037c0a293ff009202ec001927b0ede1db40888c07184219040bd933b07162f9c603817f018604120bdc19b01be0514088876f18664ffc3b693a5000649ec3af87b90391051635386ab1a0d044602480df27fe000c93d876d274a0e243af8eac81bf1db49d2804903361dbc3af80df180e32c41c487791cd632fa06fc76d000605543af876f000649ec05d819b00921db49d280df049e012206fc6a7004a06ec22e877901be044432090bd024e2bac58e91ab09760512093c3891cd504463bc8c2b0f9220bc451888f0b1e083cac940df8ef2037c6158b4b071205ea06fc7790df642f41478111158d01260cd80bb000649ec3b687430e8a05f45d78ba102e62f343498b91004a11740248b210f96069437d81270f7a037c1068111177508363a18745048e1e5c4fa40df80062b6c0a580df1775052e3bc864100e624ac10c9160824f22d457f922f177501260cd876d00062ebc5e6802508ba1a4c5c8899d0ede2db43af82330dfe01242a191ab0296223409390d88297230c07190db034a0ad40a5412780062b6c45288b5024e2eec106801111e10126001819b0eda2ebc3498b910dfe1d0c024888d116a4364344813f04d2437413a8ada80931ef4071871900920692012c025234108ce5bf838d0ef615947354221a14e1e6485740d181a230f2103cc1515d6159485e414b8e861d1c8f0831115ae2eac7d540bb81761db400181670ede081a05dc76d0006059c3b7814b07da02ea0a5c76d0006059c3b7934680eb052c03a421f862a45ca108d1c505c907de3d1853f0f41032e22780ca817702ec60a416182c212820f2c1611e8107860b0912c802f058400b41dd82c21f5a0e5c1611ec906e633281b882f3118c0bc41bf84de11cc0f893048377000c12641b183620ca41958dc6836336ac1938dac81f32dd438280f8835f14c4140419fa4da1c72079c26f01e506565c88adb013a2c820b0c019032a05841fc800312d106561f98160821317f4084416182c20fb4001899a82e3287c18883a9082e10b41384161803227120abc103003206ac00e8303000605f40ab81551e0e063475885e504fe0f7412681611212460c09241618ef2006400e81ab1e0e06342f2888f114e2414107828305be4d6a0abc0030356021c0be8019060600742d387630bbe1dd448089091112228445b9187031a37dc8d08eb10aca) (q (ReplayFast.packedGroup 6 0x11cc137859d03561d240fc8276807b05d40fc800a807709bc867403188e6400404280be805b18b40dd402580b2042200fc7cf03b9001e1cd8006801717fc82e86b30062007c31986fb0f523f3407484930346087c0784007a1aa06aa000c1ab010e08a401280010076002c00382fb0356009409181a900f61f0440e837d03520ad43ae8019013e049401e804102fa00b4a548d271a3a0a7c2a38d1f05360cec68a40418eba003c094802c807700ec15a8d13005a066a01dc0070075002e01280071a421d443ae824705f60ad41158124800f000400380251baa1e141758db900323a446e48345064a00f2003c00b00323a4400380250f0a0d14000803d83561dfc3ae809f024200742e48156800f009400580191d221d443ae82330336001c381803d1a4200fea4a8172807b1d741be8172805b1d443ae822b013d001e012873d0f0a1d7437980071b5a36fc38b92c500dd001e3c2873d0de600943ae80071bba01bc15e8d090e0a341a003c325000e372a005c01905421cec3bf81f4800f1d7438b8172800312cc39d877f000214cc298879e8003011400080070f0e1cec3c2873f001636ec254849d1bda00b46e28371035601042ad94ab0086172c02f402d807e00946ec94fd0f8221846fa84410f8a03fc030873b0e7e0d44073953b03c20f046fe811f0f3a37ec2e585272b82072c7fe81831b05002e01e849d0002001c012875b001600b409989db05f6017e1b8805f03c6046412c80f080bf098c56483db00623fec0d3402d8016001c0008045095200b402f873d0e761e1439f85cd0ba200ec56483db00ce0aa43794067803e000400380250eb61e143ae806721e630442b0810f069606ac21983cb0421019e2548001000e00943c38785295613547a9400b800e000402284a9005a017c012873d0f0a157c92b82671e921bcc00584d50085017e3c3873b0eb61d7439f879d0092172c02f8559179e04e43ee89ec80bf1e7438185430eb61d4409a89db16ea01e427687c110c2017c69288ea80bf1d743ad816700be04d403385ab08fe361c6f78dbd1b4e0064ae082b9023e0582033c75b00be1a9c3ae816719521c6408a88e50fc6161469480191f263052022c0010f0e1cec3ad873f1a9612746a280450f3a01246a785cb0b5627fc2768bcf1a6219f46694045893a00f42548d431a9600043c3873d0e761d6c3c2873f1aa2083c1b8801900823a442ac855b29561bcc02185cb01f100f63ae81248077009417d40018002065a005c74125da009403f87870e7e529c3ad87850eba002a000c73d0e761dfc3c28001012e026407086f71f85002e093813900160d5a000c007095200b424e8001007600f42ac806701fe01dc3e087c30f8a215c3e7804501fe139c29880a301160d4c21c8d9d1b3e356c27e8da105a61fbc04885a70c0e08fa045c4e70e761dfc6ef8de11ace110427e8de30a420b4c3f784c30b4e181c368911b1f85019e0128066807b00f401d40679a8234c2022cdb10872364a01ec03d0082367201ec0410872377a01dc02509661274003802d1b9e374469e8dd91b3237346d68041004a373c0e887c30f9e1f0442b87c5048a03f40e1806708821d442738559007a469c6bb86b7007614b46e985210122130c30b83610e4100ee27380250f0e1e142898d61008a00ec6768d88800312cc24e8007095200b40128f3d0d2243cc27380011b9e374469e8dd9007a35dc0a88d610fd23dec076403d837a00f2000c007000210d46d84001800e12a4016858701fe01dc3e187cf1e7a1a4487984e709661274051808b1bea00046b6408b9e7a1a4487984e7000e12a4016858701fe01dc3e187cf014612cc21a80d51bca00060458000805b00b46a1804b1a6905460458f2881db3cf401288e303620dac17d408b8d223cf405a8eb880031a443ad82690c7e150c79480490eb61d440458cbf19ea176478580011a2d022e3ad875d0115035627384b3000e00943ad87850eba0d2c6b48d2b1ae6110407f80770f86216c235815701174c641be83cc800f022c2548d43043612746f482eb1b82001c2a1875d02e6027c08a8124811f17640aa408b856a150c39d877f0eba022c0208173013e15640be812521b6231445f879f116e239c31f871f08761a1a045c2b50e06150c3ae8173013e049495290da80831d6c3ae809f031a118c0c5402d808200fc6d940258f0a009401682f5253100b63ae8025003600b416780d480bf0fac0b24025841a06ac0768087011e022c0b785d7095a12cc02f808f0f0e1cec3bf875b0f0a1d740cd8155013e0634012846303161454285810d0af603c202fc1510e821d6c0cb82651ca6017c09f80490ce24c8c0e7415184c6017c09f8150832f1cec3bf87a282df1cec3bf81e3235a023c0d6408b8f0e1dfc301869d04a6022c0b740ed822e06ac04787870e761dfc3ad875d02aa027c0c681250512299410680ed206611ec2bc90d302fa065c349818a84531d740b941cf8eb61d7499d818c82f30f24a52415184ce1e1c39f825f0c421d6c3a8875d02aa06340be824d21b21de444541218eba51b2047c019024208343ad817905ea03541bc87870e761dfc3a884eb03761de4047956103ee1e843d18a6501e21c0c31f810d047223c40f387bd00e61c6c663408f841a05e40a887870e761d0439f82290f3a206c13190f7011e) (ReplayFast.packedGroup 6 0x47c03e93a111ce02ec33d815d9c4a066a0a7c8c9017612ec056d16f033501f60dd814b0286047c2b3804724f60204033817d02e60174008815b029e03cc0ae854310de245c488877d228a17b431f8f011df6201c22e81650bf602b425d8edb20f212e490c85cb03ce01f40c88457059102b631f854300ce1bfc1038fc7013602b43c190810f46182421682911cf50576079814324f60204033817d02e601740089272829f050c08f808100ce05f40b9805d002206ec2b380bb0122075c45880b50c761bfc0a7868904d24ab486e414f8ace150ca7485148297050c08f927b0102019c0be813702ce19040a580f303ae22c4341951d0a8609a403890dd097604fc77e4143805e0202089c63f020b09d4421408182e604b402e80bb01224594008819b0e0a05da02ed165020a0204381805d03761de437e88d711ce0436096819b02e6024424481fb02d21eec0be410580ba06ec3bc819b081a02448b28104810301740dd8779033605ec18886fd215e1bd404891650e921d2c358841901021034082c2b5045502060dd814f09121e7c22e81690f0600c6137859c802f04340b981230ef605f401888f9002e223c45b81bb07ba061c09b8167023e468422e8ee515fe150c3a4899111d500c6017927a802f066c048802f023e159c091877b122e230447c88b712223bec08686fb02e605f40ad90db236a0afc15b845d08c200c400b924d0b16320c079811302ba048200bc02f023e159c091877b11f2223c4888efb0c0e1b4427381571aca041407980810b6e050c83c86432586005a082c02f023e1dec46b88e712223bec37d8157020a190c74a835f0a86152c731808d290d00c608f856702fa04dc0b38a690061061e0c3819b08ba385c048410d821a05cc05d816f8e0a066a086c32302de02ec72f809081bf151c09640c98032048205ec385000603cc0ca8275017a0884a3e8e4a80bb1bf4188805d23c2089494c810d038e032420281a3085613e407840c9885a037a02ec00302f6074c10180c900ba136c1d488a883a70c443a586b125da106410588a883a3066c0be8169121e45a48da41cf829a072e1d6818c8387000c07940f587da03d20dfc3ed026506f600e80f6837319ac0dd41b7a082076a0d8c0030315021e04384b920460aac010938c80cf1bfc033412f825a0af409741ad875216c20d4c3ed01fd069e37f88a91f5608c208ed229037502ee00c811d07da000c0d2401d803a02ea018c01d0061034600e80d0819b00740664195803a06520cbc01d04a1020600e8080831300741214183803a09ca037c01d00dd05fe00e817e82eb00740db416f803a4dea06cc01d01b105a600e82d882cb00744404161803a06220afc01d25e9056e00e899c82af00744cb4151803a271a0a4c01d1381051e00e8a0c828b0074517413d803a338209cc01d182904de00e8bae826b00746424133803a2fda097c01d167104b600e8b90825300746454127803a3272092c01d1615048e00e8b7e824300745b6411f803a2e8208ec01d1879046600e8b56822b007467f410f803a30aa084c01d1891040e00e8c7e81ff00745f340fd803a2cba07cc01d187d03de00e8b2081e7007456d40ed803a2baa013c027012103a647c887d03ce08ec11b809b04d2422c304884281cf29240dd40e18ae206ea06fc209082d0176064831100b9036e30284b880930f4c0dd401d828a012400c8157060600743d4807e81ab057c94840cb8c760804102856c80a307f410080b50dfe45b4028822e8183187c0dd40bf941206ea024c0bf020604dc0d58503009102fe001801924ed02e60d586030356006431a8285181e02e205dc019276502e67e68087252502c63bc85691a321d9c77c40a383ce0b2204fc75912210246001809e801f003c33381b88117003c0dd40018002032a042c00101ed01fe00080de80f70004211407980022d4203bc0011391019e0008ea080c7000410e4061800243ba02fc0011fa10176000937680b300046a44053800204ba022c00127e5010e00092b4807b000475a403b80021e2a01ac0010e9d00be01781aa806305f456d8b7f29da2eba017c63708e618042ce8563132604fc0b48031027a00bc01d81bb0032400405d803d006a01140218be70ed63172022caeb0ed62c02021c1ef07da3054615864104ea036a01ec1bb02fa2b6c5bf8b6d175e02040a44035805e00c44c98169003202ec922803b0376264c0b48473013e18dc300859d0ac61de41c58e6b033500c601e8035006100f63c086ff0df60e7201ac4731b1e1d2401e4031818218dc05c80530bfa04f400181d2805f00ec0178031006a000423980c30b2618dca55868d0b461fac3a485750086355c02280b507960b0c3c98518808b52ac8eb930505860c6402e40438c6e11cc061859327d602c4a75823b03fa0a4a01ac63708e600bc01880c3295600ec0ad816d006a018c0a38037008602d41e584d10b8a284c24d4043805e18dc2398031018600ec01a816d02b6498c16081be8083030ca7f8e7d23fe0d1a01ac00102da11cc0618637295600d4020930506320a540f64041816a08b40f683ca806300bc23993eb099603042ac8fe51d76056c08e812d03d900be01d84730c6e40040d5826f01e616740f887450e9a29dc0208031010e4f449828781244a0aac7e1802f0aa63d1a020c03b0c6e)))) (q (q (ReplayFast.packedGroup 6 0x2c679e80c522aa00cc0ea405180d201c40338309282e02bc36880510152061412d80dd239502a6054892c80a301447f140a980d202d4184941700a218ec001841504761d1c1d487a712b609f401790f880e318ec37f830d0612505c05184151fc60b541d480c5030a0692027c02306120bf4a0b80af000600440488025009e01940518081082a1d340d080cf01d603c405481710471019604882fd00531aa43bb8755122e49a425e8028809f41d40dc83ed24d212f409940298266064c0944025812202bc354802305fa1c0c36c88c90eee000c04f80108047505c04880af0d521ddc368800300221d540d68417082651340f381fd01461d341c38747005245b401287810f0647c40808347056a22a4054870d045a013c3d381750336008c22e8f811aae1234098815f0301008e35487770045013e3d4863f0f22013c1bb8355033602c40a58128809f0ba40db40258f461e840fb863f0e0618440398135005600948e5402988261d1c20b80a303ce024405786a90006004401487810dfe1e8c3d0863f0e0618440df402988261d1c1c38417014607f4a0b8091015e1aa43bb800300221d541c08fab0706013c3d3853900ca066c03881110052049a027c1e7000618fc027853706aa01c40cd8111016204a2057c0af0175069607381a1012a0b220bac539034d04463ac877702221c140b9414b897a1ddc1aa814b0e0a3abc059414b8eee489c0ec413d814602040c8413b825e04b400c8089071204ca095c0470f41045607e809d026502de63181aa81670454747813c814f01f4060406d81c201f42cf4045808603dc022817300de1df442a806d299209a40d587a904ae011c3cf87030a9e3922036c04500de1074036826902561ea49018257008d01be3bc808a80db10740b9804301ee0df40368195008a03cc3be832f100e0bf411181e70802048c20d8747240501b60b980450c66010c07b87a901161de48a1884f001639242a1869f0d3209a4a64841d0356480c2ff804680171ea40ad87030f3e066c023806f001606aa022c01502fa03cc036804304ea02dc09181c7014e1df440390810136244477d80f711ae213c0ad94c9005e107408f80470f461e9c3c087830e0639242a18511027612ec23a846d20f23d447a7804502960852053c0f702b61de43bb802d034a05d40bb86fb02e602cc0a580c106fa1d2404a90150de20dbc18c81a30fda00dc0538510838f03cc0be804301ee04b49db88030f7a51940b9406d82fa010c07b81e700da1de43bb81a502e60df40ba812d032a151c0ddc0bd1bae482c6b14175805a05dc0c8406d82ea010c07b80f302fa09d446b884f11ce05cca64841d005e011c03687a682eb010c079817d04ea1df440388f110f6079c0968195044e06ec0be804301ee03cc05f817500ba05ec25d81da82eb05f40b394e502e906ee09680f302fa06ec09b8641038d06ee079817d04ea010c3be8807032a089c09f812d01ee23c443d81bb03a6076e279817483a703cc0be827500861df44038195044e04b4304810502e906ee07981bb0c12071e0828014837707ac27a40b781e6010c07b877b05e21df442788070ef60ffc0be8275002e05cc09694c906fa4f2c20093b6808703cc0ad801102461dec0b981bb025a244441f81df03c6074c0be91df0bae076c0f081c703ce06840bd878300fa053c023816703561e8c02189cb016e40820e3c01102461dec0e341d38ef6074a0f1c173037604b4079801102461dec4888efb0c7e04140be808b0cc207bc68c813683c30174070816683bf069400881230ef605cc47887bd037604b448888c9033601bc0ec808b03f605f20ebc08b02fa05cc31f81b902ce48ca0ddc01102461dec0eb877d109203cc17888b102fa06ec0ed802d03ba077c31f94b5005e059a0efc1bb0022048c3bd877d109205cc0ed802d11e223440c884bb02ee02b40d241dd80ba06e40d041db8022048c07981ef035d075e00881230ef603cc0e9c08b03de071e3be8849035d06ee00881230ef61df442481e7035f21cc06441a78c0e13820d0c6210375064631181ba830f18940dd417b8c4e06ea0bbc4d30375053e26c81ba829708240dd414389b606ea075c6710375033e33781ba8167082c0dd40a3840a06ea04ac57d0375020631781ba80fb18ac0dd40638c5206ea02ec5770375014604a8050801f1984007404f812a06ba021c0eb03bd01063bd86568023056c04080410c5a018c008866b232619a49029337099e08240d340118102019c020862d005e05cc02e801124f6010c3be880701e6047c031817d0dfe056c09b81670aca49cc43791450a8618fc22e87bf266e04ec04d80b301464202021c08100ce0104017811f02fa1bfc84f820528a604fc7f1813702ce436413488891e1e22c431f868912c6150c2df40418102019c0be86ff00ba02ec0b9815b0376050c08f8047029601f42eb924d009e18ec05a809102ee121c02091ab08ba11b4a27814f08aa22f40678348808318ec37f84871db602d403385530ab6010c3a683a70b9601041aa4177963a01c423684750aa6156c7b18f5103420a62027c08100ce05f40dd8143023e159c93d817300ba004405d83ff0646055c079827502ee122c4a38f0b03ce07a425f854b27be04840cd86ab009e449c1e1838f104505de040806702fa05cc02e80110286) (q (ReplayFast.packedGroup 6 0x65c08a92ae8037000c31c8081003600a60c6819b007a0242010c03b02f9006e001863b0315001e0028021000e05ac8514007800202e41e587890042006c00380a300520b5c01b80470066033c0b840338f021b8409e40078002001c05c83cb0f12008404887550ef2055447c88a7116e00cc0b6803f04d205f4a8e85d70b8500fe0b687890f02006c16b823d03ce07f402b80a51a32168c0d1863f134100ce0488755017200cc3bc88f9116e229c00381550f12008401f826905ae079c7bc817c807f05f4a8e803916ea151c03a40078f12001c05181dc800f001c00080330122020c0e2819b0ef200f4097935c807b118c2444021800202440cd86a700420ad4085803d07361064051877915b900f601082b50122066c05c800107960b3c0f6804b0145008600280011daa066c05c8033079600840488755007a00a43bc88f102fa1ef40b9935d28ca04ba01ec7891daa05cc000819b017200cc0488021007a04b41be81d0807b0af414787790e66028ca348088806702e4019403b81be05ca019c0c30009009e70b819a8043000400181bc801b000437d8026800b000403b83cb001a0014051808103da077401d8021006605dc0a7952f006e02640278e1b05ae1edc6088b3b01b500dea7f85b280670204051813d030e1e549954021812a050c0c34005800200340288077000649ec0238019079600cc25d80370e9a1d2c1d386f10dee018438182fd012e104402980210c763dac0028e1b0a2500de0008077079600cc25d800d00a21de4001927b003223c446b89110f7a213c01b8415083a00f4381927b0ef205cca4a81bc807b1de40cd80030de20244352817d00b64d740c48407004603da01bc7790006003493d807711f2229c00083cb006e0c6436992ed00a2011c0f390df0c1e18fc3d387a303461e0c01e80ab26ce021201ec0010006003493d807700a200dc02383cb0632437c3bc88f9114e079c307863f0f4e1c0c00080770006003493d803f00b100de01984bb00020034028877900ee000c93d801907961bdc20984190d4a10740f3817d11e2235c47c89110f7a213c453805b0c1d00d60cd80910d4e1c6c47388bf11e6436c3b48188806700cc000800d00a21de403b800324f60f2c47888f90f7a229c30981e7082e10643a586f30e061e4c01e817d02e607ec0c5403380020034028877900ee000c93d83cb128e23e431f88a70c26079c01a80370d621bc4010c703004200cc000807707960c6404b82fd001a01443bc819b000649ec00c809100a605640d186d3070e39ac3b4818926b900de001800d24f600040288077128e18fc3bc88f9114e184c0f38035008e53fc04b83cb006e1d2c2058f510de21e8c388878302e20b5a01bc003001a49ec000805100ee251c31f877911f2229c30981e7006a235c42788f10f7a244400c83cb082a107401b803d0f261bc4352817d00b702440cd852326ba016c0c48f9301ed016ea64867f1d2900de03b800d00020144001927b128e18fc02383cb063253fc17e8019006e1e0c3cf870300a5016608c816111d5014e3bc88f10f7a24440cd80030122043420380fd031206cc07c403780a21de4001927b11f2229c30981e71d22025c08d803705ae1edc22c4037806e51740a981aa806b003402380191d22000403b83cb063253fc04b800324121bbc3d3879f085a102c3c1803500f2016c072805305aa016202dc4cd01e207cc055823904762cec2cb405981ca03747cc80530f6e0bea029ced100a65172028c5670389013e16180370f2a039a006c001001a007400680770122066c00083cb00520af4025c77926b900a63fa8639014603840c381ed00b6050c7af400d8106000c00c812100ee05f400080f7206a04dc0068795023a15a432080238ef2066c3b4800302e60df40ab809122ca1a9c7358e1726ba084c1e1949507220e3c221804b0a4a09e4135870903c9003603b800302fa04dc00684150e9a45440d5400d83ce028c3bc8f79114e459447c40018032000405780910d521ddc083400180520004006868103550036014802b0172013c31f8091015e1aa43bb800300221d540f380a3001a04a404f84bd264d0006014802b0172013c00080af0006004404880510d52000c3aa8023019d01463fa842b02e100a600080b9009e18fc216842b012202bc3bb80030eaa00a4051808103ba033c028823904d206ac59d814713b64582028c09324c1013e05c80af0da2000c01480a30102068409e80e7012a026416484df05aa0b5c3db8e1b077a338a014c091004b062c25e8d6f02de05ca011c155001b1ddc2b4800d097a245c4a387c90c82043a006c1330ed644fa000d417015e008c17e8309061a000419c8337001a013c012863f00b200a40f380a300e6129409a40298046000419c941705fa0c2419b830d001a013c0128091015e000c0088051005219cc33a8faa80a302040284059815e000c0088091005618e401480a300a3033c162404f80460bf4184830d00020ce419b800d015e000c00887470eda105403280a2804b00943d3400da82e024405786d1000600bc023800d0f4e1c0c72f400d80b2013c7f1800d04023ce406a80ca809f045c0c2400180460c341849417015e1b4402786ff016a01a403880510eda0004054867301620d52000c63b016a1bfc18694171fc6442c20880011ed5) (ReplayFast.packedGroup 6 0x542a3800324f619e43be8807122220fca708873004253944218535009a18fc02c80ec8043107400180010ef6004433c927b11f222dc47887bd008e005413a8439006e067a004c011002a000c000877b24f623e445b80090c7e06e4919808f03890026001818d003a0fb400c80210036004400a8547003a000c00083ff0cf21dec93d8911107e23c43de887b008e033409c94e5125609a409f80090136422c25d819103ce538420e8439033d0086000877b0022006c001927b002a017406084bb11c2118c048401d800600740b48090803b00043bd80110cf2000c93d803f004204b4478887b003a13c405d80570017002c048401d80021dec001804f0259004600181730022070405d80910362022c25e816f1add00460e080110002004e048808b00321dec00181bd0336002c1c5803d057a09840aa400b8006002a008c00322ca02440e0808b0f520064000877b00fe010c1c58011033604c473681548023009c01d807a8003000c012808b02fa0054008806500060004003803511e220a447c8805007e06c400e80f5013a004a01ac065000e00040018759006a03ca012c0250006012c02480f280970094024800301e901260038064804b0064012403f800605cc01f812c806b19e410b80030eb203dc0b9819500420df413a80bd01dd0096001800100ca003c008802501ee04b409b856922ca000c0b98217008a23c431f87bd128e02440cd848909d23a52012c00100221d641f6813301fa03e41be8189098d004e1be93b5255d004600180610ef2022c00380010006004407b8173032a05f4010837d03750046003800301ea000400e80150362024415e809d0e5e0df4120400180960004084800302461d6405d87770022004c47887bd0206151c0ae40118006048c3ac81030eee022c25e8052800302ec012803500320054001801100021d643bb932511e223441f68133009212f405640498006022c0be926f020a079c31f80be8063238422e8030806b009405d813f004e000c00887590eee23e445381b1006a06ac028804902a90146013860100da12f405940498002000c00887770eb223e40d88035114e012402884bd0ad23a3c96c82190249014609f826f00d9012600180110eee1d6447c88b7036200d409f817d0a8e37e401c8050806b04fc000808b097a024493482fd035618c42ff94d71f9a1d3470a40258032000400180110eb202ec3bb8025011623e4447804703620704024932d006a4ca486c932507da03e409c91df00ba06e495b40358002000c01a801080931ddc000808b0382000c008875911f2223c4028049039e03d2024c0010006004499490d907da03b409c925d00ba06e4024402581760244001802480971bf402d80650096015433c803b00bd012e37e800503360a3415a804b01210196001806080c7006407f405b8006016c030c123003206a202dc08b00ab1bf4002809103361a9c001916502e6062c0be854700b623c402a8379121e239c45f8a7907d20ad4146818c80ab0c4437e805516b247848948dd70876368a02dc8c30f7a1aec5ce871e80a3038403e93ae8093079c0bd403587da065a019c003023d003e0038033001e008a019c01900460eb43ac8027007a00cc024819701fa03b4087803504ea0df439983871be623c43ef81e710520ebc20e814108350126011801d00460e2401983ad01ea00d601381c5007a1d640a6803500d620c41da82bd012100d61d6817d004e07140a6875900ba06e40ee80c103ce12ec01a818b009202ec3bb8052806b027483b84f28067008c1f68023007a0eb4013819701da043c13a80330ef200b408a818914c100ce01180270f0600f408780ed04ea03f41be83ad032e1d6406b926f0fbe20140f3841d00661054095802d070e1c0c0288034807b1d640138f83203e022c381841d0ef200f401580fd06fa39243ef81ab0a8609a41dd403d87da0544881402b8c6600f2011c003004e03dc93d80450c7e19840dc817d00a200640118120804f42d42f9856f0006016c2ce807d0ef23dd401591650122066c013813f005e00640be817326ba04ec0c483ed007d016e0cd876d0ade117404885f3091206e490f40278be64254843809108ba01f43bc8026801f0eb40b9400b801604b43aa817301ee1dec0ab837d122239fc48b8efb11ce23040cd946507d211149ae9495218e0d7c0be811f08ba117c23284e9056e1c1c2a4808b1b1e02340ff400b805e03dc1ff8017008e022c02880f707fe005c04587550ef61df4424800b0c7e122c4a381e70976016c381800f0b6e3bc4079400f8cca199c3d4815b001e03c42a68121237a02ec37d81b480b71d540b9877b2929002e1ff80170eaa05cc3bd800b2929016602e89ca809f49ec47c88b703ae05cc022801b009e032202bc0c90dfa01dc0be811f24f6001c091877b122e3c040b98911107e006c02788730ace03a409f84250121014e48888c90159013e08f927b11f222dc48b8f0111e221ec488883f09ce022c0eb817d0042013c0ee8191026e059c25d90d91ce243d2027c1e7014621cc091403f81e6044c022403d800649ec00d878900c61de41f680f3025a010c022891101ee014431f8efb06fa183c2db8eb32796079c09180bb05fa105c225841880770244001817d00c61de40e4818a806f049431f81b9009a1a0a019c0ed021e))) (q (q (ReplayFast.packedGroup 5 0x2c0918023026e001c0be81671a75001e004815b0f5218cc4d3847b0355001600080bb0eee000c93d88f9111e001c08f8043004604dc2b281ab002217b42c885d702ce1174002401181761ddc0008003000e03cc08f927b0086008c09b856501ee0df4022863f0032065c00683c30d520242006c00304ea05f410c848b0115001e001818d0002000c93d800901761ddc00385650ace022c016800d01ea055412e927103b9003600080030041001e00080030042000c00080f5000649ec05d877700021df41f681ab100e001c008800d04ba00747fc8062801b000c93d80bb0eee23c4004800f0dfe0244071819a800f000c0aa800324f602ec3bb88f9111e16442f685d7000202ec3bb800324f623e444790d908ba06ac0be800580121ea4319855900ce0cc404386988003006400380010a3a00043ac80050ef623c44148013001a0fb407e8301002e3a32006c00d0121005e1918188802700043ac877b0efa20dc4788829122220fc46b88e70012139c00d821701760fb40a4815100260bf48558ff303ce092c2108017056a009407e837d05760cbc74a949501f6028428f801e804b0bf485581e70eb21dec488883f03560024069830f06163f8c0a9827d0331005e24a8e8d027e442407e401380121dec0cd801326ba0242009c2b51cfa0622006c6a90ef6041c00440058352000600980010006048a000c013000a003400040138006048420f927b0ef62444020883f03ce3a4c17e801300123f8c8b68269018d004e07b8017002605ca00bc3ff002e0022010c14d01e900760d58047001200b40dc805d03ba41444dc40118012022c31985f91f061de4570902f0e0625240a2400980021dec00488b11cfe0242004c0030042002401381ab02aa00440d880010ef600543ac88f9114e00742a3800900723de413481e70052058c01240298022000c000877b0eb223e4453801d29da03d2012d3eb053a08d2010c01d002200540d885470012009c00180010ef604dc320868704ea06ac079816322ca0a9a00ec0110362002400a800107fe01f4070801d0976029c0c3863f01d6008445892330bae02da010c00900fa038400e84bb030e079c00180011082063c0d7401d801200440d8801500060004070807d0ef6459401840098006062c001802900060634004801d00060044010827501e90086001800100221dec93d8911107e00740108ff305fa00940f380090efa201c42a801529ca10f4a6485d9003203d41f68379037a05540cb81dd050e4aba010c02503ce002400880150a8e00043bd800324f623c43de8047033a00843c194e503ba023a012c0010ef6007400881ab0012) (ReplayFast.packedGroup 3 0x3fc641825c8017000400183ad01ea1d6400286d1003200241f680d10ef2245c418877d02fe1bec0c183b5070e002c188806726860972005c0050da20064004800307da0344000817f000e0eb407a87590ef2245c780947b08ba159c2f685d70efa201c00781cd0199001e0e58003806600040e180030eae0004021804501ee18fc0038023026e1594006800b27421c9c037817d02ce52d445988bb112e21542da94c901220f2400c80d914f1002e00087570086002c0918023026e1594023816501ee011431f815b000a213c44a94c90032065c0bc81670f52199401589a7146d001e00287570002011431f8043008e)) (q (ReplayFast.packedGroup 1 0xbc0044001802a001c00080030eb20eb400286d1001200641f680f502fe03443bc8567122e1df42f68f01100e175ca3d845d00160ad40c4840d039a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42396 : (runProg 6 (evenMask 217) (s42396,get4 s42396 0) p42396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h64 h84 h94 h96 h100 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42396 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z631,(R Z4631 u115 115),Z631,Z631⟩,⟨Z1461,(R Z5468 u115 115),Z1461,Z1461⟩,⟨(R u100 Z2283 100),Z6723,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨(R u84 Z184 84),Z3689,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z791,Z4817,Z791,Z791⟩,⟨(R Z1787 u36 36),Z5708,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2472,Z7508,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z341 7),Z3859,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1032,(R Z5027 u124 124),Z1032,Z1032⟩,⟨Z1962,(R (R Z5853 u114 114) u115 115),Z1962,Z1962⟩,(R (R Z2821 u114 114) u120 120)⟩,⟨⟨Z503,Z4286,Z503,Z503⟩,⟨(R u84 Z1209 84),Z5363,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2131,Z6202,Z2131,Z2131⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z675 u30 30) u46 46),(R (R Z4700 u115 115) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 Z1555 32),(R Z5486 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2344 u125 125),Z6888,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z269,Z3735,Z269,Z269⟩,⟨(R u65 Z840 65),(R Z4871 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5755 u114 114),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z2505⟩,⟨⟨(R u1 Z389 1),(R Z3955 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1075,(R Z5206 u124 124),Z1075,Z1075⟩,⟨(R u7 Z1990 7),Z5911,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2933 57)⟩,⟨⟨Z541,Z4328,Z541,Z541⟩,⟨(R u121 Z1274 121),(R Z5380 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2186,Z6326,Z2186,Z2186⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z707 7),(R Z4749 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5532,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z6923,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z304 7),Z3778,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z885 u20 20),(R Z4899 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1893,(R Z5779 u115 115),Z1893,Z1893⟩,Z2629⟩,⟨⟨Z444,(R Z4044 u124 124),Z444,Z444⟩,⟨Z1118,(R Z5275 u124 124),Z1118,Z1118⟩,⟨Z2024,Z5994,Z2024,Z2024⟩,(R u121 Z2953 121)⟩,⟨⟨(R u28 Z563 28),(R Z4361 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1341,Z5399,Z1341,Z1341⟩,⟨Z2230,Z6418,Z2230,Z2230⟩,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3642,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z746 71),(R Z4794 u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,(R Z5560 u114 114),Z1720,Z1720⟩,⟨(R u127 Z2433 127),Z7078,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3823,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z945 84),Z4956,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1921,(R (R Z5814 u120 120) u124 124),Z1921,Z1921⟩,Z2748⟩,⟨⟨Z478,(R Z4235 u115 115),Z478,Z478⟩,⟨(R u7 Z1149 7),Z5319,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2080 u120 120),Z6058,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z596 u92 92),(R Z4568 u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1388 u92 92),Z5424,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2249,Z6574,Z2249,Z2249⟩,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z641,(R Z4655 u115 115),Z641,Z641⟩,⟨(R Z1472 u30 30),Z5473,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2310,Z6744,Z2310,Z2310⟩⟩,⟨⟨Z194,Z3708,Z194,Z194⟩,⟨Z802,(R Z4824 u124 124),Z802,Z802⟩,⟨Z1791,(R Z5720 u115 115),Z1791,Z1791⟩,⟨(R (R Z2480 u46 46) u64 64),Z7783,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z3863,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1051,Z5038,Z1051,Z1051⟩,⟨Z1968,(R (R (R Z5860 u114 114) u120 120) u124 124),Z1968,Z1968⟩,Z2832⟩,⟨⟨Z517,(R Z4295 u115 115),Z517,Z517⟩,⟨(R u57 Z1239 57),(R Z5367 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,Z6250,Z2145,Z2145⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3531,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z679,(R Z4714 u124 124),Z679,Z679⟩,⟨(R u127 Z1592 127),(R Z5491 u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2377 126),Z6893,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z287,Z3750,Z287,Z287⟩,⟨(R u65 Z849 65),Z4876,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5759 u124 124),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u57 Z2512 57)⟩,⟨⟨Z410,Z3988,Z410,Z410⟩,⟨Z1082,(R Z5216 u114 114),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5943,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z546,Z4336,Z546,Z546⟩,⟨(R u121 Z1280 121),(R Z5385 u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2190,Z6347,Z2190,Z2190⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z716 7),Z4775,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R Z5540 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2408,Z6937,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z309 7),Z3784,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z901 84),Z4937,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1898,(R Z5791 u115 115),Z1898,Z1898⟩,(R Z2635 u52 52)⟩,⟨⟨Z453,Z4064,Z453,Z453⟩,⟨(R Z1127 u94 94),(R Z5290 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2046,Z6010,Z2046,Z2046⟩,(R u121 Z2961 121)⟩,⟨⟨Z573,Z4392,Z573,Z573⟩,⟨(R u28 Z1347 28),(R Z5404 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2235,Z6474,Z2235,Z2235⟩,Z3357⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3649,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z758,Z4799,Z758,Z758⟩,⟨(R Z1734 u36 36),(R Z5566 u114 114),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2438,Z7266,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z329 71),Z3828,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z999 84),(R Z4963 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1925,(R Z5824 u114 114),Z1925,Z1925⟩,Z2757⟩,⟨⟨Z482,Z4255,Z482,Z482⟩,⟨(R u71 Z1165 71),Z5323,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z6070,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3033 57)⟩,⟨⟨Z603,(R Z4582 u124 124),Z603,Z603⟩,⟨(R Z1392 u92 92),Z5454,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2258,Z6602,Z2258,Z2258⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z649,(R (R Z4685 u114 114) u124 124),Z649,Z649⟩,⟨Z1490,Z5477,Z1490,Z1490⟩,⟨(R Z2319 u46 46),Z6789,(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3715,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z808 u96 96),Z4861,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1817 u115 115),(R Z5736 u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z2489⟩,⟨⟨(R u71 Z365 71),Z3873,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1058,(R (R Z5049 u115 115) u124 124),Z1058,Z1058⟩,⟨Z1974,(R (R Z5869 u120 120) u124 124),Z1974,Z1974⟩,(R u127 Z2865 127)⟩,⟨⟨Z523,Z4299,Z523,Z523⟩,⟨(R u57 Z1251 57),(R Z5371 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2161 u46 46),Z6274,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z689,Z4735,Z689,Z689⟩,⟨(R u127 Z1598 127),(R (R Z5496 u114 114) u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2386 126),Z6897,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z291,Z3759,Z291,Z291⟩,⟨(R u65 Z856 65),Z4885,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5766 u124 124),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u65 Z422 65),Z4012,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5225,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z5970,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2943 57)⟩,⟨⟨Z553,(R Z4346 u114 114),Z553,Z553⟩,⟨(R u28 Z1291 28),Z5390,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2200,Z6366,Z2200,Z2200⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z723 7),Z4784,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5546 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2423,Z6976,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z316 7),Z3801,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z917,Z4944,Z917,Z917⟩,⟨Z1903,(R Z5799 u120 120),Z1903,Z1903⟩,Z2719⟩,⟨⟨Z461,Z4088,Z461,Z461⟩,⟨(R u7 Z1135 7),(R (R Z5304 u115 115) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u36 36),Z6026,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2965⟩,⟨⟨Z579,(R Z4416 u124 124),Z579,Z579⟩,⟨Z1358,(R (R Z5409 u115 115) u120 120),Z1358,Z1358⟩,⟨Z2239,Z6506,Z2239,Z2239⟩,Z3375⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,⟨(R u32 Z772 32),Z4805,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1743,(R Z5573 u114 114),Z1743,Z1743⟩,⟨(R u127 Z2443 127),Z7303,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z333 71),Z3833,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4977 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5833 u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2766 u125 125)⟩,⟨⟨Z486,Z4272,Z486,Z486⟩,⟨(R u71 Z1172 71),Z5330,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z6083,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3060 121)⟩,⟨⟨Z615,Z4596,Z615,Z615⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5459 u115 115),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2269,Z6630,Z2269,Z2269⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z653,(R Z4695 u115 115),Z653,Z653⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5482 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2334,Z6884,Z2334,Z2334⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3722,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u1 Z814 1),(R Z4865 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1848 100),(R (R Z5745 u115 115) u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2501⟩,⟨⟨(R u71 Z369 71),Z3877,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1067,Z5198,Z1067,Z1067⟩,⟨(R u7 Z1981 7),Z5891,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z531,(R Z4306 u124 124),Z531,Z531⟩,⟨(R u121 Z1265 121),(R Z5376 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2177,Z6306,Z2177,Z2177⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨Z35,Z3581,Z35,Z35⟩,⟨(R Z702 u94 94),Z4744,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u32 Z1614 32),(R (R Z5501 u115 115) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u126 Z2393 126),Z6909,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z295,Z3763,Z295,Z295⟩,⟨Z873,(R Z4890 u114 114),Z873,Z873⟩,⟨(R u100 Z1866 100),(R Z5771 u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R Z2581 u52 52) u54 54)⟩,⟨⟨(R u65 Z430 65),(R Z4031 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1106,(R Z5266 u124 124),Z1106,Z1106⟩,⟨(R u71 Z2019 71),Z5978,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u28 Z558 28),(R Z4351 u115 115),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5394 u120 120),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2222,Z6382,Z2222,Z2222⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z739 71),Z4790,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),Z5551,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2428,Z7049,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z320 71),Z3808,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z941 u20 20),Z4948,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1911,(R (R Z5805 u114 114) u124 124),Z1911,Z1911⟩,(R Z2741 u54 54)⟩,⟨⟨Z472,Z4189,Z472,Z472⟩,⟨(R u7 Z1143 7),Z5313,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2067 100),Z6041,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z590,Z4554,Z590,Z590⟩,⟨Z1381,(R (R Z5415 u120 120) u124 124),Z1381,Z1381⟩,⟨Z2243,Z6518,Z2243,Z2243⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3674,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u32 Z778 32),Z4809,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1756,(R (R Z5578 u115 115) u120 120),Z1756,Z1756⟩,⟨Z2454,Z7457,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z337 7),Z3840,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5016 u115 115),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1951,(R (R Z5845 u115 115) u124 124),Z1951,Z1951⟩,(R Z2771 u125 125)⟩,⟨⟨Z490,Z4280,Z490,Z490⟩,⟨Z1182,(R Z5334 u114 114),Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6133,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z624,(R Z4613 u124 124),Z624,Z624⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5464,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2275,Z6670,Z2275,Z2275⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z632,(R Z4642 u124 124),Z632,Z632⟩,⟨Z1464,Z5469,Z1464,Z1464⟩,⟨(R u100 Z2286 100),Z6725,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨(R u100 Z185 100),Z3691,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z795,Z4818,Z795,Z795⟩,⟨(R Z1788 u36 36),Z5710,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7518,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z3860,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1044,(R Z5034 u124 124),Z1044,Z1044⟩,⟨Z1963,(R (R (R Z5854 u114 114) u115 115) u120 120),Z1963,Z1963⟩,Z2825⟩,⟨⟨Z512,Z4287,Z512,Z512⟩,⟨(R u84 Z1220 84),Z5364,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2136,Z6218,Z2136,Z2136⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3524,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z676 u30 30) u46 46),(R (R Z4701 u115 115) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1579 u63 63),(R Z5488 u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2345 u125 125),Z6889,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z270,Z3737,Z270,Z270⟩,⟨(R u65 Z843 65),Z4872,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1853 100),(R Z5756 u115 115),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2506⟩,⟨⟨(R u1 Z392 1),Z3974,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1076,Z5212,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5923,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2935 57)⟩,⟨⟨Z543,Z4330,Z543,Z543⟩,⟨(R u121 Z1276 121),Z5382,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,Z6331,Z2187,Z2187⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z710 7),Z4768,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5534,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2403,Z6925,Z2403,Z2403⟩⟩,⟨⟨(R u7 Z305 7),Z3780,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z887 u20 20),(R (R Z4901 u120 120) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1894,(R (R Z5781 u115 115) u124 124),Z1894,Z1894⟩,Z2632⟩,⟨⟨Z447,Z4058,Z447,Z447⟩,⟨(R Z1123 u94 94),Z5278,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,(R u121 Z2955 121)⟩,⟨⟨Z564,(R Z4362 u124 124),Z564,Z564⟩,⟨(R u28 Z1342 28),(R Z5400 u120 120),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2232,Z6426,Z2232,Z2232⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z748 71),Z4795,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z5562,Z1729,Z1729⟩,⟨Z2434,Z7158,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z326 71),Z3824,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z948 84),(R Z4960 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1922,Z5819,Z1922,Z1922⟩,Z2749⟩,⟨⟨Z479,(R Z4246 u124 124),Z479,Z479⟩,⟨(R u71 Z1158 71),Z5320,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z6059,Z2083,Z2083⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z597 u92 92),(R Z4571 u115 115),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1389 u92 92),(R Z5425 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2252,Z6578,Z2252,Z2252⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z644,(R Z4666 u124 124),Z644,Z644⟩,⟨Z1484,Z5474,Z1484,Z1484⟩,⟨Z2313,Z6749,Z2313,Z2313⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3710,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z805 u96 96),(R Z4857 u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1792 100),(R Z5723 u124 124),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2484,Z7837,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z362 71),Z3864,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1053,(R Z5040 u124 124),Z1053,Z1053⟩,⟨Z1971,(R (R Z5863 u115 115) u120 120),Z1971,Z1971⟩,(R Z2849 u63 63)⟩,⟨⟨Z518,(R Z4296 u115 115),Z518,Z518⟩,⟨(R u57 Z1242 57),(R Z5368 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z6257,Z2151,Z2151⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z680,(R Z4716 u124 124),Z680,Z680⟩,⟨(R u127 Z1594 127),(R Z5492 u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2380 126),Z6894,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z288,Z3754,Z288,Z288⟩,⟨(R u65 Z851 65),(R Z4881 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1857 100),(R Z5762 u114 114),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u57 Z2518 57)⟩,⟨⟨(R u65 Z415 65),Z3990,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1088,(R Z5217 u115 115),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5954,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u28 Z549 28),Z4340,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1282,Z5386,Z1282,Z1282⟩,⟨Z2194,Z6354,Z2194,Z2194⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z719 7),Z4777,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5542,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2412,Z6941,Z2412,Z2412⟩⟩,⟨⟨(R u7 Z312 7),Z3786,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z902 84),Z4941,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1899,(R Z5794 u124 124),Z1899,Z1899⟩,(R Z2636 u52 52)⟩,⟨⟨Z456,Z4082,Z456,Z456⟩,⟨(R Z1128 u94 94),(R Z5296 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2050,Z6014,Z2050,Z2050⟩,(R u121 Z2962 121)⟩,⟨⟨Z574,(R Z4403 u115 115),Z574,Z574⟩,⟨(R u28 Z1348 28),(R (R Z5405 u114 114) u120 120),(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2236,Z6490,Z2236,Z2236⟩,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3651,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u32 Z768 32),Z4802,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R Z1735 u36 36),(R Z5569 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u127 Z2439 127),Z7267,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z330 71),Z3829,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4964 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1928,(R (R Z5826 u114 114) u124 124),Z1928,Z1928⟩,Z2758⟩,⟨⟨Z483,Z4256,Z483,Z483⟩,⟨(R u71 Z1167 71),(R Z5324 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),Z6071,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z3034 57)⟩,⟨⟨Z605,(R Z4583 u124 124),Z605,Z605⟩,⟨Z1393,Z5455,Z1393,Z1393⟩,⟨Z2261,Z6606,Z2261,Z2261⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z650,(R (R Z4686 u114 114) u124 124),Z650,Z650⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5478 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2320 u46 46),Z6857,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3716,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z809 u96 96),(R Z4862 u114 114),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1845 100),(R (R Z5741 u114 114) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2493⟩,⟨⟨(R u71 Z366 71),Z3874,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1060,(R Z5052 u124 124),Z1060,Z1060⟩,⟨Z1975,Z5875,Z1975,Z1975⟩,(R u127 Z2866 127)⟩,⟨⟨Z525,Z4300,Z525,Z525⟩,⟨(R u57 Z1253 57),Z5373,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2162 u46 46),Z6294,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z696,Z4736,Z696,Z696⟩,⟨(R Z1600 u96 96),(R (R Z5497 u114 114) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2388 126),Z6898,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z292,Z3760,Z292,Z292⟩,⟨Z859,(R Z4886 u120 120),Z859,Z859⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5768 u114 114),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u65 Z424 65),Z4022,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5227,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z5971,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u28 Z554 28),(R Z4348 u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1302 28),(R Z5391 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2207,Z6370,Z2207,Z2207⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z725 7),Z4785,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z5547,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2425 u63 63),Z6978,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),Z3803,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z935,Z4945,Z935,Z935⟩,⟨Z1905,(R Z5800 u124 124),Z1905,Z1905⟩,Z2731⟩,⟨⟨Z467,(R Z4103 u115 115),Z467,Z467⟩,⟨(R u7 Z1137 7),(R (R Z5305 u115 115) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2057 100),Z6029,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z581,(R Z4535 u115 115),Z581,Z581⟩,⟨Z1359,(R (R Z5410 u115 115) u124 124),Z1359,Z1359⟩,⟨Z2240,Z6510,Z2240,Z2240⟩,Z3380⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3666,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z773,Z4806,Z773,Z773⟩,⟨(R u100 Z1749 100),(R (R Z5574 u114 114) u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u127 Z2444 127),Z7349,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,⟨(R u84 Z1008 84),(R Z5010 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5835 u120 120) u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2767 u125 125)⟩,⟨⟨Z487,Z4274,Z487,Z487⟩,⟨(R u71 Z1174 71),Z5331,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6086,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u28 Z3081 28)⟩,⟨⟨Z618,(R Z4600 u114 114),Z618,Z618⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5460,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u100 Z2270 100),Z6634,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z654,(R Z4696 u115 115),Z654,Z654⟩,⟨(R Z1499 u125 125),(R Z5483 u115 115),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z6885,Z2336,Z2336⟩⟩,⟨⟨Z247,Z3729,Z247,Z247⟩,⟨(R u1 Z817 1),(R Z4866 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1849 100),(R Z5748 u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2502⟩,⟨⟨(R u71 Z370 71),Z3878,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1070,Z5199,Z1070,Z1070⟩,⟨(R u7 Z1984 7),Z5899,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z532,(R Z4307 u124 124),Z532,Z532⟩,⟨(R u121 Z1268 121),(R Z5377 u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2180,Z6307,Z2180,Z2180⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3582,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z703 u94 94),(R Z4745 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5503 u120 120),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u126 Z2394 126),Z6911,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z296,Z3764,Z296,Z296⟩,⟨Z881,(R (R Z4891 u114 114) u120 120),Z881,Z881⟩,⟨Z1871,(R Z5772 u124 124),Z1871,Z1871⟩,(R (R Z2582 u52 52) u54 54)⟩,⟨⟨(R u65 Z431 65),(R Z4032 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1108,Z5268,Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z5982,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u28 Z560 28),Z4354,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5395 u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2224,Z6386,Z2224,Z2224⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z740 71),Z4791,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1706,Z5552,Z1706,Z1706⟩,⟨Z2429,Z7059,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z321 71),Z3818,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z942 u20 20),(R Z4950 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1914,(R (R Z5808 u115 115) u120 120),Z1914,Z1914⟩,(R Z2743 u54 54)⟩,⟨⟨Z473,Z4191,Z473,Z473⟩,⟨(R u7 Z1145 7),Z5316,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2069 100),Z6042,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z593 u92 92),Z4556,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1384,Z5420,Z1384,Z1384⟩,⟨Z2245,Z6519,Z2245,Z2245⟩,Z3386⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3675,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z780,(R Z4810 u120 120),Z780,Z780⟩,⟨(R Z1763 u114 114),(R (R Z5579 u115 115) u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2459,Z7475,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z338 7),Z3841,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5017,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1953,(R Z5847 u120 120),Z1953,Z1953⟩,(R u126 Z2806 126)⟩,⟨⟨Z491,Z4282,Z491,Z491⟩,⟨(R u32 Z1191 32),Z5336,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2125 121),Z6138,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z625,(R Z4614 u124 124),Z625,Z625⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5465,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u100 Z2277 100),Z6690,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z635,(R Z4644 u124 124),Z635,Z635⟩,⟨(R Z1469 u30 30),(R Z5470 u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2291 u124 124),Z6726,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3696,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z797,Z4819,Z797,Z797⟩,⟨(R Z1789 u36 36),(R Z5715 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7639,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z3861,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1046,(R Z5036 u114 114),Z1046,Z1046⟩,⟨Z1965,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1965,Z1965⟩,Z2826⟩,⟨⟨Z514,Z4288,Z514,Z514⟩,⟨(R (R Z1232 u96 96) u120 120),Z5365,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2138,Z6219,Z2138,Z2138⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z677 u30 30) u46 46),(R (R Z4703 u115 115) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1590,(R Z5489 u115 115),Z1590,Z1590⟩,⟨(R Z2346 u125 125),Z6890,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z284,Z3738,Z284,Z284⟩,⟨(R u65 Z845 65),(R Z4873 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5757,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z2507⟩,⟨⟨(R u1 Z395 1),Z3976,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1077,Z5213,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5927,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2936 57)⟩,⟨⟨Z544,Z4332,Z544,Z544⟩,⟨(R u121 Z1277 121),Z5383,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2188,Z6335,Z2188,Z2188⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z713 7),Z4769,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z5536 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2405,Z6928,Z2405,Z2405⟩⟩,⟨⟨(R u7 Z306 7),Z3782,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z891 84),Z4927,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1895,(R Z5784 u124 124),Z1895,Z1895⟩,Z2633⟩,⟨⟨Z450,Z4060,Z450,Z450⟩,⟨(R Z1124 u94 94),(R Z5280 u115 115),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2038,Z6002,Z2038,Z2038⟩,(R u121 Z2956 121)⟩,⟨⟨(R u28 Z565 28),(R Z4363 u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1343 28),(R Z5401 u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2233,Z6434,Z2233,Z2233⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z749 71),(R Z4796 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1731,(R Z5563 u120 120),Z1731,Z1731⟩,⟨(R u127 Z2435 127),Z7198,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3826,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z969 u115 115),(R Z4961 u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1923,(R Z5820 u120 120),Z1923,Z1923⟩,Z2752⟩,⟨⟨Z480,(R Z4248 u124 124),Z480,Z480⟩,⟨(R u71 Z1161 71),(R Z5321 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),Z6065,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z598 u92 92),(R Z4572 u115 115),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1390 u92 92),Z5427,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2254,Z6586,Z2254,Z2254⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z646,(R Z4668 u124 124),Z646,Z646⟩,⟨Z1485,(R Z5475 u114 114),Z1485,Z1485⟩,⟨(R Z2316 u46 46),Z6760,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3712,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z806,Z4859,Z806,Z806⟩,⟨(R u100 Z1793 100),(R Z5730 u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2485⟩,⟨⟨(R u71 Z363 71),Z3866,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1054,(R (R Z5045 u114 114) u124 124),Z1054,Z1054⟩,⟨Z1972,(R (R Z5864 u115 115) u124 124),Z1972,Z1972⟩,(R Z2850 u63 63)⟩,⟨⟨Z519,Z4297,Z519,Z519⟩,⟨(R u57 Z1248 57),Z5369,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2157 u46 46),Z6266,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z683,(R (R Z4722 u120 120) u124 124),Z683,Z683⟩,⟨(R u127 Z1595 127),(R (R Z5494 u114 114) u115 115),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2382 126),Z6895,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z289,Z3756,Z289,Z289⟩,⟨(R u65 Z853 65),(R Z4883 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5763 u115 115),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u57 Z2521 57)⟩,⟨⟨(R u65 Z418 65),Z3992,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5218,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z5963,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z551,Z4342,Z551,Z551⟩,⟨Z1288,(R Z5387 u120 120),Z1288,Z1288⟩,⟨Z2196,Z6358,Z2196,Z2196⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z720 7),(R Z4778 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5543,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2414,Z6942,Z2414,Z2414⟩⟩,⟨⟨(R u7 Z314 7),Z3787,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z904 84),Z4942,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1900,(R Z5796 u114 114),Z1900,Z1900⟩,(R Z2637 u52 52)⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,⟨Z1129,(R (R Z5298 u114 114) u115 115),Z1129,Z1129⟩,⟨(R Z2052 u36 36),Z6015,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2963 121)⟩,⟨⟨Z576,Z4408,Z576,Z576⟩,⟨(R u28 Z1349 28),(R (R Z5406 u114 114) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2237,Z6498,Z2237,Z2237⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3661,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u32 Z770 32),Z4803,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u100 Z1739 100),(R Z5570 u124 124),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2440,Z7278,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z331 71),Z3830,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1002 84),Z4969,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,(R (R Z5829 u115 115) u120 120),Z1931,Z1931⟩,Z2761⟩,⟨⟨Z484,Z4258,Z484,Z484⟩,⟨(R u71 Z1169 71),(R Z5325 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),Z6074,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z606,(R Z4584 u124 124),Z606,Z606⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5457,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2264 u36 36),Z6614,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z651,(R (R Z4687 u114 114) u124 124),Z651,Z651⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5479 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2325,Z6858,Z2325,Z2325⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3718,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z810 u96 96),(R Z4863 u115 115),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z1846 100),(R Z5743 u115 115),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2495⟩,⟨⟨(R u71 Z367 71),Z3875,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1062,(R (R Z5054 u120 120) u124 124),Z1062,Z1062⟩,⟨Z1976,Z5879,Z1976,Z1976⟩,(R (R Z2874 u115 115) u120 120)⟩,⟨⟨Z526,(R Z4304 u120 120),Z526,Z526⟩,⟨(R u57 Z1254 57),Z5374,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2166,Z6299,Z2166,Z2166⟩,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3569,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z699 u94 94),Z4741,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5499 u115 115),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u126 Z2390 126),Z6900,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z293,Z3761,Z293,Z293⟩,⟨Z864,(R Z4887 u124 124),Z864,Z864⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5769 u115 115),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R (R Z2556 u114 114) u115 115)⟩,⟨⟨(R u65 Z427 65),Z4024,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1103,(R Z5229 u114 114),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5974,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z555,(R Z4349 u115 115),Z555,Z555⟩,⟨(R Z1313 u30 30),(R Z5392 u115 115),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2212,Z6374,Z2212,Z2212⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z733 71),Z4788,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),(R Z5548 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2426 u63 63),Z6988,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),Z3805,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z938 u20 20),(R Z4946 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1908,(R (R Z5802 u114 114) u115 115),Z1908,Z1908⟩,Z2735⟩,⟨⟨Z469,(R Z4114 u124 124),Z469,Z469⟩,⟨(R u7 Z1139 7),(R Z5308 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,Z6030,Z2058,Z2058⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z583,(R Z4546 u124 124),Z583,Z583⟩,⟨Z1378,(R Z5412 u120 120),Z1378,Z1378⟩,⟨Z2241,Z6514,Z2241,Z2241⟩,Z3382⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3670,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u32 Z774 32),(R Z4807 u114 114),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1751 100),(R (R Z5575 u114 114) u124 124),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u127 Z2446 127),Z7384,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3837,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5012,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5841 u114 114) u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z2769 u125 125)⟩,⟨⟨Z488,Z4276,Z488,Z488⟩,⟨(R u71 Z1175 71),Z5332,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z6087,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z620,(R Z4603 u115 115),Z620,Z620⟩,⟨(R u28 Z1404 28),(R Z5461 u120 120),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2272,Z6638,Z2272,Z2272⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z657,(R (R Z4698 u115 115) u120 120),Z657,Z657⟩,⟨Z1553,Z5484,Z1553,Z1553⟩,⟨Z2339,Z6886,Z2339,Z2339⟩⟩,⟨⟨Z267,Z3732,Z267,Z267⟩,⟨(R u1 Z819 1),Z4869,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5750 u120 120) u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z2503⟩,⟨⟨Z386,Z3879,Z386,Z386⟩,⟨Z1072,Z5200,Z1072,Z1072⟩,⟨(R u7 Z1986 7),Z5903,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z535,(R Z4308 u124 124),Z535,Z535⟩,⟨(R u121 Z1270 121),Z5378,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2183,Z6318,Z2183,Z2183⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3583,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z704 u94 94),(R Z4746 u115 115),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5504 u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2396,Z6912,Z2396,Z2396⟩⟩,⟨⟨Z297,Z3775,Z297,Z297⟩,⟨Z882,(R (R Z4892 u114 114) u124 124),Z882,Z882⟩,⟨Z1879,(R (R Z5776 u114 114) u120 120),Z1879,Z1879⟩,(R Z2585 u54 54)⟩,⟨⟨Z436,(R Z4041 u124 124),Z436,Z436⟩,⟨Z1109,Z5269,Z1109,Z1109⟩,⟨(R u71 Z2022 71),Z5986,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2951 121)⟩,⟨⟨Z561,Z4356,Z561,Z561⟩,⟨(R Z1339 u94 94),(R Z5397 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2226,Z6390,Z2226,Z2226⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z742 71),Z4792,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R Z5557 u124 124),Z1712,Z1712⟩,⟨(R u127 Z2430 127),Z7064,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3821,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z943,Z4952,Z943,Z943⟩,⟨Z1919,(R (R Z5809 u115 115) u124 124),Z1919,Z1919⟩,(R Z2744 u54 54)⟩,⟨⟨Z476,Z4192,Z476,Z476⟩,⟨(R u7 Z1146 7),Z5317,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z6043,Z2071,Z2071⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z594,Z4562,Z594,Z594⟩,⟨Z1385,Z5421,Z1385,Z1385⟩,⟨Z2246,Z6530,Z2246,Z2246⟩,Z3388⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3677,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z785,(R Z4811 u124 124),Z785,Z785⟩,⟨Z1765,(R Z5582 u124 124),Z1765,Z1765⟩,⟨Z2461,Z7476,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z339 7),Z3854,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1023,(R Z5019 u124 124),Z1023,Z1023⟩,⟨Z1954,(R Z5848 u124 124),Z1954,Z1954⟩,(R u126 Z2807 126)⟩,⟨⟨Z492,Z4284,Z492,Z492⟩,⟨(R u32 Z1197 32),(R Z5337 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2126 121),Z6173,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z628,(R Z4615 u124 124),Z628,Z628⟩,⟨(R u28 (R Z1418 u20 20) 28),Z5466,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨(R u100 Z2279 100),Z6698,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z637,(R Z4652 u114 114),Z637,Z637⟩,⟨(R Z1470 u30 30),(R Z5471 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,Z6731,Z2295,Z2295⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3707,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z799,(R Z4820 u114 114),Z799,Z799⟩,⟨(R Z1790 u36 36),Z5718,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7674,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z3862,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1049,(R Z5037 u115 115),Z1049,Z1049⟩,⟨Z1966,(R (R Z5858 u114 114) u124 124),Z1966,Z1966⟩,Z2831⟩,⟨⟨Z515,(R Z4292 u114 114),Z515,Z515⟩,⟨Z1235,Z5366,Z1235,Z1235⟩,⟨Z2140,Z6222,Z2140,Z2140⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3530,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z678 u30 30) u46 46),(R (R Z4704 u115 115) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1591,Z5490,Z1591,Z1591⟩,⟨(R Z2347 u125 125),Z6892,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z286,Z3739,Z286,Z286⟩,⟨(R u65 Z847 65),(R Z4874 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1855 100),(R Z5758 u120 120),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u1 Z398 1),Z3986,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1079,Z5215,Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z5935,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2938 57)⟩,⟨⟨Z545,Z4334,Z545,Z545⟩,⟨(R u121 Z1279 121),(R Z5384 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6338,Z2189,Z2189⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z714 7),Z4774,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1674 1),(R Z5539 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2406,Z6934,Z2406,Z2406⟩⟩,⟨⟨(R u7 Z308 7),Z3783,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z892 84),(R Z4935 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,(R (R Z5786 u120 120) u124 124),Z1897,Z1897⟩,(R Z2634 u52 52)⟩,⟨⟨Z452,Z4062,Z452,Z452⟩,⟨(R Z1126 u94 94),(R Z5283 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2044,Z6006,Z2044,Z2044⟩,(R u121 Z2957 121)⟩,⟨⟨(R u28 Z566 28),(R Z4364 u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1346 28),(R (R Z5403 u114 114) u115 115),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2234,Z6450,Z2234,Z2234⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3647,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z751 71),(R Z4797 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1732,(R Z5564 u124 124),Z1732,Z1732⟩,⟨(R u127 Z2437 127),Z7234,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z328 71),Z3827,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z997 84),Z4962,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,(R Z5821 u124 124),Z1924,Z1924⟩,Z2755⟩,⟨⟨Z481,Z4254,Z481,Z481⟩,⟨(R u71 Z1163 71),(R Z5322 u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z6066,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3032 57)⟩,⟨⟨Z599,(R Z4581 u124 124),Z599,Z599⟩,⟨(R Z1391 u92 92),(R Z5429 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2255,Z6587,Z2255,Z2255⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z647,(R (R Z4675 u114 114) u115 115),Z647,Z647⟩,⟨Z1487,(R Z5476 u115 115),Z1487,Z1487⟩,⟨(R Z2318 u46 46),Z6772,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3713,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z807 u96 96),Z4860,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1796 100),(R Z5733 u115 115),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2487⟩,⟨⟨(R u71 Z364 71),Z3868,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1056,(R (R Z5048 u115 115) u120 120),Z1056,Z1056⟩,⟨Z1973,(R (R (R Z5866 u115 115) u120 120) u124 124),Z1973,Z1973⟩,(R Z2851 u63 63)⟩,⟨⟨Z522,Z4298,Z522,Z522⟩,⟨(R u57 Z1250 57),(R Z5370 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2159 u46 46),Z6271,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3559,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z685,(R (R Z4724 u120 120) u124 124),Z685,Z685⟩,⟨(R u127 Z1597 127),(R Z5495 u114 114),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2384 126),Z6896,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z290,Z3757,Z290,Z290⟩,⟨(R u65 Z854 65),(R Z4884 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1859 100),Z5764,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z2522 57)⟩,⟨⟨(R u65 Z421 65),Z4010,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5220 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z5966,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u28 Z552 28),Z4344,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1290 28),(R Z5388 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2198,Z6359,Z2198,Z2198⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z722 7),(R Z4782 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5544,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2422 u63 63),Z6955,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z3789,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z915 u114 114),Z4943,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1902,Z5798,Z1902,Z1902⟩,(R Z2638 u52 52)⟩,⟨⟨Z460,Z4086,Z460,Z460⟩,⟨(R u7 Z1132 7),(R (R Z5301 u114 114) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u36 36),Z6018,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z577,(R Z4414 u124 124),Z577,Z577⟩,⟨Z1352,(R Z5408 u115 115),Z1352,Z1352⟩,⟨Z2238,Z6502,Z2238,Z2238⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z771,Z4804,Z771,Z771⟩,⟨(R u100 Z1740 100),(R (R Z5572 u114 114) u115 115),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u127 Z2441 127),Z7298,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z332 71),Z3832,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4973 u114 114),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1937,(R (R Z5830 u115 115) u124 124),Z1937,Z1937⟩,Z2764⟩,⟨⟨Z485,Z4260,Z485,Z485⟩,⟨(R u71 Z1171 71),Z5329,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z6082,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z609,Z4594,Z609,Z609⟩,⟨(R u28 Z1398 28),(R Z5458 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2267 u36 36),Z6618,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z652,(R (R Z4688 u114 114) u124 124),Z652,Z652⟩,⟨(R (R Z1497 u94 94) u125 125),Z5481,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2332,Z6869,Z2332,Z2332⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3719,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z811,Z4864,Z811,Z811⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5744 u115 115) u120 120),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z2498⟩,⟨⟨(R u71 Z368 71),Z3876,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1064,Z5193,Z1064,Z1064⟩,⟨Z1977,Z5883,Z1977,Z1977⟩,Z2888⟩,⟨⟨Z529,(R Z4305 u124 124),Z529,Z529⟩,⟨Z1256,Z5375,Z1256,Z1256⟩,⟨Z2171,Z6305,Z2171,Z2171⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z701 u94 94),Z4742,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5500 u115 115) u120 120),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u126 Z2391 126),Z6901,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z294,Z3762,Z294,Z294⟩,⟨Z871,(R (R Z4889 u114 114) u115 115),Z871,Z871⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5770,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z2570⟩,⟨⟨(R u65 Z428 65),(R Z4028 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1105,(R Z5233 u124 124),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5975,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u28 Z556 28),(R Z4350 u115 115),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1322,Z5393,Z1322,Z1322⟩,⟨Z2220,Z6378,Z2220,Z2220⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z736 71),Z4789,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R Z5549 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2427 u63 63),Z7038,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),Z3806,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z940 u20 20),(R Z4947 u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1909,(R (R Z5804 u114 114) u120 120),Z1909,Z1909⟩,(R Z2740 u54 54)⟩,⟨⟨Z470,(R Z4116 u124 124),Z470,Z470⟩,⟨(R u7 Z1141 7),(R (R Z5310 u120 120) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2061 100),Z6031,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z585,(R Z4548 u124 124),Z585,Z585⟩,⟨Z1379,(R Z5413 u124 124),Z1379,Z1379⟩,⟨Z2242,Z6515,Z2242,Z2242⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3672,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u32 Z777 32),(R Z4808 u115 115),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 Z1753 100),(R Z5577 u115 115),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2449,Z7440,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z336 7),Z3839,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5014,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5844 u115 115) u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2770 u125 125)⟩,⟨⟨Z489,Z4278,Z489,Z489⟩,⟨Z1177,Z5333,Z1177,Z1177⟩,⟨(R u121 Z2121 121),Z6126,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z621,(R Z4604 u115 115),Z621,Z621⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5462 u124 124),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u100 Z2273 100),Z6654,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z663,(R (R Z4699 u115 115) u120 120),Z663,Z663⟩,⟨(R u32 Z1554 32),(R Z5485 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2342 u125 125),Z6887,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z268,Z3733,Z268,Z268⟩,⟨(R u1 Z823 1),(R Z4870 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1851 100),Z5754,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2504⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨Z1074,(R Z5202 u114 114),Z1074,Z1074⟩,⟨(R u7 Z1987 7),Z5907,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z540,Z4316,Z540,Z540⟩,⟨(R u121 Z1271 121),(R Z5379 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2185,Z6322,Z2185,Z2185⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z705,Z4747,Z705,Z705⟩,⟨Z1659,(R (R Z5506 u120 120) u124 124),Z1659,Z1659⟩,⟨Z2401,Z6920,Z2401,Z2401⟩⟩,⟨⟨Z298,Z3776,Z298,Z298⟩,⟨Z883,(R (R Z4896 u115 115) u124 124),Z883,Z883⟩,⟨Z1885,(R (R Z5777 u114 114) u124 124),Z1885,Z1885⟩,(R (R Z2586 u52 52) u54 54)⟩,⟨⟨Z440,(R Z4042 u124 124),Z440,Z440⟩,⟨Z1114,Z5270,Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z5987,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u28 Z562 28),(R Z4360 u120 120),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5398 u115 115),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2228,Z6398,Z2228,Z2228⟩,Z3341⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,⟨(R u71 Z745 71),(R Z4793 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1718,Z5559,Z1718,Z1718⟩,⟨Z2432,Z7073,Z2432,Z2432⟩⟩,⟨⟨(R u71 Z324 71),Z3822,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z944 84),Z4955,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1920,(R Z5812 u124 124),Z1920,Z1920⟩,Z2746⟩,⟨⟨Z477,Z4196,Z477,Z477⟩,⟨(R u7 Z1148 7),Z5318,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2074 100),Z6057,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3018⟩,⟨⟨(R Z595 u92 92),Z4564,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1387,Z5423,Z1387,Z1387⟩,⟨Z2248,Z6570,Z2248,Z2248⟩,Z3390⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3679,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z788,Z4816,Z788,Z788⟩,⟨Z1779,(R (R Z5584 u120 120) u124 124),Z1779,Z1779⟩,⟨Z2463,Z7479,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z340 7),Z3858,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1028,Z5022,Z1028,Z1028⟩,⟨Z1957,(R (R Z5850 u120 120) u124 124),Z1957,Z1957⟩,(R u126 Z2818 126)⟩,⟨⟨Z493,Z4285,Z493,Z493⟩,⟨(R Z1205 u20 20),(R Z5338 u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),Z6175,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3200 126)⟩,⟨⟨Z629,(R Z4616 u124 124),Z629,Z629⟩,⟨Z1447,(R Z5467 u114 114),Z1447,Z1447⟩,⟨Z2281,Z6713,Z2281,Z2281⟩,Z3452⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42396 ok42396)
