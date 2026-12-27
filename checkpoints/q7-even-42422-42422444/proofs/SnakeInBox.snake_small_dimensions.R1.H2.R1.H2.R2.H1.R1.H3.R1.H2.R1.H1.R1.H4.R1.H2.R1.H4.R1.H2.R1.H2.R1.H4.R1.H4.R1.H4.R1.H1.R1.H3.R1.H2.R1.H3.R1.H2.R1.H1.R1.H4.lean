import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s11986 : Store4 := (node (node (node (node (node (lf 286725) (lf 35737953542185) (lf 3359035) (lf 117654589980756)) (node (lf 81605370723245044590002182) (lf 1777873) (lf 105561169854475) (lf 114359142055956)) (node (lf 5973155873) (lf 118761685827734) (lf 918834384642424872) (lf 108864805060676)) (node (lf 6862972516324592599178) (lf 13503584176538181550126) (lf 105561169854516) (lf 6862972516324592599178))) (node (node (lf 1597603) (lf 105015911211163) (lf 3342673) (lf 117655798054998)) (node (lf 3288604689) (lf 44535388872717) (lf 9060728934) (lf 11140382752)) (node (lf 10537353364) (lf 1558297154224275482) (lf 1008923970718318632) (lf 6789068426640514777096)) (node (lf 3288719399) (lf 8121147495) (lf 123152013983796) (lf 3288719399))) (node (node (lf 13221798021) (lf 864796144299327646) (lf 3359079) (lf 123153759010912)) (node (lf 46732801187861) (lf 13893198023) (lf 819740899725983772) (lf 130852890460196)) (node (lf 6510092321) (lf 123710025195679) (lf 963864884029063212) (lf 6510092321)) (node (lf 1450033) (lf 3195139) (lf 1008906380545622070) (lf 1450033))) (node (node (lf 614411) (lf 55531042086981) (lf 85771235524636) (lf 114358336749576)) (node (lf 1543675913) (lf 15101206673) (lf 85770363519004) (lf 111062486171696)) (node (lf 56628540153895) (lf 15101264080) (lf 963864884968865836) (lf 56628540153895)) (node (lf 1387139475112755220) (lf 3162407) (lf 105561572671552) (lf 1387139475112755220)))) (node (node (node (lf 1106053) (lf 66524279119913) (lf 3350935) (lf 123152013983828)) (node (lf 1302667) (lf 972891882010476680) (lf 9060728916) (lf 10066591766)) (node (lf 120407194837147) (lf 66526426882133) (lf 864793387331960872) (lf 122058944790596)) (node (lf 11068262641749675245580) (lf 1958065) (lf 123151745450036) (lf 11068262641749675245580))) (node (node (lf 2483101701) (lf 1564735) (lf 3539285) (lf 117656200872022)) (node (lf 11879456909) (lf 112713499443340) (lf 85765396955164) (lf 14496235552)) (node (lf 4228128799) (lf 122610245001371) (lf 119854821228584) (lf 675621310113693716)) (node (lf 7449468967) (lf 7986798679) (lf 8456536116) (lf 7449468967))) (node (node (lf 581639) (lf 1581121) (lf 3482023) (lf 81372987424776)) (node (lf 85771907383428) (lf 16040845519) (lf 864776898818342940) (lf 107763280150566)) (node (lf 11208532131) (lf 1008928926708973726) (lf 94566456131628) (lf 11208532131)) (node (lf 11879702701) (lf 3293449) (lf 864793389747929146) (lf 11879702701))) (node (node (lf 1663115) (lf 12027736546106338197510) (lf 9060679720) (lf 93467883945996)) (node (lf 3825475607) (lf 6107603027) (lf 1008900880973791272) (lf 104465953177656)) (node (lf 95668720124038) (lf 195719848296484) (lf 1008900882987483180) (lf 95668720124038)) (node (lf 105015777091735) (lf 3457325) (lf 1008911877701107776) (lf 105015777091735)))) (node (node (node (lf 1597573) (lf 8120705081) (lf 3227975) (lf 8456536148)) (node (lf 1695879) (lf 120410416455883) (lf 123153356161035) (lf 101165136543766)) (node (lf 6862900449933387776138) (lf 8120901719) (lf 105561169854504) (lf 114362765934666)) (node (lf 1351106279510409228) (lf 974947) (lf 1008923970718318644) (lf 1351106279510409228))) (node (node (lf 9463472261) (lf 69823216705591) (lf 3318163) (lf 119855223963738)) (node (lf 936845489248239752) (lf 6376005711) (lf 6715389547731715719196) (lf 101166076067876)) (node (lf 6375596055) (lf 14698496154) (lf 123153758814248) (lf 7010501419716539875348)) (node (lf 12819243183) (lf 69826438225983) (lf 837769592960401462) (lf 12819243183))) (node (node (lf 1630343) (lf 12953567416) (lf 3408249) (lf 90169080578056)) (node (lf 5838725143) (lf 14027448525) (lf 85769960718364) (lf 118758396592166)) (node (lf 29140078370853) (lf 1843297) (lf 819749698637578284) (lf 29140078370853)) (node (lf 11879686289) (lf 3162383) (lf 981886981804605498) (lf 11879686289))) (node (node (lf 81000833945388945089052676) (lf 14564335815) (lf 9328820276) (lf 9932374036)) (node (lf 2214764553) (lf 1761367) (lf 105557411659816) (lf 114361557975096)) (node (lf 22542605918217) (lf 13208400242012121219142) (lf 864791188308672564) (lf 22542605918217)) (node (lf 104465886920854) (lf 3309873) (lf 105561572819008) (lf 104465886920854)))) (node (node (node (lf 1335435) (lf 1573049) (lf 3195211) (lf 981902373222563926)) (node (lf 1187857) (lf 8043708269824413548682) (lf 9060728932) (lf 118757322850326)) (node (lf 18143888187405) (lf 8120967257) (lf 117653516222504) (lf 122060286967896)) (node (lf 96768634470540) (lf 811059) (lf 119853479051316) (lf 96768634470540))) (node (node (lf 11074117765) (lf 106115691405471) (lf 3424613) (lf 123153356193888)) (node (lf 1220629) (lf 7449731143) (lf 85768618278940) (lf 111061680865316)) (node (lf 14966579355) (lf 69825498701911) (lf 8456699944) (lf 828744798566613014)) (node (lf 16040452267) (lf 991329) (lf 864791192469504054) (lf 16040452267))) (node (node (lf 1138699) (lf 4765294659) (lf 3187075) (lf 104462731952136)) (node (lf 963857191810515078) (lf 1712333) (lf 1008892086491807772) (lf 101166881374256)) (node (lf 94569074278532) (lf 6510288977) (lf 864785694911365164) (lf 94569074278532)) (node (lf 3959857203) (lf 3326223) (lf 102262635282490) (lf 3959857203))) (node (node (lf 112710479093893) (lf 1712325) (lf 8456142859) (lf 96766955749396)) (node (lf 5972860937) (lf 119311441649815) (lf 8053489704) (lf 107764890763326)) (node (lf 11745468587) (lf 1949866) (lf 100064014286900) (lf 11745468587)) (node (lf 66524279136309) (lf 3424565) (lf 112158239932492) (lf 66524279136309))))) (node (node (node (node (lf 548869) (lf 4362543157) (lf 3473723) (lf 117655797940308)) (node (lf 1302673) (lf 14564335753) (lf 105561572507659) (lf 118757188632596)) (node (lf 1269787) (lf 122060220711062) (lf 963870381587218472) (lf 111063828348996)) (node (lf 1417261) (lf 1958095) (lf 105561572507700) (lf 1417261))) (node (node (lf 1089541) (lf 12752216234) (lf 3391829) (lf 117656200708182)) (node (lf 5436088337) (lf 114912724082829) (lf 8456552459) (lf 11408850976)) (node (lf 10537353356) (lf 1558297154224209946) (lf 117654455762984) (lf 675614713043927048)) (node (lf 4228259887) (lf 8121147479) (lf 123153356161076) (lf 4228259887))) (node (node (lf 73735) (lf 864796144299262110) (lf 3408231) (lf 8053899364)) (node (lf 85771907383428) (lf 14966972619) (lf 8043600157037493141532) (lf 96768163708966)) (node (lf 1335331) (lf 123710025162911) (lf 981879282806980652) (lf 1335331)) (node (lf 11215841098488869093392) (lf 3318163) (lf 100064014663734) (lf 11215841098488869093392))) (node (node (lf 1155211) (lf 55531042021381) (lf 85771235786780) (lf 118756383326216)) (node (lf 3825393685) (lf 1712273) (lf 85770363666460) (lf 114361021104176)) (node (lf 88858040197222780681601030) (lf 6913040483) (lf 981879285223211052) (lf 88858040197222780681601030)) (node (lf 1499191) (lf 3309863) (lf 8265105220901695832128) (lf 1499191)))) (node (node (node (lf 1138821) (lf 8120639541) (lf 3547567) (lf 123153356161108)) (node (lf 1433739) (lf 1663051) (lf 117656804900950) (lf 90170020102166)) (node (lf 102814874558611) (lf 5973401685) (lf 102262634922024) (lf 114362497499206)) (node (lf 11068262641749675245580) (lf 16040730801) (lf 6711574580) (lf 11068262641749675245580))) (node (node (lf 4630585349) (lf 35738356244535) (lf 3359067) (lf 1008926170010091610)) (node (lf 14026940557) (lf 114362968211596) (lf 85768618180636) (lf 91270471270436)) (node (lf 6375612447) (lf 14899962058) (lf 119855223881768) (lf 6789077440436839301140)) (node (lf 7449600047) (lf 7986798647) (lf 8053899316) (lf 7449600047))) (node (node (lf 1122439) (lf 35738356162593) (lf 3359091) (lf 82472499068936)) (node (lf 10470203524) (lf 12396644407632502292496) (lf 8265060165114212745244) (lf 108862791794726)) (node (lf 11476967587) (lf 1008928926708908190) (lf 6863008545114027376684) (lf 11476967587)) (node (lf 12953460911) (lf 3326217) (lf 864793391090106426) (lf 12953460911))) (node (node (lf 1155085) (lf 14430036163) (lf 8053391371) (lf 101164465455116)) (node (lf 5972959255) (lf 1531272257522516036) (lf 94566053412904) (lf 107764488110136)) (node (lf 100067236438150) (lf 56631493189671) (lf 94566053871660) (lf 100067236438150)) (node (lf 101717107859607) (lf 3506477) (lf 1008911878103760960) (lf 101717107859607)))) (node (node (node (lf 1204359) (lf 8120639529) (lf 3293511) (lf 8053899348)) (node (lf 1433759) (lf 13893214411) (lf 123154363039840) (lf 107762206408726)) (node (lf 8043492070650799079562) (lf 66526963769429) (lf 105561572507688) (lf 118760812511306)) (node (lf 95119232770189) (lf 974931) (lf 117654455762996) (lf 95119232770189))) (node (node (lf 10000343173) (lf 96114251522628260181950494) (lf 3514795) (lf 119854821326938)) (node (lf 10134659219) (lf 7449747535) (lf 774704903452196892) (lf 104464611000356)) (node (lf 6375858207) (lf 1826911) (lf 8053882920) (lf 7305649324896429572116)) (node (lf 16040468655) (lf 1040505) (lf 837769594302578742) (lf 16040468655))) (node (node (lf 1122313) (lf 12953567408) (lf 3449251) (lf 91268592222216)) (node (lf 100615985488019) (lf 15101206735) (lf 85770363371548) (lf 122056931524646)) (node (lf 55528357437477) (lf 53332690018385) (lf 7084387488397454164012) (lf 55528357437477)) (node (lf 12953460881) (lf 3211535) (lf 1008908579166224442) (lf 12953460881))) (node (node (lf 95118293082253) (lf 1712327) (lf 9060679732) (lf 90169885884436)) (node (lf 3825475605) (lf 52232775721031) (lf 117653515960360) (lf 118759604551736)) (node (lf 26940786663433) (lf 13208400242012121219110) (lf 963870381587218484) (lf 26940786663433)) (node (lf 1515577) (lf 3326257) (lf 105561572966464) (lf 1515577)))) (node (node (node (lf 1597579) (lf 1531963) (lf 3178833) (lf 981902374564741206)) (node (lf 5435957261) (lf 1679437) (lf 8456536075) (lf 122055857782806)) (node (lf 1279039888305635348) (lf 15101272279) (lf 123151745450024) (lf 130856380121176)) (node (lf 95119165653132) (lf 679987) (lf 119853613269044) (lf 95119165653132))) (node (node (lf 13221601413) (lf 106115691372719) (lf 3457381) (lf 123153758847072)) (node (lf 3557007381) (lf 7449862223) (lf 85769960456220) (lf 114360215797796)) (node (lf 12819095703) (lf 69825364451415) (lf 819749693805723692) (lf 8781388851895389683734)) (node (lf 12819226791) (lf 991297) (lf 918834387998048310) (lf 12819226791))) (node (node (lf 106507) (lf 5033746499) (lf 3219847) (lf 107761266884616)) (node (lf 963870386419851398) (lf 15101206733) (lf 1008892086894460956) (lf 104465416306736)) (node (lf 11544076450) (lf 123709958062288) (lf 1008900880974118956) (lf 11544076450)) (node (lf 1387139475112869924) (lf 3440925) (lf 102263038083130) (lf 1387139475112869924))) (node (node (lf 112711552966797) (lf 1777861) (lf 102262634921995) (lf 101165002326036)) (node (lf 5973155861) (lf 122609976533143) (lf 8456142888) (lf 108864402407486)) (node (lf 11611234467) (lf 1654954) (lf 102262634922036) (lf 11611234467)) (node (lf 3825655849) (lf 3473717) (lf 112158642585676) (lf 3825655849))))) (node (node (node (node (lf 548899) (lf 66524816023605) (lf 3506491) (lf 117656200593492)) (node (lf 1433745) (lf 1712265) (lf 9060679764) (lf 122055723565076)) (node (lf 50031738724379) (lf 1777753) (lf 100063611633704) (lf 114362363281476)) (node (lf 26941055131685) (lf 1958063) (lf 112158642372660) (lf 26941055131685))) (node (node (lf 872488965) (lf 12752216218) (lf 3473749) (lf 117655798071382)) (node (lf 5436219409) (lf 114362968260804) (lf 8456699915) (lf 11811553312)) (node (lf 86321998758028) (lf 1558295504352788506) (lf 117655797940264) (lf 6789077433839769534472)) (node (lf 7449485359) (lf 8121147447) (lf 123153758814260) (lf 7449485359))) (node (node (lf 188423) (lf 864796144030826654) (lf 3309935) (lf 8456700006)) (node (lf 10470203538) (lf 16040714443) (lf 819740902544556060) (lf 101166210285606)) (node (lf 2617548835) (lf 122610245099679) (lf 1008900880973856812) (lf 2617548835)) (node (lf 11215908654132681310224) (lf 3178761) (lf 100063612026934) (lf 11215908654132681310224))) (node (node (lf 1269899) (lf 112163408068740) (lf 85769960259595) (lf 122054918258696)) (node (lf 5972877333) (lf 15101206673) (lf 819749693805658152) (lf 118759067680816)) (node (lf 88859811084653856798556166) (lf 195719848542276) (lf 1008900881242652716) (lf 88859811084653856798556166)) (node (lf 34638307581975) (lf 3375405) (lf 981890279936835648) (lf 34638307581975)))) (node (node (node (lf 1204357) (lf 4362543145) (lf 3162439) (lf 123153758814292)) (node (lf 1695883) (lf 12175202411205714526218) (lf 119854821228555) (lf 91269531746326)) (node (lf 120409073885339) (lf 66526963769431) (lf 102263037575208) (lf 118760544075846)) (node (lf 1351106279510458380) (lf 1712305) (lf 8053751860) (lf 1351106279510458380))) (node (node (lf 4630618117) (lf 69823350956091) (lf 3391835) (lf 1008926171352268890)) (node (lf 11879456905) (lf 5436465227) (lf 85770363011100) (lf 93469494558756)) (node (lf 6375596059) (lf 14899962010) (lf 123152013983784) (lf 828743699054985236)) (node (lf 11879702699) (lf 1693419988264353848) (lf 8456552500) (lf 11879702699))) (node (node (lf 1237127) (lf 106115691389105) (lf 3391859) (lf 84671522357256)) (node (lf 1237015) (lf 1513254010252525584) (lf 918820094346887196) (lf 111061815083046)) (node (lf 11476983971) (lf 1008928926440472734) (lf 7084369473998944649260) (lf 11476983971)) (node (lf 106114751766673) (lf 3244301) (lf 918836587021303866) (lf 106114751766673))) (node (node (lf 42334217805837) (lf 963883583311200390) (lf 8456044555) (lf 111060070252556)) (node (lf 3825393673) (lf 1531272257522515988) (lf 94566456066088) (lf 108863999754296)) (node (lf 819750800901554310) (lf 61029808136231) (lf 94566456524844) (lf 819750800901554310)) (node (lf 104465954168998) (lf 3178801) (lf 105561572802624) (lf 104465954168998)))) (node (node (node (lf 1335431) (lf 12886417590) (lf 3342663) (lf 8456552532)) (node (lf 1695903) (lf 14698520779) (lf 9060679780) (lf 111060741341206)) (node (lf 8043618172539877081226) (lf 6510288981) (lf 112158239719464) (lf 118761215164496)) (node (lf 97318390243469) (lf 974899) (lf 117655797940276) (lf 97318390243469))) (node (node (lf 11074084997) (lf 106115691405495) (lf 3375461) (lf 119855223980122)) (node (lf 10403094675) (lf 5302214727) (lf 774704904525938716) (lf 107763145932836)) (node (lf 10671579287) (lf 53332690034775) (lf 8456536104) (lf 7969732111551181389844)) (node (lf 11745452199) (lf 1040481) (lf 864791190724673590) (lf 11745452199))) (node (node (lf 9740061023700435124228) (lf 12953518256) (lf 3473785) (lf 96766150443016)) (node (lf 118209782145171) (lf 15101206735) (lf 963856090218020892) (lf 101166478721066)) (node (lf 55528894308389) (lf 53332690018337) (lf 837764097147093036) (lf 55528894308389)) (node (lf 864788446912544912) (lf 3244303) (lf 1008908579568877626) (lf 864788446912544912))) (node (node (lf 112710479126669) (lf 1777863) (lf 8053489675) (lf 91269397528596)) (node (lf 5972959253) (lf 52232641372183) (lf 119852807651368) (lf 122058139484216)) (node (lf 26940786647049) (lf 16040681643) (lf 100062269456436) (lf 26940786647049)) (node (lf 31339772813353) (lf 3375413) (lf 112158642438220) (lf 31339772813353)))) (node (node (node (lf 1335443) (lf 1414164371814629402) (lf 3211601) (lf 1008923970986836054)) (node (lf 3288473609) (lf 44535388921925) (lf 8053899275) (lf 90170288537626)) (node (lf 1279038238836817932) (lf 15034163414) (lf 8053751848) (lf 5534689829625983565832)) (node (lf 96768634421388) (lf 1666396739890462770) (lf 119854821228596) (lf 96768634421388))) (node (node (lf 11074183301) (lf 106115691372703) (lf 3506533) (lf 123153356210272)) (node (lf 5704491029) (lf 14027448523) (lf 85770363109404) (lf 118758262374436)) (node (lf 14966579351) (lf 123710025195735) (lf 864785690750517292) (lf 1071946878649925664)) (node (lf 16040452263) (lf 794689) (lf 100064014532662) (lf 16040452263))) (node (node (lf 221195) (lf 13624729795) (lf 3416479) (lf 108860778528776)) (node (lf 7896026205551422750854) (lf 14027432081) (lf 85770363502620) (lf 107763951239216)) (node (lf 11074289796) (lf 15101313240) (lf 94566053740588) (lf 11074289796)) (node (lf 1387139475112869908) (lf 3490077) (lf 918839885556187200) (lf 1387139475112869908))) (node (node (lf 6346382602072256233604) (lf 14564237449) (lf 102263642112058) (lf 104463537258516)) (node (lf 3825475593) (lf 122060287959238) (lf 837769590141796392) (lf 114361960628286)) (node (lf 12550774955) (lf 1957999) (lf 102263037575220) (lf 12550774955)) (node (lf 66524279136297) (lf 3506485) (lf 1008923970718318676) (lf 66524279136297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3825639465) (lf 3326271) (lf 119855223881812)) (node (lf 1695889) (lf 1777801) (lf 8053751819) (lf 130851816718356)) (node (lf 102815008792731) (lf 53332287348821) (lf 100064014286888) (lf 118760409858116)) (node (lf 26941055082509) (lf 1958097) (lf 117653516222516) (lf 26941055082509))) (node (node (lf 1409359877) (lf 12550750362) (lf 3490133) (lf 117656200724566)) (node (lf 9731940489) (lf 114362968260748) (lf 774704900767809564) (lf 12348489760)) (node (lf 10537304204) (lf 12765570287405265141786) (lf 117656200593448) (lf 828737101985218568)) (node (lf 4228243495) (lf 8523800663) (lf 8053882932) (lf 4228243495))) (node (node (lf 319495) (lf 860289795624386718) (lf 3342703) (lf 76974940848136)) (node (lf 10000416900) (lf 16040714439) (lf 837755301054070812) (lf 104464745218086)) (node (lf 2886000675) (lf 1008928926708973774) (lf 94566053478444) (lf 2886000675)) (node (lf 106114751783085) (lf 3227913) (lf 100064014827574) (lf 106114751783085))) (node (node (lf 1400971) (lf 12027664488512300269574) (lf 85770967695388) (lf 90169349013516)) (node (lf 2214780937) (lf 5839167571) (lf 864785690750451752) (lf 122057602613296)) (node (lf 819750800901554310) (lf 195719848542244) (lf 1008900882584829996) (lf 819750800901554310)) (node (lf 105015777091751) (lf 3440941) (lf 981890280339488832) (lf 105015777091751)))) (node (node (node (lf 1335429) (lf 66524816023593) (lf 3211591) (lf 8053882964)) (node (lf 1302663) (lf 12175256455500754599946) (lf 123154362990688) (lf 96767089967126)) (node (lf 120409073868947) (lf 6510288983) (lf 105559827677224) (lf 122059079008326)) (node (lf 1351104630041640972) (lf 15973613744) (lf 8456405044) (lf 1351104630041640972))) (node (node (lf 4630814725) (lf 69823350956087) (lf 3539291) (lf 1008926171754922074)) (node (lf 14027202705) (lf 5436465223) (lf 774704901304713244) (lf 96768029491236)) (node (lf 4228112407) (lf 122060489179290) (lf 123153356161064) (lf 6125057704176870785044)) (node (lf 11879702695) (lf 8523604031) (lf 8456699956) (lf 11879702695))) (node (node (lf 1368199) (lf 106115624272048) (lf 3252619) (lf 9127067656)) (node (lf 5838659603) (lf 1513262256791076880) (lf 85768618541084) (lf 114360350015526)) (node (lf 1351717) (lf 1004422578034032798) (lf 819749696892747820) (lf 1351717)) (node (lf 12953460909) (lf 3326221) (lf 102263037788218) (lf 12953460909))) (node (node (lf 80999653353768227677749252) (lf 1630405) (lf 94566053412875) (lf 82473304375316)) (node (lf 5972877321) (lf 1531272257522401300) (lf 100059182432296) (lf 111063023042616)) (node (lf 26940786663461) (lf 65427854647335) (lf 94566053888044) (lf 26940786663461)) (node (lf 101167352037526) (lf 3244337) (lf 105561170165824) (lf 101167352037526)))) (node (node (node (lf 1204363) (lf 1515702) (lf 3162443) (lf 8456699988)) (node (lf 7600842271574581133446) (lf 14698537163) (lf 8053882891) (lf 114359276273686)) (node (lf 1286173) (lf 8120901717) (lf 112158642372648) (lf 122059750096976)) (node (lf 96768634470564) (lf 811091) (lf 117656200593460) (lf 96768634470564))) (node (node (lf 10000375941) (lf 106115691405487) (lf 3391845) (lf 119855224127578)) (node (lf 10403111059) (lf 6375989319) (lf 774704906270769180) (lf 108862657576996)) (node (lf 12819095707) (lf 69825498701915) (lf 8053899304) (lf 8781388850795878055956)) (node (lf 12819226795) (lf 1040449) (lf 864791192066850870) (lf 12819226795))) (node (node (lf 79174032212100) (lf 1597507) (lf 3506553) (lf 101164197019656)) (node (lf 819742003734659206) (lf 15101206733) (lf 963856090620674076) (lf 118758665027626)) (node (lf 55528894341157) (lf 53332689952801) (lf 864785693166534700) (lf 55528894341157)) (node (lf 3691421747) (lf 3293455) (lf 102263037919290) (lf 3691421747))) (node (node (lf 112711552868493) (lf 1630345) (lf 9060728884) (lf 93468420816916)) (node (lf 3825377289) (lf 122610110881943) (lf 123151745187880) (lf 130854232637496)) (node (lf 1400875) (lf 1949898) (lf 100063611633716) (lf 1400875)) (node (lf 3825655861) (lf 3391797) (lf 963882478899740748) (lf 3825655861)))) (node (node (node (lf 1597587) (lf 1414162721943142426) (lf 3244369) (lf 1008923972329013334)) (node (lf 5435957257) (lf 44535388921869) (lf 9329115238) (lf 11006148640)) (node (lf 86322065875085) (lf 1794139) (lf 8456405032) (lf 666607513789169672)) (node (lf 3288719403) (lf 8523817079) (lf 119855223881780) (lf 3288719403))) (node (node (lf 13221666949) (lf 864796144299327662) (lf 3539301) (lf 123153758863456)) (node (lf 5704687637) (lf 14966989007) (lf 6863008536317934354460) (lf 122056797306916)) (node (lf 14966841503) (lf 123710025195727) (lf 94563637559340) (lf 7674638258362913259556)) (node (lf 16040583343) (lf 3187075) (lf 963870383869182006) (lf 16040583343))) (node (node (lf 352267) (lf 1613893) (lf 3383707) (lf 111059801817096)) (node (lf 2214780949) (lf 1843409) (lf 85769960865820) (lf 108863462883376)) (node (lf 11544076420) (lf 15101313232) (lf 94566456393772) (lf 11544076420)) (node (lf 1387137825643986964) (lf 3522845) (lf 105561170018368) (lf 1387137825643986964))) (node (node (lf 7527046280383705464964) (lf 1613961) (lf 102263037575179) (lf 108861583835156)) (node (lf 5972959241) (lf 122060287959190) (lf 864791188308672552) (lf 118760007204926)) (node (lf 12550791339) (lf 1648386740299874350) (lf 105559827677236) (lf 12550791339)) (node (lf 8120639543) (lf 3522869) (lf 117654455763028) (lf 8120639543))))))
set_option maxRecDepth 524288 in
private def p11986 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f662d783b70b011f5e00f8011018d1f56008815c8fa7086435841dd88a20fdc21181dd07360bb23e8c0bd097513261d984c88f9f0b141c74759839a067210fc21f0eb2113a3e6c04105551a1e342867d07621a1a2eac2db06bd174e2ea83b30ba510a621482ee8bbf0ecc2ef47cb876617b2305c60b0766183226dc3b309b51f261d985a48f8f0e7c1d285788f230c4c1838594841b0ecc2c14047808e1e420a3c09d028d026e108820c80e3026c038424b8142092a254c1390951035e05b80d68f8b017402f821e8f730b240dc8096831f055c0c7479f817e1e7a0d7c1af009d059600e800d02b9000604e800102c912e6164813f069512d601e80c8874f0ea41d183a70c8912ae113824689530b0c3dc44a7894e12a42578155096912a60a881530971129e25384ab02ae12a23e1c17d032d1f0601d807c861f0c2c18783110c151efe17482ea82c70ccc1af4145828a058a214c42907fe07823dec1570f770784249c7a706d1004e0098009018d123e24783b309251ee6194834a84d30a541bb400580f60aaa000c005000209a23dbc36306c91ed60e78254881b0f1420682668e731e0c06543c383ae05541b180cb07560f0a396c72101d21c72392c0df0e491cae39680fd01ce03c4395472d8e721cb407687288e73038407b87388f670434090458b817e1d9c1fe84270f3d06ee3cc876682cb06ec0b244498892107a119c133035608ca106c20d040613e208ac123024e02d408a44cf8b1602ec05f84ce8b1712e405e858a8f63013406c8017012d1e761c983950f391ebe03d81988f071e0c21f47ad817a1e7a3d5c15306d11ea616b83608f4f10ec1fd47a580c6019c0e781988f47075c0ee47a180d2018c16d82a688e301a4033837a88c70ba41768457884e115c1d6446188c202f405d847088c3118405f84628f3f0b9c18582ec8f3b0bb43cdc1dd0f330ffc214479780c61e5603281228f2710ec1b241b582a6032a0a6c1b5029a05a23b1c1af0ec5103e207828e8f23069c09983d48e7f027404f873e8f1b1e3404b8065044d1e3e01e80c68f1b019c0db80968f17073403b819881bb04d405b80dc8f1308d4111478780f6049a251c1b1048d032e1b18366818b032c00680c4893b128c24e4785836e0912055c0ab00fd1e0e1ff81da872f108c21b8365072e0baa3c0c7590ecd1dfe14a832a87af07241eb477d818204723bdc17d06f11de60be82228eef073c1c7421f83b2087a251c3b309450b8615f82e08eeb0ba4192444b836e0884225426984d20e761ce805481af04d406b4773805201523a5c06302490ace15983d08e8b08e404b4459827e116227ec25904cd117e1c1809688b306fc3a24071854201c2229c0850106090a001c41707b20f1420a80550006099a224c3c700a9111e1e483f10385110600f80d8828f06840a341bb809206ea125c1a3049510e601e874a80ab010c02a4163808e058a134c04904d101be02d806e851b018414642678092099a0b2c04702c901c602d8070851f01841474057809a015a219c4530871105e22c84fc8817116420b43ff88160ffa1efc40b07bd109e219842687bb10cc1ee443b889210ea210c45f08811026204844685331024210416b80d20a6203fc06300fd013e027816a8303019c0c040d7809a035a06dc04d01b5037602680dc80fb018c03e40d9809a0362089c06502250446032811082db013c0b6477187f60fa622483e88ebb00c4026875c84db0144136475f86620d2a3a4c14908b706f40b4444d850a0d82222c03100961d72221c0350e9910c616f8360873b10341e241478086051a1b8c371073a110a207c40f0833116c20c43d783a2025a1c0c2bf069d020604083d7086211141c0414782e611340a343d181021d7c1e843d987b20202119c3b1046513f61e8808088bb02041e88459078a0152226c74903890e7622e844d07390f4e11684fc8783073c129424b84960712003c00701020f4c1e0474186ae1d023b7c04d027a0bdc06c476d829606620afc0b302bd10562048414832b06540ad41598072064c0a581588e830ac404082cf0e820f420b3c14902cd1dae19a863a879f108420483ce8ed3085c128442d88ba10b2211c45d08451d9e0ec81dc8ecb076410e475b85b60e3a227c1d903b5112e09b824688270b241a543bf814e0efa0afc04d0276057a200c1d908010f1e22783c68803076c3ac821c87c7117c20043e18eb6070a1e1c39d089610d21dfc063006201f20ddc3e107c60efc1e183c5082606ea1eac3d5010106ee0dd80548823113c20840578066015a3b1c14902d3013c0b443f187860fc20ddc00304d1059e0dd804f03ce059a3b0c45907c11d7e1df841b0599103622c840c87a7116c1e9475d814e015a225c45f0895057e0f480d682b7056c007815e828f051c0b1475b81020fb422c83d0848313ac1d984ec822b019408a423f8482024c11f47598eb2100208dc10502350fde22e83f68eb3117c1fa442b85d20bb21fcc45f08550f6e0ee83db08a60fe23abc2530eab074c0e580968ea70e241294751852a0a923a7c2e705d51d3602580ad00ad0d2612e83488e97030c00e815c8e930f8422c83ec8e8f020c043834a8e8b0b2404b47438096015a3a0c45908350d2603482c105310d1e1a48095068d10de22e843685a70b4c170c2e1012d05b60a681b502d9) (ReplayFast.packedGroup 6 0x8ac2eb422d845a16d411885c8845b08bc11685b08407080c2a6855304621562101c54b0aa208ac2aa41d186720e4a07cc0ef01f203fc39441c9877215a20cdc55b0ab905a60b484b3017e12ba0b4c0bb017a14fa08cc09f0892159a037c1cf043201bc0cd86a680df04640e7806f03a207242f1800f02d107be163845b004209b208cc06f039e16840f7854503a2073c02b81190432026c31680e50de504663b7821901360a0c222827d0c5a18e437a835f0cd61bc409382ab02320a841ab84ca83df073c10c806f0a8a073c0f782030c1e1a4406f80330cf501be0e7821900de15140e7819b0d4e1e6c078862c8337073c04d406f8e42027c2d78029039e060c10c809b0dde159403783cd078e01540b8819b0d89159608b85648e43073c10c809b071a1bc2020c04104c91bbe10c809b0cd518e610c809b0dd5107610c809b0ddd106610c809b0d610b3601b80c8851b0b3420e8419051916be0e786390b5d159e14e85668c7315140e7863901fa1f4a31cc0f10f1e18b22d7c21901361a9a2a2c1cf0432073c04d85af0a8a02cc34880e70d4d15162d781cf0a8918b610c809b0cf516be00681d1039e178a26ec4dd0b5e0c1c186858c8b5f13742d7862c89bb137431683090c72055429744dd860e0c3426e460f842a080c32b45e38e8616822d7c3090b45066e0a687630335168610c809b0cad159606285458432026c35380f10cf5143e1138137044513c605f80bd097902361a5808d012d038e27884e70a1d02de39585af016e1c7c071872285db0b9c18482ec865f018c033819a8033002c00c815c811b0234044806900ca0cba088c33102220caa148c291067e0caa07bc3b30c4503ce07280f701e61aa4143864e867b0c6c19e835a8a5b0a4c1bb44f7813e027437144e98d760e3435744dd8c1e055428e44d18766147a256c4dd02aa12b2226c4f70b42054c2a2439989d215940a8852c81f7178c30f40f58732076a072c30501f6039407a80f909a20c5c18c86a70d12193c10c821703d2094c221869f089a18b6304851b02aa1622268c0f901ea02e4390862d09a11c8609384450c9d1c760be87888c5b0c5c05f87d08be709bc375401b803617ca30dc61b06ba0d841a182d289a3163405d84d08c4f134405f84ba875702e41d5461b809a014418045f3801601a4153826488c302fc2d543ab8e9611820b0c3ab02c115de039819c80ff04e42bb4031806201fa185c6250616184a2bac53309f2055c275454f82a2054c2d3453b8a7615d40a8854e8a7705540a9853a8bcf09e41b0452781d61c72160c3b30a4d044609c8110816f03cc395872c80e302dc03840338066031a12ec2c104ba09b20dec2950661013e0de804e81b704ec06d45e587221792223c09d088e01522b3c2ad059915762ae83150acd156e18c83170ab50e0e3e7838306ed00060d0800088bb010c22e43f3814a070c166829907e5099e15a825b04cd0aa604e8054839b01ec15441c7839a071c04b45db81821d9a0d8c1b10bcd029e039875880ff029c03f45cb826e048a2e3c127024602d43c7403f807e031a102c7e1040a18b21c9c3930be50e9e1d386268b6f0e14204838e8b670cf419645af8e561c9c39287208b07019403382268aef04fc112454b845e08b42a54511857e0d32197c75f065d10260d681b306f101c609a80d8805b00b4038420b8766082a0fdc1fb040e15da203c235042d082e105821309f50dfe1bf8409080d14260e7819c89ff085c3da43d381061fa21c9c5db0456171a084c10906590ce62d9833884030e4c1e984fe813708041d9809a872708bc118850885d70e4c17543398b9608c42db42058672186a100c511040a08042d745118be60f3e1058582840b08143c1409b879e026c10385108b6708bc11685b28fef01cc09146278742189a101c20f04051d160398198841f082c1074237846e1d123fac073039a0662249c49303b51fce08683308fe315bc0ab85aa8fdf055c0aa84ea8fdb11441d647eb86361ea2218c31b08611fa6043834e8bff0c342ff47e78eaa0952127c217049d17962f283668b0304341124201840217ca101c203079f026c2c042cb879e0b2a3cfc1570f3d1f8e08181208f3f1e7c2a4437380d6048a0b0c16106e5136e0ab84da8c5f18bc1d987e28fcb0484091879b806e031a3c2c087069918361138785044915c605f879a841f07fc277820f0ae1138e18c860c8407082c10184e28f07160c10784fa8e9701943a544e389c616da192c103064917961ca8782866f0cdc2f244e982ae13a23f1c62d076a18da3f0c33b066e187a30ec33b0c3918f61da863c87b7075c05d81f707b60472273c15702aa139a2f1c3b907760c242f147db817e0bb2399c7c90fb50e5e13083968e5f1cbc39b836d0e650bbe177843c8f3f0554276436584c20d9226dc1d703b5136626d84d88403080429c479b8f361e7a274c15509d11f7e18483130c391f261dc87c889b70ee426d47dd846a0892264c3bb09910bbe21382ee8c17182c1da83b90c2d138e0fa851089b3138c1da84d88fb716bc1da85a28f9f0af43e7461984c21d3a2f3c1bf071d179619c86188bc317841db83b30bc917862f383bb0c6d177e2f083b70bbd17862f083bb0c2d17a62f485eb87720eec1d985ea8bd317a41db83bd0c8117a62f983b50bd11f663ec83bb0419)) (q (ReplayFast.packedGroup 6 0x82c031412b890a0d7c123833f05a500060b98000810306ac04040a3814604aa000c2af0001076e1d9801e8393055c21d4179842e0bb2053c26106d210fc1ff852e80c7072405381cf00c60f041eb838302f208f410e40a7814e0ecc22a81dd0852145c26685cd0bea05542ed87a703b510a622c842902aa12b4009851e88530764214873904c2185222cc50d098e173c0aa82610f7511560e481cf0f8507761d981dd014d101e3cb84550a7d0e56129840704a90bae33186e502ea1af2053c73305d6029c0e442eb876612f42c285a90026163a053c79705be0f041af80a703be1dda0e4c499076613b43cf81c90bea076c21f83ff017e07820edc0cb0bf5072627681db0392182c13080bf0f79076e276879f05d603d42288469087e0ffc0ed839508b20eb2175c55f04c20bac1b44545862e0f3a234c36908d2098428f452f803e0782234c7ab04c211a2276c4fb0b1e15242c282610f560bae21e8427062e0984175812489330ecc2d481dd8c2212640ee448b8772122c399863f0f3e10ea22cc43108b1136e276853509b613ea27ac3cf0b51033e2168423086e0ecc23480cf09ea18c407a85628a230b7c19e41dd817e07721a6c34d0a220b241c744d384f6179a1e7c0c103bb1e740ee83ac81a303441fd43918b4a07e42e0421184220f3a009c013062e0e440924213876607fe10981ff0a0d11a630a86110a3e06d42af444389a6025a0ccc44508860662183c4690a5e1494183851c82770c941bc40d781ae183409d82248a7f14fc04b450f8446143c122454385920d3a29ec5ef076e191219ac76b0c61081610285430a960cd4314452185fe09d41814501827e091a197c1ff04261402189c3b30a2d0c261848124817b10ac3df80b901790876197821d0aee025a186c3130b0e0c342c4451b862e177a0d7c1af009e0e3a1b2c17306c9139e27380e302a614f219cc3b30bb9001e02280068007012400140a181420ce2188c31b0c350c2e188830a89e305cc00044a387661162250c30506c20c3a05ec25f01790c4e18983090b210d960d08446866f0cdc1b244738fbe11ca24cc3170c21125618b861489271854189863e810b170418985bc810702140418087048e0e5a040c2bb0101123e1dd83b30b710dce081837289170ecc1dc85c0891301dc153446989e211a2242c34106bd0b76058832485a30b74168809688fb0eec3e54311862e0c44300436586ca18aa23bc0830f0911ce2ff860888d31464186851a88cf0ecc1dd85128073065c01c819888bf0b5404b44598622124a0d8c1b106c1115e11a825088ab0cfc14b832a826f08f404b40ab84aa09443da84a3027e04dc1af85d50246151405540398072057221dc1d70e710f5e10b825482c304dc090406786fa0582004c00900cd0e5e0048756864b002422f408d801202320e3c009038d08de004823685db00243f342d380121e3210ec00907ad077e0048458839b00243aa40978012025a0d8c00905a5036e0f480da824b0e5c3f640e985d202fc0ef87da817b01ec0e6812505160c92048c30506c1023e114821c80a306f414a822106f5013605980d8809705bc329401581ce037c3244013862e02f40d840098012013402580e88013005400483b30772123c290848b07460b7c244801308ce115c176401380120ecc244801509160ee42478091011e0d7c1a780130f6611f42c58476802b00241dc848f07660144025831b05be0a24250849904be0e843db843b08aa0eb41d98317091100262428009002a11a424a801308e6057405f81550ce515363b083c5058d1486188848a889b01ec0ce42ed817a0bb21ccc399089913c618483130a410b161e682c50ef5134e172838e80cf019c3dc43658c3a18ea18ac79f09f6054c0aa854885df185c18a86408487017c0cf83d483630984177836482d70a9c3e082a482370b140b540c98362090a00fc4f109a602ec2c74011803e004406441018202046a263c57d098e03042e741bb837610aa116c627017a02ec2c641df8f32077a115c22d0455152e1028636874f0abc27e4063839e065a00dc06300350e7e1cf83a6810304cc1d880808a13073c141850881a30fa40c840cf85d210ac19080b90fc5001e06880cf000d109613086190f26109225cc2df0639124e18b860486cf07640ef42e186c60d9207ac157086e0fdc07a83668507056c3b6815c821b0bdc038410b859204fc091810b024e043424980650eaa02d40198282821b004c093410b824e004c0df813f0246090c08684b90592049c110810b00ca0b8401f837b0fae0aac0b544938f2a1162214c1d909251036060842886930d2414482bd02d508c611882af08191516091803702410e761ce8266822702d40894543840a190229fc34102110c6618c83ac89eb166427a8543036a166a22fc38508bd14ae0aa852a896708242954319873e0e8431a430f861e12cc18b83190bf9132e29282070b2912ce18784b30c3d0b5e16b82aa89670c3c18a8602895f06243b881da889304fc1a643cd82fa0dea0e1c29506f506160cf8184823300ac08c4185830a070a147c28f063e0f4a1c9c2fb04d904ae0958740858f05cc154426d858e09b219cc1290346105a141c387016109f609e80d88463027c02a422f8f021d92076c073024d03a6074864f01da1a22074c0fd01d2192a115c5c30bda) (ReplayFast.packedGroup 6 0xa84165802c80d714f403681cf00d60f5a036c6430fe201ac2e285ab0a6e056c0fa82170d6101ae2d586450c7a03f404a85d903b2184c03586330a2215c4312406b80da03f404780950bb21d9c1fa83f90c26127c0dd82e9060a0c2c1ae8343066606c4190823b020601aa047c4610c2501b604a85d90b56076406885f909be03f405d876707ea0ff41f183dd00da040c08286330c26162c31285b3027501b6047806c81a302542ec84df01d218cc08285ab0c8603f4068821f02ee0472074c123093e03a2091c0950bb216ac32184df01fa1fc408e8177043e040c08281bd0c65047608e81c30c65047604a85d901fa113c1fa83f909be0414200837b05160c8c1d7864481a3055429b406d823a01b41e0856e80d716ac1298251024202e4091806b03e607040e785370ade054406881e082df074403c822a828b08242b9411383ea07f42ca40df8a4a07e427940958fba1e240bf85830e3a08d407e815b03ba0dd40b780950356094c0e6813503ae018c2ea80df094e0ecc0a240df818a056c06f811303b61cc206fc73d0e76037c39b41d7812a1e240bf87dd046a07741ba81ab02de1c740ad81cb0d66044c062822d0e6d044e10d81e302261afa0d5c58300fe12a40e68442822706ac15d823307620dfa04ac16f0f1207741ba871d02b61f7411a80fd012a0b0c14982970226018c0eb416f8f1207741ba871d02b6160c3ee823501fa041c1cb82c305260af4031835f03961a7c35d86b30d8205bc35f41dd86ee08d43a941cb8aea072c2a787ef0a8d051618a814509ea18420ebc15b045a19cc3438315039714cc2a7856a83230644071416f87620d5c3204145810a0bba093c1a102de0512019c127024602d401940e389ce038c2bf81510aad06de1b684f082db05b419b862282f301fc1a7416d866e0cd207cc0f90a4e1c7a08ac535076614ca085c1db045903f610580fd021614ca088c2950221042e10385a68203052408540fd813607cc3da81b702f2026c0f98457041613e42a3815302b6026c0f9810104aa05b40e581d3022a1a7c22280fd0ca10406105857b0b1a151c0ad84bb018a08b427c81530b5606d421e83dd084e1eb4265831b0a221cd4080859c836f1ccc0bcc09b03e61ed410381f30416026c27581570a3a02fc0db825504a2070422b8178836f147405f84eb02ae056c062867282f3142c114817880ef01dc0584191877a0e620bcc36707f60fd41f483e303220dcc3b2416d847a09420b4c5a30f22163209dc63d0c8904ae057845e822b101c08a410b88b61d8c1c740d78cf2192433a81470ced029e34f80e70d1501e602880a700f201ec1c685c7089901e6053805100de01ec22680790505029e053808305b617a2053c083019e08540ad80a7083216dc06b850f0d2205b4362810b0dd2079429d84ef02ae1392085c24500fe0d7a053c0830a36020c0538215075a11441fb823f02b61064374820302a6080426d8506819f020c2f5407980f21f32042c31709c5020e1098051010a033c041400584f60a0400240cf80f6048c0e783c108961eba055c6a70d22039c32b40918696104c296408781661f92041c08500a2020c2388091047202ac0438178815708e42388237064a14b2048c24f044a074c08380ce8107020c055876881070214048815b0106085c12a86f50d4e1ac4085839906ae1bc2085c38b05460dda067c471064a14b41cb408380a211c404187690126172c12340ab827e091c0db81bf06f10246028808505b61ea42ea83050216033c05583b3075a0e940488550821701ec1e0810b0eed033e02880850f520c143e383ad015711443d483050baa0b6c2db80ab0666085c1ca825103a604ac06740ab842e02aa07ac0210fa9032e3fa8236810b13fc033c15b00c501461d981ff00a217a40338085019601442f085df0fb20ecc1dd848f05d2144c1e185f081971e8407440a7874a123a042c051076604ea028c05101960ecc03380a70f4a03a404283b90c16087431782e90a620f0c2494085898a02141e785bc81d30a54195833104d204e41c2832505a21222065c05100ce1ccc053c7a505b61ddc1c280cb078214042ea409182ae1792028c0e900a20ecc04884b70a8a157a048c3b301ea055c2288091014e0e940eb83ad0e721252053c5450b7902460ab84c503ae1ce42704051814e019c16d83b30f8e01442cf80910b1e0eb42288423003e10aa028c7a105b612141488051072d029e05380e98766122a053c0e900ce0b6c1d980a7003e05a42a2855f0b7a173c30387bd020a097c1ed806b055505a63e3858f0b3e0c5c23140e980ce029c03382db076612f40b4845101d20e9404883ac81d312fc26084b1098607640ab831701d105a61fb80f502d21e8c25841c9852a0f32065c17d0ef20b143c58236814f0b6c269875080cf019c19780a700ce004c0a780cb03ae1ce41d985fa81970ecc2dd40a780ce0ecc2c240678776019c10780670766004c0a780a70392123a053c20d00cf0ecc0ff83b300ce004c0a780a70b7a075c39c861480cf0ecc1dc85a50b5a004c0a78363019610d4210815b05be073c1c7857900ce13ea009c1dd08fa0ecc00981dd0421004e00981dd07760ce2009c1dd0992004c2ef41c983ae1ce42f8413b8776123c3ec85f103921562049c093036e04ea10ec3b909b2182c1c883ce83bb))) (q (q (ReplayFast.packedGroup 6 0x1aec35f86af0d5a1adc35a84f702620ac41218411074d013600282ea805b0c141ad802d019a0bfc187403f800a0132016c005007e00b4026c4f7014a195201fc697007e0394340403f816600fc00280b50f1e1e6c37886bb0556067410c8063039500b602686650c960ac41a980e50c9202cc01f80c50f36196c08b802d0c8d0136028804d083e0f1c182835b000a02d418782ff05fa016436c808b0be602cc3c7802b00721ac202cc0050432085c0f4825280a30014182835b071e1b9c34d80b5061e1bd410b80e5009e078c06a86850da61e3c08186be809b0d4c15882ce80970134025865102e61aaa025c1750095013600286550d5e05c43614031800a0524018403982ea0aa2017c0e50cf1005e00b865b005e1942018c03902b5005e01580290d69002e0c1811c800b00140448017001600c41d5874d01b2031c338864901ce19ba006c06d060e13740aa84730c4100160068033001a0144018804d000a1944029c69f01a6033a002c00d000a01bc0e54005806201440268219016a018c00283050f520c3a002c0e9000a1e1c3548663010e039c34c404d816a00c40264051832a171a026c0610099003600680c5021600c43248287050a1284341401d816a085c02c400d801a031405a801d0ce219ec073821703d619ba00ec0b500a2038407881110d4d003602980c500620074006831d061e1aa40788682803b02dc0518218801b03141c6836104ea0d7c26980b5006204f413e804d003a00340ae821900fa06cc16487b1038e02a416b8063045a02ba03ec0c5016a01bc0e9807d05ae018c079408780e2021a030c6570d4e02ac07881350cf602cc030404d8d4e195c05580f1009a19ea069c69f042e03c40338673026a034c03040cf80ce03c402686728197086435385a101e202ac026862c80ff1ba437a807f00ad02b610280cf02d9027e20a80ca80cf03c4073866f02761a2a02cc0c5013d015e0e880cf045500c602c80ad022601bc1c6827f0712056c14382770602015c071808b0eba08641558067006203ce03581cb045a1cba071c15b041603cc057c1cb0ce5028e12681f1042d027e028867a80b3016404d806f02b610642d0821901c6027c05786a701ce03fc0a086910de60e6417b835e813f10240ea4059816a01bc0ad81130382048c02c81cb0ca21aac3588043049a1a7c0f886b301fe069c35e82f70d7e028c274405980de044c05a815b0382019c14d81290ca21aac27486b100860e2404f824d0d821a7c35981a900b104a603780e880b304a402c4123816a056c10b86b1023b03a40e54113829a0e241bc411183d61a22087c16f0dd1019e1058066820f060400e811081d30ecc07440f9820e146c1dd80fd0766041c07c83ac820f041c08781130f4a1fac08e82e505aa04dc1e0411d81fa018c0e781230f4a1ddc1e0823d023a00e419e816a823b064c16e4113821e041c18d810f01fa1ea4033410f877203f41d98085075a0e8431f4107894603f41cf83ac81f30e842f840bf817e1e7202cc0590565023e02c808e81030164040400780b2001a001c0590005028e02c80a281db016422e404780b2011a06fc05907a1032e02c83d88173016420b409780b20f5204ac05907c1022e04586f2812717540ef875a810718dc2cf86310a5612cc2f080830126114418c83170c0d024e1fb844f012a1742046c0e50cfd022e072867a80c31f94062404f83d6013a02fc05f0226037a02fc0fd0126140a02ec0f90d05016602c83bb00c2016402e805f011a03f41d9847908da022c0aa821f023a11fa046c059011a0182045c08b00b10236041808b8766126a030c0590766120a02cc05909020edc252405b827e023202cc05908de016c02f8475090e125c04b83eb031d016602c846500b6017c2438097080a02e423d817d00c2089c3348475021e0b34060867680c3119402e806100b612343ba842f07be022a05cc7c508e9025e02c846500ba016c1ee808b8efa11d202cc12b08ea041c11480590f6a073c0f98383019611ec0bf80ed0172022c0b08096819705f4065412b88d611bc24b810702a604ac12a81f300ba017c23a815b0d5a087c34e822108f504ae24b846f02a6016c02f81c103160f9c21981b50939041e23a83c1031a11ec0bd825103e6094c0e0805900ba018402d805f08de11ac0a88189095e0f941cd83f9044a088c2c08107035a12340958163064d063612981c100b6017c3e2840307d20f040c6846e82ff1e043e2417b894a0ed424841578766033c2f5809501fa1f240ab83b90ba6076439c863e826f08ec09b4177855a0b3a0b5c02102f6046e1bc811b06f505a612985e8828b00a41184127818a00ce22280328247049c0ad40a1824602842c9412382aa048a09dc1650f1d049e22280350a11048e0a88560812703f40a285be8117022c04941038052153409340ed81da1fdc05c8103045d01461168051099d047604a8082820b150c1c0838e817b07240ad80bc81d30c5429a856d02a216a205ec0bd0385034610c81ec817b0a5405e82d9054d02f616c80bc818719240728662817b1fcc19881c9077e08840b582a50152094c13d84d303221a7c32880ff0d7902d607e821303f603f410984f903ee1412018c031006500de01b80b5023e030a05dc2e90179028627981530a81023e12580a107d901b61868168805b) (ReplayFast.packedGroup 6 0xa40058446804b001413c800102720dec1c780090372004427b827b004a00ec1b0809100ee01d405e8106804b001c02580010082009412d8044804b00940148666808b0ad402a839d078a0bc4205828e8083001c02580050dc21b3435c866d034200a40c384468077001413c800102720dec1c7800904f6001c0258011007609941b0825708ee1d1c178831f00821c440a286b880830ad420782668023000409c8065001a197432f82b504b60ddc192809905c61984146829b053e0a74323865b007609ec13280c3023e004201fc0f502b20a9c0204039800a00e2017c005005e1b92018c2b9036d0086006870d011a057c05a86ec801f0b7c00082bf000a11240b44007800e05341bc4007870e0034002838f0e92116c0d7814d032e003c010814301fa047432886bb0d5e1adc39f86ad0d62010c157819f03d6079c34586b3025e090c06f84110536099400b86b5074e0964003400d800a0034139838f00621d240a68039808a1942018c00d000a00c412980d10c1d00c600682750cc6193c000813f006203ac3254031800a09cc1c7800105f611041c9400d84e60032016c1bf00b500ae10a86e8801b00141c784f704ea09bc00687070dca1c54015802d0d7a013401c811907921c4c1f8818506ea1b5a016c0050dca056c080818306ca1b42006c00d00620394002826f04ea0e3c0168001007e056c0b2805d096a011c01e8282808f01a4135807b00e60d241a28324807f0034002838f007e0dd4022c197023900fe01680ef0d1500361378275005a0114072800509ee00fc20f83c7001a015402e813b009501160a6837a807f001427b803f02b6060c0068047008a001437185670dc1011e0028046801b00ac0064013800a004c023c6dd06ca1b22009c00509ee004c022c3650d9a159c367403f802e011c022803e808f001427b87050e060ab41ac82ce80630014137827509ee0e3c016826d03de097407a8017009601541e5829900620c1c00284f7002e012c02a83cb053200c41a8803f008a05dc3824045800a13dc025805507960a642b380ef0d2d00fe077869480631c1c38a85670e2500b60008005027a0bec139838f088209b2006c0ef0d25000e073868e80030004140800105be00fc17e830f00020e1c38c803f0e1a0adc00686ff0266001437281a30006027402180010e360204022836d00561b44076814d00620132006c03f05fa000416f802d0006010c002800d070e0c3c38c86e50e1a1c6c15d809d034a011c34c82f50262027c27e404783d2037419680ac801b00fc17e8001005a000c02282df000a09e4183800d0dba05cc35a81670d91011613c8706807f09cc000402d800202d437a802d0d4e0b7c14086f306aa09cc30586f30dea1bb417e82f301f500b6002825480070004016803f0cc60bfc001403f800212e4016800104e20c0a016c001005a0a04331402d800a1954072864901661e6c3c78647033a19440c382df0335000e16f830e8003000c0008019816a195a000c00300320004325802d0cc60be432e80490cc21994158803f05e2011432d83a70822085c0f481eb008e1962022c02d000609ec3314003803200b4002838f09ee148402280b5000a000c13a826f0dca1c6437987070562085c027802b03d21b4403086fe800702d4178800505fa09ec00186ed0dd61b6412c802b046205d40b986b10e921b12001c005042e07a40f580590e021b7438486f90d920abc0d1813302e6000a02cc0050056016438786df0df61b2c15880618266068c0b980ec80b300ac0218005055e0e9c12c84110462014402386e702e61b4a028c0050d8e05cc36d4047800a04cc023809703461b0a022c0b5000a13dc17887150e2e1bc417c870b056e09ec10b870503d207ac27e86fd0d9e10440234019800a006427b8043000200b405a80450dca1bcc1ad87150e321a6406d821703d60ac403886ff0da20cb409981a3040a05b40b98157012901161af831c80330014000802d0caa1984332864b0cc600fc15882750cba012405a831d00e2195c1a8864d01b60b3c09686590836068c05c4013800a1b8c32a81190dc100060668521005a00141c780130032056c0b280f50e92060c136804500be000402880590c421654301814f000a12d426a80c1081a192433c867504c60d9202cc005071e0d7c102810906560c941ba874480a3017c07b8051076618142cb80bf024901461d985970bee01e407c8605079e135c2288423085a1dfc05d80828003017c01680050e2e1994373870f0da60684157817300020fcc29185250a320dbc0924045800a0e3c00980f504da056c0c18749005a011438b86650dce1c3c36981a1055e05cc00083f300a20dac08a84250a39014610583a3075a114421b83b30a3e0b8429a4045808a04c417a80050e161b7c32e86cb007e0ac40d081730129004e0168005071e0144009804b029a07bc0cb811d0d7e0bd435b4013822a004c28e806b06c6109428a806b000a0e3c29c80590e321afc13d81cb054a0dd40cb40598752147417384f9000a0e3c1be82f506760dc429481d9017a142a009c4d104160e7c08a830900b2004c1af800504160e7c1d6845108460e3c0ab82410e9e065c12f837505490166002835f02ae0904226831280a30144160852480a30014022802d071e012c0a681ef032e013413d80a10ca2)) (q (ReplayFast.packedGroup 4 0x44068809b00550046002800f0db6001c36381a10cb202740288249038a0fbc1e382c70ee6009c359813b0cf9003e0058431000e003c068800504a5003e0048225000a093c02b400b801e00240008005071e002c1988011027e150a008c00b000a094c04d8007083a168410c80430de21b6437486c50d4e0ab40b9808e801701a4002838f0012001c0008375044e002c0df813f03be12ac06481e3049200440cb87f70872042c06b4011800a09540ad811d00a600e2005c00b000200140038333069a094c09e809b03e2085403f400b801600041a080b5000a094c065400b80d20004002838f0592002400383d3068e150c0bc8375027a002c0ef81f1023600743eb8120801702d400380050126094c10c81f1021d0026005800100120ca409c80050209002e000800900ca12a416f85b7062100260008139000a0dec012838f001202c400880230016005c006802505120a940028007009613dc02a83cb0532004c000802905e2060c0868037023a014c05b4029800e012c0c1802900be149403184668053000417b811d014d00961c3837680470dec00880010272001c002815902b60a0c0c18023007a0094140802f06ca1b440728674804b05640008005071e02c4004400b86f609e401f80050022001c025800d004a1b7c36586b70342) (q (ReplayFast.packedGroup 3 0x1e00483b3000e007a004c0010012001c062868307660a141b0808480130a1c000400780660002001c44500030014000800d0016003c09f800305be0c6c1c78289037e006c0d84003801e002c006800500060e3c1408301000e07a410b4007800a006400380b50db1001e005800d000a0e3c1408301001e001c0108009006202d43624009816a1bda001c001001e04fc0048007000a0b2401681bf0ebe0dd411384ab08a6078c07e82490006195c36c86c5028e1b52001c24903c6003c00281e90026004400186a48027192c01c864f02ca1e3c00a4011800e004435080e70d190046081814700ce1a8a007c00f000e) (ReplayFast.packedGroup 1 0x1000600d40ad815d02960662001c001050e000c07280070002001435e81cb088a0672001c001024e0014001819d015e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11986 : (runProg 5 (evenMask 217) (s11986,get4 s11986 0) p11986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h100 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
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
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u122 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126) u128 128)
  have u123 := (R u122 (R u121 Z2949 121) 122)
  have u113 := (R u122 (R u121 Z2951 121) 122)
  have u105 := (R u122 (R u121 Z2952 121) 122)
  have u89 := (R u122 (R u121 Z2953 121) 122)
  have u106 := (R u126 (R u122 (R u121 Z2997 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2998 121) 122) 126)
  have good : Claims4 f s11986 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1405,Z3589,(R (R Z5756 u106 106) u115 115)⟩,⟨(R u7 Z317 7),(R u116 (R u100 Z1861 100) 116),(R Z4463 u124 124),(R u122 Z6150 122)⟩,⟨(R u12 Z565 12),(R (R Z2239 u105 105) u123 123),(R Z5091 u84 84),(R u122 Z6602 122)⟩,⟨Z1070,(R Z2850 u56 56),(R (R Z5350 u90 90) u124 124),Z1070⟩⟩,⟨⟨(R u65 Z33 65),Z1487,Z3696,(R (R Z5805 u114 114) u124 124)⟩,⟨(R u7 Z342 7),Z1937,(R (R Z4706 u115 115) u127 127),(R u122 (R Z6298 u80 80) 122)⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z2318 u46 46) u61 61),(R Z5158 u84 84),Z6738⟩,⟨(R u7 Z1135 7),(R u57 Z3020 57),(R (R Z5397 u90 90) u114 114),(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1602 u127 127),Z3784,(R (R Z5852 u124 124) u127 127)⟩,⟨Z459,(R u71 Z2016 71),(R Z4956 u106 106),(R u122 Z6398 122)⟩,⟨(R u12 Z777 12),Z2431,(R Z5199 u90 90),(R u12 Z777 12)⟩,⟨Z1182,Z3319,(R Z5493 u127 127),Z1182⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1729,(R Z4060 u90 90),(R u122 Z6010 122)⟩,⟨(R u12 Z548 12),(R u100 Z2074 100),(R (R Z5050 u115 115) u127 127),(R u122 Z6510 122)⟩,⟨Z926,(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z5279 u114 114),Z926⟩,⟨(R (R Z1314 u30 30) u58 58),Z3498,(R (R Z5616 u106 106) u127 127),(R (R Z1314 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1409,Z3613,(R (R Z5768 u106 106) u114 114)⟩,⟨(R u71 Z324 71),(R u100 Z1866 100),(R (R Z4586 u106 106) u127 127),(R u122 (R Z6174 u80 80) 122)⟩,⟨Z629,Z2245,(R Z5102 u84 84),(R u122 Z6618 122)⟩,⟨(R Z1097 u30 30),(R u120 (R u116 Z2911 116) 120),(R (R Z5375 u90 90) u106 106),(R Z1097 u30 30)⟩⟩,⟨⟨(R u1 Z38 1),Z1553,Z3715,(R (R Z5816 u124 124) u127 127)⟩,⟨(R u71 Z363 71),(R (R Z1975 u110 110) u118 118),(R (R Z4905 u84 84) u90 90),(R u122 (R Z6334 u80 80) 122)⟩,⟨(R u7 Z713 7),Z2336,(R (R Z5170 u84 84) u124 124),(R Z7038 u80 80)⟩,⟨(R u7 Z1148 7),(R u57 Z3032 57),(R (R (R Z5407 u90 90) u114 114) u127 127),(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1606,Z3830,(R u122 Z5958 122)⟩,⟨(R (R Z491 u90 90) u106 106),(R u71 Z2023 71),(R Z4990 u127 127),(R u122 Z6418 122)⟩,⟨(R u65 Z840 65),(R Z2450 u127 127),(R (R Z5207 u90 90) u127 127),(R u65 Z840 65)⟩,⟨(R u120 Z1212 120),Z3357,(R Z5515 u114 114),(R u120 Z1212 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z1788 u36 36),(R (R Z4182 u84 84) u124 124),(R u122 Z6054 122)⟩,⟨(R u12 Z552 12),(R u57 Z2089 57),(R Z5066 u84 84),(R u122 Z6534 122)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5297 u127 127),(R (R Z966 u84 84) u115 115)⟩,⟨Z1373,Z3531,(R Z5636 u124 124),Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u12 Z1413 12),Z3645,(R (R (R Z5778 u106 106) u114 114) u127 127)⟩,⟨(R u71 Z329 71),Z1899,(R Z4667 u124 124),(R u122 Z6194 122)⟩,⟨Z646,(R u12 Z2252 12),(R (R Z5125 u84 84) u124 124),(R u122 Z6654 122)⟩,⟨(R (R Z1102 u30 30) u54 54),(R u57 Z2939 57),(R Z5383 u90 90),(R (R Z1102 u30 30) u54 54)⟩⟩,⟨⟨(R u65 Z62 65),Z1566,Z3756,(R (R Z5827 u114 114) u127 127)⟩,⟨(R Z386 u80 80),(R u7 Z1986 7),Z4922,(R u122 Z6362 122)⟩,⟨(R u7 Z723 7),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R Z5177 u84 84) u127 127),Z7086⟩,⟨(R u71 Z1163 71),Z3231,(R Z5425 u114 114),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1655 u80 80) u94 94) u128 128),Z3859,(R u122 Z5974 122)⟩,⟨(R u12 Z500 12),(R u120 Z2059 120),(R (R Z5019 u106 106) u124 124),(R u122 Z6434 122)⟩,⟨Z875,Z2454,(R Z5221 u127 127),Z875⟩,⟨(R u120 Z1224 120),Z3382,(R Z5565 u127 127),(R u120 Z1224 120)⟩⟩,⟨⟨Z269,(R u100 Z1849 100),(R (R Z4276 u90 90) u106 106),(R u122 (R Z6110 u80 80) 122)⟩,⟨(R u12 Z557 12),Z2189,(R (R Z5075 u84 84) u90 90),(R u122 Z6550 122)⟩,⟨Z973,(R Z2634 u52 52),(R Z5314 u90 90),Z973⟩,⟨(R (R Z1393 u89 89) u123 123),Z3550,(R (R Z5646 u115 115) u127 127),(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z3663,(R Z5790 u114 114)⟩,⟨Z334,Z1919,(R (R Z4690 u114 114) u127 127),(R u122 Z6218 122)⟩,⟨Z663,(R u12 Z2261 12),(R (R Z5148 u84 84) u106 106),(R u122 Z6690 122)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u57 Z2946 57),(R (R Z5391 u90 90) u114 114),(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z67 65),Z1582,Z3778,(R (R Z5841 u114 114) u124 124)⟩,⟨Z440,(R u7 Z1996 7),(R (R Z4946 u90 90) u114 114),(R u122 Z6378 122)⟩,⟨(R u71 Z746 71),Z2407,(R (R (R Z5192 u84 84) u124 124) u127 127),(R Z7192 u80 80)⟩,⟨(R u71 Z1171 71),(R u64 (R u62 Z3276 62) 64),(R Z5442 u127 127),(R u71 Z1171 71)⟩⟩,⟨⟨Z194,(R u1 Z1663 1),Z3866,(R u122 Z5994 122)⟩,⟨(R Z541 u76 76),(R u120 (R u100 Z2068 100) 120),(R Z5040 u124 124),(R u122 Z6494 122)⟩,⟨(R (R Z911 u84 84) u90 90),(R u64 Z2471 64),(R Z5246 u127 127),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z1242 57),Z3390,(R (R Z5579 u115 115) u124 124),(R u57 Z1242 57)⟩⟩,⟨⟨Z291,(R u116 (R u100 Z1856 100) 116),(R (R Z4311 u90 90) u127 127),(R u122 Z6126 122)⟩,⟨(R u12 Z561 12),Z2224,(R (R (R Z5086 u84 84) u90 90) u124 124),(R u122 Z6570 122)⟩,⟨(R u117 Z1053 117),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z5326 u90 90) u127 127),(R u117 Z1053 117)⟩,⟨Z1398,Z3566,(R (R Z5745 u115 115) u124 124),Z1398⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u12 Z1406 12),Z3594,(R (R Z5759 u106 106) u124 124)⟩,⟨(R u71 Z320 71),(R u100 Z1862 100),(R Z4467 u127 127),(R u122 Z6154 122)⟩,⟨Z599,(R (R Z2241 u105 105) u123 123),(R Z5093 u84 84),(R u122 Z6606 122)⟩,⟨Z1076,(R u120 (R u117 Z2854 117) 120),(R (R Z5351 u90 90) u127 127),Z1076⟩⟩,⟨⟨Z35,(R (R (R Z1495 u89 89) u94 94) u125 125),Z3708,(R (R Z5806 u114 114) u127 127)⟩,⟨(R u7 Z343 7),Z1954,(R (R Z4707 u115 115) u127 127),(R u122 (R Z6302 u80 80) 122)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z2319 u46 46) u61 61),(R (R Z5159 u84 84) u114 114),(R Z6749 u80 80)⟩,⟨(R u7 Z1137 7),(R u57 Z3021 57),(R (R Z5401 u90 90) u124 124),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1603 u127 127),Z3786,(R (R (R Z5855 u114 114) u115 115) u124 124)⟩,⟨(R (R Z487 u76 76) u90 90),(R u71 Z2018 71),Z4958,(R u122 Z6406 122)⟩,⟨Z811,Z2434,(R Z5200 u90 90),Z811⟩,⟨(R Z1205 u56 56),Z3326,(R (R Z5498 u114 114) u127 127),(R Z1205 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1732,(R Z4084 u106 106),(R u122 Z6014 122)⟩,⟨(R u12 Z549 12),(R u120 (R u100 Z2075 100) 120),(R (R Z5056 u124 124) u127 127),(R u122 Z6514 122)⟩,⟨Z938,(R u57 Z2509 57),(R Z5291 u127 127),Z938⟩,⟨Z1341,Z3505,Z5618,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u12 Z1410 12),Z3620,(R (R Z5772 u106 106) u124 124)⟩,⟨(R u71 Z325 71),Z1871,(R Z4618 u127 127),(R u122 Z6178 122)⟩,⟨Z631,(R u12 Z2246 12),(R (R Z5113 u84 84) u124 124),(R u122 Z6634 122)⟩,⟨(R Z1099 u54 54),(R u120 Z2914 120),(R (R (R Z5376 u90 90) u106 106) u114 114),(R Z1099 u54 54)⟩⟩,⟨⟨(R u1 Z39 1),Z1554,Z3733,(R Z5817 u114 114)⟩,⟨(R u71 Z364 71),(R (R Z1976 u110 110) u118 118),(R (R Z4915 u84 84) u114 114),(R u122 Z6350 122)⟩,⟨(R u7 Z714 7),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R Z5171 u84 84) u127 127),Z7043⟩,⟨(R u7 Z1149 7),(R u57 Z3033 57),(R (R (R Z5410 u90 90) u115 115) u124 124),(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1614,Z3833,(R u122 Z5962 122)⟩,⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z2052 u36 36),Z5005,(R u122 Z6422 122)⟩,⟨(R u65 Z843 65),(R Z2451 u127 127),Z5208,(R u65 Z843 65)⟩,⟨(R u120 Z1217 120),Z3359,(R Z5519 u124 124),(R u120 Z1217 120)⟩⟩,⟨⟨Z247,(R u100 Z1793 100),(R (R Z4183 u84 84) u124 124),(R u122 Z6062 122)⟩,⟨(R u12 Z553 12),(R (R Z2157 u46 46) u58 58),(R (R Z5071 u84 84) u124 124),(R u122 Z6538 122)⟩,⟨(R (R Z968 u84 84) u115 115),Z2629,(R (R Z5301 u114 114) u124 124),(R (R Z968 u84 84) u115 115)⟩,⟨Z1375,Z3533,(R Z5637 u127 127),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u12 Z1414 12),Z3649,(R (R (R Z5781 u106 106) u115 115) u124 124)⟩,⟨(R u71 Z330 71),(R u117 Z1900 117),(R Z4670 u127 127),(R u122 Z6202 122)⟩,⟨Z647,Z2254,(R (R Z5126 u84 84) u127 127),(R u122 Z6658 122)⟩,⟨Z1108,(R u57 Z2940 57),(R (R Z5384 u90 90) u114 114),Z1108⟩⟩,⟨⟨(R u65 Z63 65),Z1579,Z3763,(R (R Z5830 u115 115) u124 124)⟩,⟨(R u65 Z415 65),(R u7 Z1987 7),(R Z4927 u106 106),(R u122 Z6366 122)⟩,⟨(R u7 Z725 7),Z2401,(R (R (R Z5181 u84 84) u114 114) u124 124),Z7088⟩,⟨(R u71 Z1165 71),(R u64 (R u62 Z3265 62) 64),(R Z5429 u124 124),(R u71 Z1165 71)⟩⟩,⟨⟨Z141,(R (R (R Z1656 u80 80) u94 94) u128 128),Z3861,(R u122 Z5978 122)⟩,⟨Z531,(R u100 Z2061 100),(R (R Z5020 u106 106) u127 127),(R u122 Z6438 122)⟩,⟨Z877,Z2459,Z5222,Z877⟩,⟨(R u120 Z1228 120),Z3384,(R Z5570 u124 124),(R u120 Z1228 120)⟩⟩,⟨⟨Z287,(R u116 (R u100 Z1850 100) 116),(R (R Z4306 u90 90) u124 124),(R u122 Z6114 122)⟩,⟨(R u12 Z558 12),Z2194,(R (R Z5079 u84 84) u90 90),(R u122 Z6554 122)⟩,⟨Z976,(R Z2635 u52 52),(R Z5318 u90 90),Z976⟩,⟨Z1394,Z3551,(R (R Z5652 u124 124) u127 127),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1447,Z3689,(R Z5794 u124 124)⟩,⟨(R u7 Z338 7),Z1924,(R (R Z4691 u114 114) u127 127),(R u122 Z6222 122)⟩,⟨(R (R Z675 u30 30) u46 46),(R u100 Z2273 100),(R (R Z5150 u84 84) u106 106),(R u122 Z6698 122)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u57 Z2947 57),(R (R Z5392 u90 90) u115 115),(R (R Z1127 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z68 65),Z1584,Z3780,(R (R Z5842 u114 114) u127 127)⟩,⟨(R u12 Z452 12),(R u7 Z1997 7),(R (R Z4950 u90 90) u124 124),(R u122 Z6382 122)⟩,⟨(R u71 Z748 71),Z2413,(R Z5193 u90 90),Z7214⟩,⟨(R u71 Z1172 71),(R u64 (R u62 Z3277 62) 64),(R Z5463 u127 127),(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u1 Z1672 1),Z3868,(R u122 Z5998 122)⟩,⟨(R Z544 u76 76),(R u120 Z2070 120),(R Z5041 u127 127),(R u122 Z6498 122)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z2501 u110 110) u128 128),(R Z5270 u106 106),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1310 u30 30) u58 58),Z3454,(R (R Z5586 u124 124) u127 127),(R (R Z1310 u30 30) u58 58)⟩⟩,⟨⟨Z293,(R u116 (R u100 Z1858 100) 116),(R Z4415 u124 124),(R u122 Z6130 122)⟩,⟨(R u12 Z562 12),Z2233,(R (R (R Z5087 u84 84) u90 90) u127 127),(R u122 Z6574 122)⟩,⟨(R u117 Z1056 117),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R Z5338 u90 90) u124 124),(R u117 Z1056 117)⟩,⟨(R u12 Z1402 12),Z3568,(R (R Z5746 u115 115) u127 127),(R u12 Z1402 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1407,Z3595,(R (R Z5760 u106 106) u127 127)⟩,⟨(R u71 Z321 71),(R u116 (R u100 Z1863 100) 116),(R (R Z4582 u106 106) u124 124),(R u122 Z6158 122)⟩,⟨Z609,Z2242,(R (R Z5100 u84 84) u124 124),(R u122 Z6610 122)⟩,⟨Z1077,(R u120 (R u117 Z2855 117) 120),(R (R Z5372 u90 90) u127 127),Z1077⟩⟩,⟨⟨(R u1 Z36 1),(R (R (R Z1496 u89 89) u94 94) u125 125),Z3712,(R (R Z5809 u115 115) u124 124)⟩,⟨(R u7 Z344 7),(R (R Z1971 u110 110) u118 118),(R (R Z4731 u124 124) u127 127),(R u122 (R Z6306 u80 80) 122)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z2320 u46 46) u61 61),(R (R Z5163 u84 84) u124 124),Z6754⟩,⟨(R u7 Z1139 7),(R u57 Z3022 57),(R (R Z5402 u90 90) u127 127),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1604 u127 127),Z3824,(R (R (R Z5868 u115 115) u124 124) u127 127)⟩,⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R u71 Z2019 71),(R Z4965 u127 127),(R u122 Z6410 122)⟩,⟨(R u1 Z814 1),Z2440,(R Z5201 u90 90),(R u1 Z814 1)⟩,⟨(R Z1207 u56 56),Z3351,(R (R Z5501 u115 115) u124 124),(R Z1207 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z1763 u106 106) u114 114),(R Z4115 u124 124),(R u122 Z6018 122)⟩,⟨(R u12 Z550 12),(R u120 Z2076 120),(R Z5058 u84 84),(R u122 Z6518 122)⟩,⟨Z940,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5292 u114 114),Z940⟩,⟨Z1358,Z3527,(R Z5630 u124 124),Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u12 Z1411 12),Z3642,(R (R Z5773 u106 106) u127 127)⟩,⟨(R u71 Z326 71),(R Z1894 u53 53),(R Z4643 u124 124),(R u122 Z6182 122)⟩,⟨Z635,Z2248,(R (R Z5114 u84 84) u127 127),(R u122 Z6638 122)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u120 (R u116 Z2923 116) 120),(R (R (R Z5380 u90 90) u106 106) u124 124),(R (R Z1100 u30 30) u54 54)⟩⟩,⟨⟨(R u1 Z42 1),Z1557,Z3735,(R Z5821 u124 124)⟩,⟨(R u71 Z366 71),(R u7 Z1981 7),(R (R Z4920 u84 84) u127 127),(R u122 Z6354 122)⟩,⟨(R u7 Z720 7),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R Z5172 u84 84) u114 114),(R Z7072 u80 80)⟩,⟨(R u71 Z1158 71),(R (R Z3095 u52 52) u58 58),(R (R (R Z5411 u90 90) u115 115) u127 127),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1637,Z3835,(R u122 Z5966 122)⟩,⟨Z493,(R (R Z2053 u36 36) u56 56),(R Z5011 u127 127),(R u122 Z6426 122)⟩,⟨(R u65 Z849 65),(R Z2452 u127 127),Z5209,(R u65 Z849 65)⟩,⟨Z1222,Z3375,(R Z5541 u127 127),Z1222⟩⟩,⟨⟨Z267,(R Z1817 u115 115),(R (R Z4187 u84 84) u127 127),(R u122 Z6078 122)⟩,⟨(R u12 Z554 12),(R (R Z2159 u46 46) u58 58),(R (R Z5072 u84 84) u127 127),(R u122 Z6542 122)⟩,⟨(R Z969 u115 115),Z2632,(R (R Z5302 u114 114) u127 127),(R Z969 u115 115)⟩,⟨(R (R Z1389 u89 89) u123 123),Z3545,(R (R Z5642 u114 114) u127 127),(R (R Z1389 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1442 u84 84) u90 90) u124 124),Z3651,(R (R (R Z5782 u106 106) u115 115) u127 127)⟩,⟨(R u71 Z331 71),(R u117 Z1905 117),(R (R Z4686 u114 114) u124 124),(R u122 Z6210 122)⟩,⟨Z651,(R u12 Z2255 12),(R (R Z5146 u84 84) u124 124),(R u122 Z6674 122)⟩,⟨Z1114,(R u57 Z2941 57),(R (R Z5388 u90 90) u124 124),Z1114⟩⟩,⟨⟨(R u65 Z64 65),Z1580,Z3775,(R (R Z5831 u115 115) u127 127)⟩,⟨(R u65 Z418 65),(R u7 Z1990 7),(R Z4931 u114 114),(R u122 Z6370 122)⟩,⟨(R u71 Z742 71),Z2402,(R (R (R Z5182 u84 84) u114 114) u127 127),Z7091⟩,⟨(R u71 Z1167 71),(R u64 (R u62 Z3267 62) 64),(R Z5437 u114 114),(R u71 Z1167 71)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1658 u80 80) u94 94) u128 128),Z3862,(R u122 Z5986 122)⟩,⟨Z535,(R u120 Z2064 120),(R Z5027 u124 124),(R u122 Z6454 122)⟩,⟨Z879,Z2461,(R Z5234 u127 127),Z879⟩,⟨(R Z1229 u84 84),Z3385,(R Z5571 u127 127),(R Z1229 u84 84)⟩⟩,⟨⟨Z288,(R u116 (R u100 Z1852 100) 116),(R (R Z4307 u90 90) u124 124),(R u122 Z6118 122)⟩,⟨(R u12 Z559 12),Z2207,(R (R Z5080 u84 84) u90 90),(R u122 Z6558 122)⟩,⟨Z982,(R u117 Z2761 117),(R (R Z5321 u90 90) u114 114),Z982⟩,⟨Z1396,Z3563,(R (R Z5716 u106 106) u127 127),Z1396⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1470 u30 30) u61 61),Z3690,(R Z5796 u114 114)⟩,⟨(R u7 Z340 7),Z1925,(R (R Z4703 u115 115) u124 124),(R u122 Z6238 122)⟩,⟨(R (R Z677 u30 30) u46 46),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z5155 u84 84) u106 106) u124 124),Z6731⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5395 u90 90) u124 124),(R (R Z1128 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z69 65),Z1585,Z3782,(R (R Z5845 u115 115) u124 124)⟩,⟨(R u12 Z453 12),(R u71 Z2007 71),(R (R Z4951 u90 90) u127 127),(R u122 Z6386 122)⟩,⟨(R u71 Z749 71),Z2428,(R Z5195 u90 90),(R Z7410 u80 80)⟩,⟨(R u71 Z1174 71),(R u64 (R u62 Z3280 62) 64),(R (R Z5472 u106 106) u127 127),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u65 Z1698 65),Z3875,(R u122 Z6002 122)⟩,⟨Z545,(R u120 Z2072 120),(R (R Z5046 u114 114) u127 127),(R u122 Z6502 122)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R Z5275 u106 106) u124 124),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1311 u30 30) u58 58),Z3456,(R Z5607 u127 127),(R (R Z1311 u30 30) u58 58)⟩⟩,⟨⟨Z294,(R u100 Z1859 100),(R Z4418 u127 127),(R u122 Z6134 122)⟩,⟨(R u12 Z563 12),(R (R Z2236 u105 105) u123 123),(R Z5088 u84 84),(R u122 Z6582 122)⟩,⟨(R u117 Z1058 117),Z2825,(R (R Z5339 u90 90) u127 127),(R u117 Z1058 117)⟩,⟨Z1403,Z3569,(R Z5754 u106 106),Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u12 Z1408 12),Z3612,(R (R Z5767 u106 106) u127 127)⟩,⟨(R u71 Z322 71),(R u116 (R u100 Z1864 100) 116),(R (R Z4583 u106 106) u124 124),(R u122 Z6166 122)⟩,⟨Z628,Z2243,(R (R Z5101 u84 84) u127 127),(R u122 Z6614 122)⟩,⟨Z1088,(R u120 (R u116 Z2910 116) 120),(R (R Z5373 u90 90) u106 106),Z1088⟩⟩,⟨⟨(R u1 Z37 1),(R (R (R Z1498 u89 89) u94 94) u125 125),Z3713,(R (R Z5810 u115 115) u127 127)⟩,⟨(R u71 Z361 71),(R (R Z1974 u110 110) u118 118),(R Z4904 u84 84),(R u122 (R Z6310 u80 80) 122)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z2321 u61 61),(R (R Z5164 u84 84) u127 127),(R Z6783 u80 80)⟩,⟨(R u7 Z1146 7),(R u57 Z3030 57),(R (R (R Z5406 u90 90) u114 114) u124 124),(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1605 u127 127),Z3825,(R u122 Z5954 122)⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R u71 Z2022 71),(R Z4978 u127 127),(R u122 Z6414 122)⟩,⟨(R u1 Z823 1),(R Z2448 u127 127),(R (R Z5206 u90 90) u124 124),(R u1 Z823 1)⟩,⟨Z1210,Z3353,(R (R Z5508 u124 124) u127 127),Z1210⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z1787 u36 36),(R Z4118 u127 127),(R u122 Z6046 122)⟩,⟨(R u12 Z551 12),(R u57 Z2086 57),(R Z5060 u84 84),(R u122 Z6522 122)⟩,⟨(R Z964 u84 84),(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5296 u124 124),(R Z964 u84 84)⟩,⟨Z1372,Z3530,(R Z5631 u127 127),Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1412,Z3644,(R (R (R Z5777 u106 106) u114 114) u124 124)⟩,⟨(R u71 Z327 71),(R Z1897 u53 53),(R Z4666 u124 124),(R u122 Z6190 122)⟩,⟨Z644,(R u12 Z2249 12),(R (R Z5121 u84 84) u114 114),(R u122 Z6642 122)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R (R Z5381 u90 90) u106 106) u127 127),(R (R Z1101 u30 30) u54 54)⟩⟩,⟨⟨(R u1 Z45 1),Z1560,Z3741,(R Z5822 u127 127)⟩,⟨(R u71 Z370 71),(R u7 Z1984 7),(R Z4921 u90 90),(R u122 Z6358 122)⟩,⟨(R u7 Z722 7),(R (R Z2345 u110 110) u125 125),(R (R Z5176 u84 84) u124 124),Z7082⟩,⟨(R u71 Z1161 71),(R u64 Z3221 64),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1654 u94 94) u128 128),Z3854,(R u122 (R Z5970 u80 80) 122)⟩,⟨(R u12 Z497 12),(R (R Z2055 u36 36) u56 56),(R (R Z5015 u106 106) u114 114),(R u122 Z6430 122)⟩,⟨Z864,(R Z2453 u127 127),(R Z5216 u114 114),Z864⟩,⟨(R u120 Z1223 120),Z3380,(R (R Z5550 u106 106) u127 127),(R u120 Z1223 120)⟩⟩,⟨⟨Z268,(R u116 (R u100 Z1847 100) 116),(R Z4247 u124 124),(R u122 Z6102 122)⟩,⟨(R u12 Z555 12),(R (R Z2162 u46 46) u58 58),(R (R Z5073 u84 84) u90 90),(R u122 Z6546 122)⟩,⟨Z971,Z2633,(R (R Z5305 u115 115) u124 124),Z971⟩,⟨(R (R Z1391 u89 89) u123 123),Z3547,(R (R Z5645 u115 115) u124 124),(R (R Z1391 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z3661,(R (R (R Z5788 u106 106) u124 124) u127 127)⟩,⟨(R u71 Z333 71),(R u117 Z1911 117),(R (R Z4687 u114 114) u124 124),(R u122 Z6214 122)⟩,⟨Z652,(R u12 Z2258 12),(R (R Z5147 u84 84) u127 127),(R u122 Z6678 122)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u57 Z2945 57),(R (R Z5389 u90 90) u127 127),(R (R Z1124 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z66 65),Z1581,Z3776,(R (R Z5837 u124 124) u127 127)⟩,⟨(R u65 Z424 65),(R u7 Z1995 7),(R Z4936 u127 127),(R u122 Z6374 122)⟩,⟨(R u71 Z745 71),Z2404,(R (R (R Z5185 u84 84) u115 115) u124 124),Z7094⟩,⟨(R u71 Z1169 71),(R u64 (R u62 Z3268 62) 64),(R Z5441 u124 124),(R u71 Z1169 71)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z1659,Z3863,(R u122 Z5990 122)⟩,⟨(R Z540 u76 76),(R u100 Z2067 100),(R Z5028 u127 127),(R u122 Z6478 122)⟩,⟨Z882,Z2463,(R Z5241 u114 114),Z882⟩,⟨(R u57 Z1239 57),Z3388,(R (R Z5576 u114 114) u127 127),(R u57 Z1239 57)⟩⟩,⟨⟨Z289,(R u116 (R u100 Z1854 100) 116),(R (R Z4310 u90 90) u127 127),(R u122 Z6122 122)⟩,⟨(R u12 Z560 12),Z2222,(R (R Z5081 u84 84) u90 90),(R u122 Z6566 122)⟩,⟨Z1023,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R Z5325 u90 90) u124 124),Z1023⟩,⟨(R u12 Z1397 12),Z3564,(R Z5724 u127 127),(R u12 Z1397 12)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1472 u30 30) u61 61),Z3691,(R Z5800 u124 124)⟩,⟨(R u7 Z341 7),Z1928,(R (R Z4704 u115 115) u124 124),(R u122 (R Z6294 u80 80) 122)⟩,⟨Z683,Z2295,(R (R (R Z5156 u84 84) u106 106) u127 127),(R Z6733 u80 80)⟩,⟨(R u7 Z1132 7),(R u57 Z3019 57),(R (R Z5396 u90 90) u127 127),(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1601 u127 127),Z3783,(R (R Z5846 u115 115) u127 127)⟩,⟨(R u12 Z456 12),(R u71 Z2012 71),Z4952,(R u122 Z6390 122)⟩,⟨(R u71 Z751 71),Z2429,(R (R Z5198 u90 90) u106 106),Z7517⟩,⟨(R u71 Z1175 71),Z3318,(R Z5479 u124 124),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1712,Z3881,(R u122 Z6006 122)⟩,⟨(R u12 Z547 12),(R u120 (R u100 Z2073 100) 120),(R (R Z5049 u115 115) u124 124),(R u122 Z6506 122)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R Z5276 u106 106) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1313 u30 30) u58 58),Z3458,(R (R Z5615 u106 106) u124 124),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨Z296,(R u116 (R u100 Z1860 100) 116),(R Z4419 u127 127),(R u122 Z6142 122)⟩,⟨(R u12 Z564 12),(R (R Z2238 u105 105) u123 123),(R Z5089 u84 84),(R u122 Z6586 122)⟩,⟨(R u117 Z1064 117),(R (R Z2849 u53 53) u56 56),(R (R Z5346 u90 90) u114 114),(R u117 Z1064 117)⟩,⟨(R u12 Z1404 12),Z3570,(R (R Z5755 u106 106) u114 114),(R u12 Z1404 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11986 ok11986)
