import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s33747 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 57349) (lf 57349)) (node (lf 4228128799) (lf 9150503893848021368884) (lf 4228128799) (lf 4228128799)) (node (lf 12953559201) (lf 7969876222341210996748) (lf 12953559201) (lf 12953559201)) (lf 995415378645057692)) (node (node (lf 1138699) (lf 954848892238331932) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 9150566947541339553850) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 6272613645666841002010) (lf 57729796874249) (lf 57729796874249)) (lf 1044962122311188646)) (node (node (lf 14026940557) (lf 1117004867103031372) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 9150639019429028773972) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 7674737337554715590692) (lf 14966989007) (lf 14966989007)) (lf 7986667575)) (node (node (lf 10134659209) (lf 9150503880653881835548) (lf 10134659209) (lf 10134659209)) (node (lf 4362543159) (lf 7674728314962298044424) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151174) (lf 7969903271426765963326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522845))) (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 14966579351) (lf 9150620987438333214772) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 6125039689778361270292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 53332689952801)) (node (node (lf 112709673787525) (lf 98965375221812) (lf 112709673787525) (lf 112709673787525)) (node (lf 7046733833) (lf 8486457142587358347328) (lf 7046733833) (lf 7046733833)) (node (lf 129206375243971) (lf 8560054946807259938842) (lf 129206375243971) (lf 129206375243971)) (lf 1630361895557480490)) (node (node (lf 12013707411) (lf 1117012563684425818) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 5682227753418909384712) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632368042000) (lf 1044926379994841126) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 991329)) (node (node (lf 50031738724379) (lf 819749696624312364) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 6051198665889813790732) (lf 105015911276715) (lf 105015911276715)) (node (lf 999917878962077846) (lf 8560262142076933308496) (lf 999917878962077846) (lf 999917878962077846)) (lf 3440941))) (node (node (node (lf 2483101701) (lf 3391851) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 918834385984782390) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 891794094777892884) (lf 954875284410613892) (lf 954875284410613892)) (lf 15772442787)) (node (node (lf 647185) (lf 1035927979182309430) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 1117004865827602504) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104516) (lf 8560262112390119358490) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1958123)) (node (node (lf 14295408787) (lf 9150359765465805717532) (lf 14295408787) (lf 14295408787)) (node (lf 1387139475112869908) (lf 7453178234893030866952) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134467) (lf 1044928579018096682) (lf 14430134467) (lf 14430134467)) (lf 3326217)) (node (node (lf 8043618172539877081226) (lf 981879283209945132) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685058221) (lf 6272586616372495335436) (lf 12685058221) (lf 12685058221)) (lf 12691900407449987481672) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 3557072901) (lf 8043645209526441345082) (lf 3557072901) (lf 3557072901)) (node (lf 57729259987013) (lf 693636809745448982) (lf 57729259987013) (lf 57729259987013)) (lf 61029808136231)) (node (node (lf 1433735) (lf 954868683447631936) (lf 1433735) (lf 1433735)) (node (lf 103915460059277) (lf 9150539935839179931724) (lf 103915460059277) (lf 103915460059277)) (node (lf 990906280989769868) (lf 8560289137286418513952) (lf 990906280989769868) (lf 990906280989769868)) (lf 974947)) (node (node (lf 10256777031044682629126) (lf 7896044218846057807900) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638307581975) (lf 8191102041038283653128) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237829) (lf 999907975236206648) (lf 121510599237829) (lf 121510599237829)) (lf 3277077)) (node (node (lf 103914386186381) (lf 9150422829054728552500) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575599) (lf 6125057699778824273932) (lf 12953575599) (lf 12953575599)) (lf 121510733373595) (lf 3293511)))) (node (node (node (node (lf 548869) (lf 3473749) (lf 548869) (lf 548869)) (node (lf 6375596059) (lf 8634031088580233429044) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 8560262104693537964044) (lf 5033730115) (lf 5033730115)) (lf 12913153249393756454942)) (node (node (lf 614411) (lf 1116978478823964700) (lf 614411) (lf 614411)) (node (lf 1035923583015338118) (lf 9150620990736868098106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99135754527527676485861384) (lf 7305631313796454940698) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8121032807)) (node (node (lf 1319057) (lf 1117009264881107028) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 1117010363385905238) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 8560262117887677497380) (lf 16040714443) (lf 16040714443)) (lf 13872496543862660726840)) (node (node (lf 14563860617) (lf 963856088607408156) (lf 14563860617) (lf 14563860617)) (node (lf 66524816023605) (lf 7674737322161552801800) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441748167) (lf 8560181070686570725444) (lf 119311441748167) (lf 119311441748167)) (lf 3277089))) (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 10625612834976808796176) (lf 9150422830154240180278) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926090784102505085681668) (lf 7305631310497920057364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 12986944728738332016672)) (node (node (lf 95118293049477) (lf 1116991672695062580) (lf 95118293049477) (lf 95118293049477)) (node (lf 1333122668064702472) (lf 8486466149786613104704) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 129207314800843) (lf 909811792090693658) (lf 129207314800843) (lf 129207314800843)) (lf 129207851638955)) (node (node (lf 14161207443) (lf 128652189450336) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 630578718380752904) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 8560145025396877279270) (lf 1728595) (lf 1728595)) (lf 3195139)) (node (node (lf 102815008792731) (lf 864785692898099244) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221098) (lf 7010429357724455305228) (lf 855787295844221098) (lf 855787295844221098)) (lf 48934106603593) (lf 3391797))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 12013838499) (lf 8486457137089800208438) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1044916484390191124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15637979301)) (node (node (lf 647199) (lf 864793392365174842) (lf 647199) (lf 647199)) (node (lf 8633913990596238000266) (lf 1117009263874179144) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082885) (lf 7674593220167616217120) (lf 114912724082885) (lf 114912724082885)) (lf 16040911023)) (node (node (lf 10537312389) (lf 8633886960198017777692) (lf 10537312389) (lf 10537312389)) (node (lf 99517816152213) (lf 720650710928326664) (lf 99517816152213) (lf 99517816152213)) (node (lf 8043744303020015894674) (lf 8560199070791429079082) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260685)) (node (node (lf 15944730714125) (lf 1116987273641721900) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 7453178237092054122508) (lf 1564735) (lf 1564735)) (lf 16711885013) (lf 3309887))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 99517413499013) (lf 954865381221662778) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 747680005273993238) (lf 44535120453641) (lf 44535120453641)) (lf 108203214782563847118569510)) (node (node (lf 1695919) (lf 1035933476740448320) (lf 1695919) (lf 1695919)) (node (lf 846771849111306380) (lf 1035940071327137868) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465227) (lf 8191102056431446442020) (lf 5436465227) (lf 5436465227)) (lf 811059)) (node (node (lf 10671546515) (lf 864776895194464284) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730988573316399126) (lf 882780298319167496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990910679573217428) (lf 972888576092618808) (lf 990910679573217428) (lf 990910679573217428)) (lf 3227927)) (node (node (lf 103914654638221) (lf 7896071253637961613364) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325111) (lf 7453232280287582666764) (lf 12819325111) (lf 12819325111)) (lf 120410684874907) (lf 3162443)))) (node (node (node (node (lf 548875) (lf 3408215) (lf 548875) (lf 548875)) (node (lf 10805829787) (lf 8634040095779488186420) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 6272586620770541846548) (lf 13624713411) (lf 13624713411)) (lf 14967070927)) (node (node (lf 1663115) (lf 94564442800139) (lf 1663115) (lf 1663115)) (node (lf 3825524773) (lf 105559559307328) (lf 3825524773) (lf 3825524773)) (node (lf 99739700883462732043010058) (lf 7969732114849716273178) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16712016103)) (node (node (lf 1543675923) (lf 117657073090646) (lf 1543675923) (lf 1543675923)) (node (lf 1581231) (lf 1117012562409160794) (lf 1581231) (lf 1581231)) (node (lf 1712209) (lf 8560054953404329705510) (lf 1712209) (lf 1712209)) (lf 1810621)) (node (node (lf 87970997764232) (lf 9150566931048665137180) (lf 87970997764232) (lf 87970997764232)) (node (lf 34638576050203) (lf 8560226073697495678984) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441649815) (lf 7969903275824812474438) (lf 119311441649815) (lf 119311441649815)) (lf 3260711))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 12953329823) (lf 864791190456238134) (lf 12953329823) (lf 12953329823)) (node (lf 11953868503918762827780) (lf 738671706507608084) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1892579)) (node (node (lf 7526974222789667537028) (lf 864791193341919286) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884532267569981440010) (lf 9150566950839874437184) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 1044919782925074458) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 129207784521898)) (node (node (lf 1220629) (lf 1117019160485757030) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 5903624711100845686792) (lf 12282388643) (lf 12282388643)) (node (lf 5839151123) (lf 8560181054193896308774) (lf 5839151123) (lf 5839151123)) (lf 3318163)) (node (node (lf 120409073885339) (lf 1116987273641525292) (lf 120409073885339) (lf 120409073885339)) (node (lf 855786745484361882) (lf 7674512144379207122956) (lf 855786745484361882) (lf 855786745484361882)) (lf 66526426882121) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 9150548930943806783542) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 7969885233938512265236) (lf 127008023044291) (lf 127008023044291)) (lf 15570862244)) (node (node (lf 1187975) (lf 102261024309259) (lf 1187975) (lf 1187975)) (node (lf 164929764409380) (lf 1117010363385823304) (lf 164929764409380) (lf 164929764409380)) (node (lf 112713566560397) (lf 891800691847659552) (lf 112713566560397) (lf 112713566560397)) (lf 16040943823)) (node (node (lf 14295408773) (lf 7896026204447548293148) (lf 14295408773) (lf 14295408773)) (node (lf 99517749035156) (lf 7305649318299359805448) (lf 99517749035156) (lf 99517749035156)) (node (lf 1531272257522515988) (lf 891820483057057848) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244303)) (node (node (lf 1279039888305635340) (lf 819754093060210740) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732417495893935505438) (lf 6125039685380314759180) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1558297154224275530) (lf 3195205))) (node (node (node (lf 1237127) (lf 85771235328007) (lf 1237127) (lf 1237127)) (node (lf 810742502000967812) (lf 918836585008037946) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852101) (lf 972859988790149142) (lf 48933703852101) (lf 48933703852101)) (lf 131407277777095)) (node (node (lf 2214731789) (lf 112159514787912) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 9150639015030982262860) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 855774093315080228) (lf 5302214727) (lf 5302214727)) (lf 1859763)) (node (node (lf 14429708439) (lf 864776896805077020) (lf 14429708439) (lf 14429708439)) (node (lf 104465887019174) (lf 972852292208754696) (lf 104465887019174) (lf 104465887019174)) (node (lf 1761367) (lf 1044949469739221048) (lf 1761367) (lf 1761367)) (lf 3162395)) (node (node (lf 6936696433977169445004) (lf 8633941016587685855284) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819292319) (lf 855760899175546892) (lf 12819292319) (lf 12819292319)) (lf 990912328639266970) (lf 3342667)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 1035926877187604532) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 7453178241490100633620) (lf 14161600707) (lf 14161600707)) (lf 1004422578034032798)) (node (node (lf 81000833945388945089052676) (lf 1116987274916986924) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7046897703) (lf 918839883542921280) (lf 7046897703) (lf 7046897703)) (node (lf 113813212455107) (lf 8560036932408750424090) (lf 113813212455107) (lf 113813212455107)) (lf 61030076604459)) (node (node (lf 1812127763) (lf 119855827910746) (lf 1812127763) (lf 1812127763)) (node (lf 1581201) (lf 1117019159478976608) (lf 1581201) (lf 1581201)) (node (lf 101553310987325458780586000) (lf 909818389160460326) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1949886)) (node (node (lf 118757994446984) (lf 9150620974244193681436) (lf 118757994446984) (lf 118757994446984)) (node (lf 105016045559979) (lf 8560289124092278980616) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976533143) (lf 8560262136579375169606) (lf 122609976533143) (lf 122609976533143)) (lf 3195179))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 954863182198407222) (lf 12953329809) (lf 12953329809)) (node (lf 14295867589) (lf 8560036929110215540756) (lf 14295867589) (lf 14295867589)) (lf 15772475619)) (node (node (lf 139275) (lf 954863185889493046) (lf 139275) (lf 139275)) (node (lf 129204227498147) (lf 9150620994035402981440) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 7969885237237047148570) (lf 44535388921925) (lf 44535388921925)) (lf 1648378493627318350)) (node (node (lf 10182981046450943836164) (lf 1117021359777448042) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6863008549520194945170) (lf 5903651732698609958920) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698586323) (lf 8560289140584953397286) (lf 14698586323) (lf 14698586323)) (lf 3178761)) (node (node (lf 6862900449933387776138) (lf 8486457131592242069548) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 8781316788803793485836) (lf 12685107357) (lf 12685107357)) (lf 66526963769417) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 1053942375477149750) (lf 1351717) (lf 1351717)) (node (lf 1035945575865442438) (lf 8560262109091584475156) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 61029942616103)) (node (node (lf 1302667) (lf 1116994971229945914) (lf 1302667) (lf 1302667)) (node (lf 12684992683) (lf 128649974775880) (lf 12684992683) (lf 12684992683)) (node (lf 121510062301325) (lf 999887084515164192) (lf 121510062301325) (lf 121510062301325)) (lf 1958121)) (node (node (lf 117110136283269) (lf 8633895967397272535068) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930791) (lf 747672308692598792) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530389) (lf 1044942872669356088) (lf 119311307530389) (lf 119311307530389)) (lf 3490067)) (node (node (lf 88521223397517) (lf 8043600170231632674868) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405471) (lf 7305631306099873546252) (lf 106115691405471) (lf 106115691405471)) (lf 122610379350227) (lf 3162439))) (node (node (node (lf 4899086345) (lf 810733704162213916) (lf 4899086345) (lf 4899086345)) (node (lf 3691372583) (lf 963872581281824826) (lf 3691372583) (lf 3691372583)) (node (lf 48933166948361) (lf 8560145016600784257046) (lf 48933166948361) (lf 48933166948361)) (lf 127008828350631)) (node (node (lf 5436088337) (lf 136348502523976) (lf 5436088337) (lf 5436088337)) (node (lf 1433771) (lf 1035944469373648980) (lf 1433771) (lf 1433771)) (node (lf 7449731143) (lf 936838887815708708) (lf 7449731143) (lf 7449731143)) (lf 8121147479)) (node (node (lf 118209782145171) (lf 918820090991411228) (lf 118209782145171) (lf 118209782145171)) (node (lf 855784546461073558) (lf 7305766411889671651336) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232775720983) (lf 1044957166320730168) (lf 52232775720983) (lf 52232775720983)) (lf 3326235)) (node (node (lf 8117414157133615890572) (lf 98962489540660) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362592289) (lf 972854491232010252) (lf 4362592289) (lf 4362592289)) (lf 14832853149) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 90117) (lf 90117)) (node (lf 6375612447) (lf 7896161325630509187124) (lf 6375612447) (lf 6375612447)) (node (lf 106115624304800) (lf 7453376395475658784780) (lf 106115624304800) (lf 106115624304800)) (lf 1826911)) (node (node (lf 106507) (lf 85771235885084) (lf 106507) (lf 106507)) (node (lf 100617059360931) (lf 1035930175722487866) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333745161) (lf 720660606532976666) (lf 57730333745161) (lf 57730333745161)) (lf 1071983720075411622)) (node (node (lf 10805715081) (lf 963886877818667092) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 9150566962934502342742) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 7969885242734605287460) (lf 16040730831) (lf 16040730831)) (lf 2039929)) (node (node (lf 14563860629) (lf 7896161312436369653788) (lf 14563860629) (lf 14563860629)) (node (lf 66524816023607) (lf 7969876220142187741192) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038939215151126) (lf 8560226103384309628990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178785))) (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 14966841503) (lf 9150639001836842729524) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 6272613642368306118676) (lf 1613893) (lf 1613893)) (lf 6510338081)) (node (node (lf 95118293082253) (lf 98965375418420) (lf 95118293082253) (lf 95118293082253)) (node (lf 7046897673) (lf 8634031095177303195712) (lf 7046897673) (lf 7046897673)) (node (lf 129207314784459) (lf 855768595756941338) (lf 129207314784459) (lf 129207314784459)) (lf 131407411962059)) (node (node (lf 14161191059) (lf 126452897726560) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 5903588682303826657288) (lf 3557187603) (lf 3557187603)) (node (lf 14027448525) (lf 1071947978161717286) (lf 14027448525) (lf 14027448525)) (lf 991297)) (node (node (lf 85231410240267290920763402) (lf 9150404810258172526636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 6124985642184786214924) (lf 105015911276699) (lf 105015911276699)) (node (lf 999917328870719638) (lf 8560289163674697580624) (lf 999917328870719638) (lf 999917328870719638)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3441003) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 9150503894947532996662) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 909808493555810324) (lf 1630279) (lf 1630279)) (lf 15638225093)) (node (node (lf 385035) (lf 1053942377691824182) (lf 385035) (lf 385035)) (node (lf 6862972516324592599178) (lf 963886874261880904) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104460) (lf 6125057710773940551712) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16040943823)) (node (node (lf 99516339626131) (lf 6715425576528734748700) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387137825643986964) (lf 7969687068957837836296) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134419) (lf 7969885246033140170794) (lf 14430134419) (lf 14430134419)) (lf 3178765)) (node (node (lf 1286173) (lf 9150566939844758159404) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 693631312187310092) (lf 12685058205) (lf 12685058205)) (lf 136903762043093) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499043) (lf 864793389479493690) (lf 99517413499043) (lf 99517413499043)) (node (lf 40136939708425) (lf 6125057705276382412822) (lf 40136939708425) (lf 40136939708425)) (lf 108203214782563847118798918)) (node (node (lf 1695879) (lf 981890281211904064) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 963882476886474828) (lf 12684992677) (lf 12684992677)) (node (lf 990904631520952460) (lf 747687701855387684) (lf 990904631520952460) (lf 990904631520952460)) (lf 974931)) (node (node (lf 10256777044238822162438) (lf 8043618171436002656284) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730989123407855654) (lf 8560036922513145774088) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 1044943972181000248) (lf 119311307415701) (lf 119311307415701)) (lf 3326229)) (node (node (lf 121506572230797) (lf 864790089333997620) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 8560027917512914272268) (lf 12953575583) (lf 12953575583)) (lf 122610245066955) (lf 3342663)))) (node (node (node (node (lf 155655) (lf 3490133) (lf 155655) (lf 155655)) (node (lf 4228112407) (lf 9150539922645040398388) (lf 4228112407) (lf 4228112407)) (node (lf 6644342851) (lf 5682272796012252938260) (lf 6644342851) (lf 6644342851)) (lf 12913153249393488019486)) (node (node (lf 1155211) (lf 819749699509993516) (lf 1155211) (lf 1155211)) (node (lf 1035927981061849222) (lf 9150639005135377612858) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 7453205266386399789082) (lf 1663051) (lf 1663051)) (lf 7047274569)) (node (node (lf 14027071633) (lf 1117009265149542484) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 9150621006130030886998) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 8560289139485441769508) (lf 14966972615) (lf 14966972615)) (lf 2040040)) (node (node (lf 14563942549) (lf 8634040082585348653084) (lf 14563942549) (lf 14563942549)) (node (lf 8120639541) (lf 7969885227341442498568) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 7969930296323065118788) (lf 119311441748119) (lf 119311441748119)) (lf 3326241))) (node (node (node (lf 1597575) (lf 3162463) (lf 1597575) (lf 1597575)) (node (lf 10625756950164884652048) (lf 7527136373262611120182) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953832472922519257092) (lf 7453205263087864905748) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1859683)) (node (node (lf 112711552835717) (lf 1116991672963498036) (lf 112711552835717) (lf 112711552835717)) (node (lf 1400875) (lf 8634040102376557953088) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 936833390257569818) (lf 129207314768067) (lf 129207314768067)) (lf 130857656139978)) (node (node (lf 12013756563) (lf 136348502524000) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 7010393326728413020168) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 7674728331454972461094) (lf 5839167571) (lf 5839167571)) (lf 3227907)) (node (node (lf 120407194837147) (lf 9150449846254446313516) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221082) (lf 7231790286609372577804) (lf 855787295844221082) (lf 855787295844221082)) (lf 66526426882133) (lf 3424565))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (node (lf 15235063971) (lf 9150539923744552026166) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1071938082557067284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15571108036)) (node (node (lf 647215) (lf 102263641669690) (lf 647215) (lf 647215)) (node (lf 8633913991695749628042) (lf 117654187327560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510062301387) (lf 8560036935707285307424) (lf 121510062301387) (lf 121510062301387)) (lf 1958095)) (node (node (lf 12147990677) (lf 9150395794262824747036) (lf 12147990677) (lf 12147990677)) (node (lf 103915996881045) (lf 8560009900915381501960) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 8560262121186212380714) (lf 1744981) (lf 1744981)) (lf 3326221)) (node (node (lf 18143888187405) (lf 9150620983040286703660) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 7674539165976971395084) (lf 35738356244535) (lf 35738356244535)) (lf 136354006221012) (lf 3350935))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 102261024423994) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745223) (lf 7969741119849947774998) (lf 57730333745223) (lf 57730333745223)) (lf 108203214782563297027211302)) (node (node (lf 7600842271574581133446) (lf 1053947875249963072) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 1053954470105055308) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 8560036937906308562980) (lf 5436465223) (lf 5436465223)) (lf 679987)) (node (node (lf 12282159251) (lf 7527136358968959959068) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 891787497708126216) (lf 105015642841255) (lf 105015642841255)) (node (lf 972894631594852500) (lf 1044946171204288568) (lf 972894631594852500) (lf 972894631594852500)) (lf 3277079)) (node (node (lf 121506840682637) (lf 8043645206227906461748) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325103) (lf 8560036924712169029644) (lf 12819325103) (lf 12819325103)) (lf 999920078253867210) (lf 3195211)))) (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 9150548929844295155764) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 693635710233821204) (lf 14161584323) (lf 14161584323)) (lf 14967070879)) (node (node (lf 1155085) (lf 94567328907308) (lf 1155085) (lf 1155085)) (node (lf 2617548809) (lf 1035933474257174592) (lf 2617548809) (lf 2617548809)) (node (lf 99740291179273090748661770) (lf 6272640667264605274138) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712016103)) (node (node (lf 1812111379) (lf 1035945571368353878) (lf 1812111379) (lf 1812111379)) (node (lf 12953428113) (lf 9150621008329054142554) (lf 12953428113) (lf 12953428113)) (node (lf 53331750412361) (lf 855775192826708006) (lf 53331750412361) (lf 53331750412361)) (lf 1802428)) (node (node (lf 972865490509791368) (lf 1035913683048071196) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1414164371814629418) (lf 8191327221019652587528) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122609976631495) (lf 7969930297422576746566) (lf 122609976631495) (lf 122609976631495)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 10805813393) (lf 8486367065097252634678) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289283) (lf 7674584206371291693076) (lf 117111747289283) (lf 117111747289283)) (lf 1925347)) (node (node (lf 7527046280383705464964) (lf 100064886849590) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816082665643) (lf 1035933474257371200) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058123378647646346) (lf 1071941381091950618) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1071985919098699946)) (node (node (lf 29139004465171) (lf 1117019159478976523) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 666607515399782408) (lf 12282388627) (lf 12282388627)) (node (lf 6107586627) (lf 7969930279830390702118) (lf 6107586627) (lf 6107586627)) (lf 3350935)) (node (node (lf 102815008776339) (lf 9150503889449974857772) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953559227) (lf 7969660049559096819724) (lf 12953559227) (lf 12953559227)) (lf 53332287332425) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3424627) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 981884780768084022) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 8560181044298291658772) (lf 963883583311200390) (lf 963883583311200390)) (lf 1892455)) (node (node (lf 1302673) (lf 102263910301754) (lf 1302673) (lf 1302673)) (node (lf 1351104630041640972) (lf 119853210615880) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793849485) (lf 909815090625576992) (lf 121509793849485) (lf 121509793849485)) (lf 16040943791)) (node (node (lf 14295670933) (lf 8043600157037493141532) (lf 14295670933) (lf 14295670933)) (node (lf 846776247694688404) (lf 7674584199774221926408) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1531270608053633044) (lf 909834881834975288) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260687)) (node (node (lf 1279038238836817932) (lf 7527091336166825705524) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893667069982) (lf 6272613637970259607564) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1558297154224275482) (lf 3227973))) (node (node (node (lf 1368199) (lf 102263909990407) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 9150503897146556252218) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 999881586957025302) (lf 57729796874309) (lf 57729796874309)) (lf 131407277777063)) (node (node (lf 5435957261) (lf 116557292929096) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 963886874932985940) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 882795691481956388) (lf 6375989323) (lf 6375989323)) (lf 1728691)) (node (node (lf 14429905047) (lf 8486367050803601473564) (lf 14429905047) (lf 14429905047)) (node (lf 104465887019158) (lf 999873890375630856) (lf 104465887019158) (lf 104465887019158)) (node (lf 48934106587207) (lf 999917870841004088) (lf 48934106587207) (lf 48934106587207)) (lf 3195163)) (node (node (lf 8117288054694580748428) (lf 9150449850652492824628) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7084410014100092207262) (lf 882782497342423052) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 999919527894007962) (lf 3375437)))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 1106053) (lf 1106053)) (node (lf 12819095707) (lf 1053941275965521972) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 7674539170375017906196) (lf 15235342531) (lf 15235342531)) (lf 53332690018385)) (node (node (lf 81000834017446539126980612) (lf 819754097556504628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046750217) (lf 9150503900445091135552) (lf 7046750217) (lf 7046750217)) (node (lf 120410416455883) (lf 765696602806763546) (lf 120410416455883) (lf 120410416455883)) (lf 1630363545429098570)) (node (node (lf 82814444134824463330082835) (lf 119856096346202) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105564794618000) (lf 1117021358502264928) (lf 105564794618000) (lf 105564794618000)) (node (lf 12396576851988690042896) (lf 936839987327336486) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1818814)) (node (node (lf 118757994430600) (lf 9150638988642703196188) (lf 118757994430600) (lf 118757994430600)) (node (lf 105016045559963) (lf 5534689831825006821388) (lf 105016045559963) (lf 105016045559963)) (node (lf 999917878962176198) (lf 8191291228506517274698) (lf 999917878962176198) (lf 999917878962176198)) (lf 3244331))) (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (node (lf 864779649745649808) (lf 963870381587365942) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747289221) (lf 765693304271880212) (lf 117111747289221) (lf 117111747289221)) (lf 15504007363)) (node (node (lf 139271) (lf 981884783653765174) (lf 139271) (lf 139271)) (node (lf 129205167038635) (lf 9150639008433912496192) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 7674755346455666966554) (lf 44535388921869) (lf 44535388921869)) (lf 13503516619794991923246)) (node (node (lf 10182981059645083369476) (lf 7084324429206577840156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1482805) (lf 6272586614173472079880) (lf 1482805) (lf 1482805)) (node (lf 14295916739) (lf 855777391849963562) (lf 14295916739) (lf 14295916739)) (lf 3211529)) (node (node (lf 8043492070650799079562) (lf 9150539918246993887276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559221) (lf 5682272791614206427148) (lf 12953559221) (lf 12953559221)) (lf 12691792317210438565960) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 3557072931) (lf 1116992771199860790) (lf 3557072931) (lf 3557072931)) (node (lf 8486466157489704943750) (lf 8781695095570539806740) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 57731273252903)) (node (node (lf 1433739) (lf 1116994971498381370) (lf 1433739) (lf 1433739)) (node (lf 11611234445) (lf 136347495694408) (lf 11611234445) (lf 11611234445)) (node (lf 121509793800333) (lf 1044923081459957792) (lf 121509793800333) (lf 121509793800333)) (lf 1958097)) (node (node (lf 7822230220957683957892) (lf 9150404801462079504412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638441930775) (lf 7010510420318724866056) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330785989) (lf 909835981346619448) (lf 121510330785989) (lf 121510330785989)) (lf 3178773)) (node (node (lf 103914654638235) (lf 819754094670823476) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575611) (lf 7453205258689818394636) (lf 12953575611) (lf 12953575611)) (lf 122610379350219) (lf 3211591))) (node (node (node (lf 9740205138888510980100) (lf 819740903416971292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6912598055) (lf 8634040099078023069754) (lf 6912598055) (lf 6912598055)) (node (lf 57729259970569) (lf 7674728322658879438870) (lf 57729259970569) (lf 57729259970569)) (lf 131407143297191)) (node (node (lf 9731940489) (lf 136348770959432) (lf 9731940489) (lf 9731940489)) (node (lf 1433767) (lf 1053958868151566420) (lf 1433767) (lf 1433767)) (node (lf 7449862223) (lf 972867685371543588) (lf 7449862223) (lf 7449862223)) (lf 8121147447)) (node (node (lf 118209782210711) (lf 85768350007324) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558581) (lf 7674701293364533772296) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 1071984262045827128) (lf 48934106488855) (lf 48934106488855)) (lf 3375389)) (node (node (lf 1302559) (lf 1053941275965325364) (lf 1302559) (lf 1302559)) (node (lf 12953575613) (lf 1044912086343680012) (lf 12953575613) (lf 12953575613)) (lf 14832804045) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (node (lf 2080595991) (lf 954862083492184116) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 7969885229540465754124) (lf 1597507) (lf 1597507)) (lf 53332690034775)) (node (node (lf 221195) (lf 1053928083772227612) (lf 221195) (lf 221195)) (node (lf 127005875298467) (lf 1116994970223116346) (lf 127005875298467) (lf 127005875298467)) (node (lf 99135754527527676485877828) (lf 7010483408616565243930) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1908841)) (node (node (lf 1187977) (lf 116557293027412) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 1035945568885276758) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 7969930278730879074340) (lf 13893198023) (lf 13893198023)) (lf 8121032793)) (node (node (lf 10805764233) (lf 954848889352650780) (lf 10805764233) (lf 10805764233)) (node (lf 8120639543) (lf 8191237149027105013768) (lf 8120639543) (lf 8120639543)) (node (lf 103367511405016791359471638) (lf 7674737355146901635140) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211553))) (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 837769592691966006) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 720657307998093332) (lf 46734412161093) (lf 46734412161093)) (lf 53332287299617)) (node (node (lf 112710479126669) (lf 1035926879670681652) (lf 112710479126669) (lf 112710479126669)) (node (lf 1333122668064718884) (lf 9150539929242110165056) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 120410416439491) (lf 882790193923817498) (lf 120410416439491) (lf 120410416439491)) (lf 131407411962027)) (node (node (lf 10403111059) (lf 126450683084811) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 6051162634893771505672) (lf 3959873587) (lf 3959873587)) (node (lf 14027432081) (lf 7305766428382346068006) (lf 14027432081) (lf 14027432081)) (lf 794689)) (node (node (lf 85232590831888008332066826) (lf 837764095133827116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 6272559594774731063308) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 8560289168072744091736) (lf 1777753) (lf 1777753)) (lf 3522861))) (node (node (node (lf 1409392645) (lf 3457387) (lf 1409392645) (lf 1409392645)) (node (lf 11208532131) (lf 7896161326730020814902) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 936830091722686484) (lf 56629748359235) (lf 56629748359235)) (lf 15638225061)) (node (node (lf 385031) (lf 1116992772206690358) (lf 385031) (lf 385031)) (node (lf 8633859947400709554314) (lf 116554675683400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495237412451287052) (lf 8560027928508030550048) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16040943791)) (node (node (lf 117108525670547) (lf 7084360458003596869660) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387139475112755220) (lf 6051252706886319079432) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698569923) (lf 8560181056392919564330) (lf 14698569923) (lf 14698569923)) (lf 3195149)) (node (node (lf 18143888236565) (lf 1035922479141093420) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 7010456379322219577356) (lf 12684992669) (lf 12684992669)) (lf 14564384981) (lf 3162431))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 11611185315) (lf 8486367067296275890234) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852103) (lf 738672806019235862) (lf 48933703852103) (lf 48933703852103)) (lf 108203214782563847118798886)) (node (node (lf 1433759) (lf 105562176749632) (lf 1433759) (lf 1433759)) (node (lf 11611185293) (lf 9150548943038434689100) (lf 11611185293) (lf 11611185293)) (node (lf 990906280989720716) (lf 7010510435711887654948) (lf 990906280989720716) (lf 990906280989720716)) (lf 974899)) (node (node (lf 10256777044239291965446) (lf 837755299040804892) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 93696104730989123407855638) (lf 765686707202113544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 1071965570347876408) (lf 121510330671253) (lf 121510330671253)) (lf 3162391)) (node (node (lf 88521223348365) (lf 7527136372163099492404) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309487) (lf 747674507715854348) (lf 105015911309487) (lf 105015911309487)) (lf 122610245066907) (lf 3408201)))) (node (node (node (node (lf 155659) (lf 3539285) (lf 155659) (lf 155659)) (node (lf 6375596055) (lf 963869282746941492) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 6051225691885624573972) (lf 5033746499) (lf 5033746499)) (lf 14967070935)) (node (node (lf 1269899) (lf 864785695783780396) (lf 1269899) (lf 1269899)) (node (lf 1035927981531652230) (lf 954868679756546112) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 7674566195271317061658) (lf 58829979623499) (lf 58829979623499)) (lf 8121032777)) (node (node (lf 1712273) (lf 981902375571374166) (lf 1712273) (lf 1712273)) (node (lf 12953444525) (lf 9150639020528540401750) (lf 12953444525) (lf 12953444525)) (node (lf 16040714439) (lf 765703199876530214) (lf 16040714439) (lf 16040714439)) (lf 2040024)) (node (node (lf 14563844233) (lf 9150548916650155622428) (lf 14563844233) (lf 14563844233)) (node (lf 8120705081) (lf 8560181037701221892104) (lf 8120705081) (lf 8120705081)) (node (lf 122610110881991) (lf 8560226106682844512324) (lf 122610110881991) (lf 122610110881991)) (lf 3211559))) (node (node (node (lf 1204363) (lf 3211615) (lf 1204363) (lf 1204363)) (node (lf 10625756967207516225552) (lf 7896071254737473241142) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11953868501719538221060) (lf 7674566191972782178324) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 7181492323)) (node (node (lf 112711552966797) (lf 837769595309211702) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831877675) (lf 9150548936441364922432) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 972862187813404698) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 130857656139946)) (node (node (lf 14161240211) (lf 136348770959456) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 8559919828922833928200) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 8560172046994641551398) (lf 6107603027) (lf 6107603027)) (lf 3260675)) (node (node (lf 102814874558611) (lf 954857684640268332) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844155546) (lf 7305577262904345001996) (lf 855787295844155546) (lf 855787295844155546)) (lf 53332287348809) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 11476983971) (lf 963870382258569270) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 7674728321559367811092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15571108004)) (node (node (lf 81605370723245044590002182) (lf 102263910105146) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 1035945568885194824) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 855771894291824672) (lf 114912724082829) (lf 114912724082829)) (lf 1958063)) (node (node (lf 14295474325) (lf 7084369465202851627036) (lf 14295474325) (lf 14295474325)) (node (lf 103366241173668) (lf 6125057697579801018376) (lf 103366241173668) (lf 103366241173668)) (node (lf 48933972254741) (lf 972881979022753848) (lf 48933972254741) (lf 48933972254741)) (lf 3162383)) (node (node (lf 10477894764999764770828) (lf 9150638997438796218412) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 35738356211759) (lf 7969687071156861091852) (lf 35738356211759) (lf 35738356211759)) (lf 1794139) (lf 3547567))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 1053944574500208698) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 8560036930209727168534) (lf 48933166964745) (lf 48933166964745)) (lf 128108608643271)) (node (node (lf 1187857) (lf 1116998269764829248) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 1117004865827766348) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 765702100364902436) (lf 6376005711) (lf 6376005711)) (lf 1666396739890462770)) (node (node (lf 14429642899) (lf 7822284264148849655836) (lf 14429642899) (lf 14429642899)) (node (lf 105015642841239) (lf 909801896486043656) (lf 105015642841239) (lf 105015642841239)) (node (lf 990909030104334484) (lf 1071967769371164728) (lf 990909030104334484) (lf 990909030104334484)) (lf 3293463)) (node (node (lf 103914386137229) (lf 864790090944610356) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325087) (lf 765688906225369100) (lf 12819325087) (lf 12819325087)) (lf 999920078253867162) (lf 3244363)))) (node (node (node (node (lf 548883) (lf 3473751) (lf 548883) (lf 548883)) (node (lf 12819112095) (lf 981883681256456244) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 7010456383720266088468) (lf 15235326147) (lf 15235326147)) (lf 14967038159)) (node (node (lf 42334217805837) (lf 1035922481624170540) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046750245) (lf 1053947873035092032) (lf 7046750245) (lf 7046750245)) (node (lf 99740291233317385855918090) (lf 747682204297248794) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2040041)) (node (node (lf 3422724115) (lf 1117010364392734806) (lf 3422724115) (lf 3422724115)) (node (lf 1581229) (lf 9150639022727563657306) (lf 1581229) (lf 1581229)) (node (lf 53331750395977) (lf 882796790993584166) (lf 53331750395977) (lf 53331750395977)) (lf 16040845503)) (node (node (lf 118757994446996) (lf 1116978477548699676) (lf 118757994446996) (lf 118757994446996)) (node (lf 1414164371814629402) (lf 8560262102494514708488) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609976631447) (lf 8560226107782356140102) (lf 122609976631447) (lf 122609976631447)) (lf 3457321))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 12953329821) (lf 8633941017687197483062) (lf 12953329821) (lf 12953329821)) (node (lf 13758931139) (lf 747678905762365460) (lf 13758931139) (lf 13758931139)) (lf 1859779)) (node (node (lf 7527046286980976582794) (lf 918834388870463542) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129204361732267) (lf 1053947873035288640) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 7969876230037792391194) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1957999)) (node (node (lf 46732801187861) (lf 1117019160754192486) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 8559955857719852957704) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 8191327237512327004198) (lf 6107586579) (lf 6107586579)) (lf 3449251)) (node (node (lf 120407194820755) (lf 7896161321232462676012) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107381) (lf 8191020978444014092300) (lf 12685107381) (lf 12685107381)) (lf 66526963769429) (lf 3408183))) (node (node (node (lf 13221568645) (lf 3506547) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 9150566945342316298294) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 8560226080294565445652) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 57731273482311)) (node (node (lf 1433745) (lf 1035930178205564986) (lf 1433745) (lf 1433745)) (node (lf 164929764360204) (lf 1117012562409111624) (lf 164929764360204) (lf 164929764360204)) (node (lf 121510062301381) (lf 936836688792453152) (lf 121510062301381) (lf 121510062301381)) (lf 16040911055)) (node (node (lf 99516339626117) (lf 819740900531290140) (lf 99516339626117) (lf 99516339626117)) (node (lf 103366241058964) (lf 7969732104954111623176) (lf 103366241058964) (lf 103366241058964)) (node (lf 1531272257522401300) (lf 936856480001851448) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293455)) (node (node (lf 1279039888305586188) (lf 7822239241346715402292) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732412989545260630046) (lf 720652909951582220) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1558297154224209946) (lf 3260741))) (node (node (node (lf 1630343) (lf 112159246352395) (lf 1630343) (lf 1630343)) (node (lf 3154436131) (lf 954865382027067450) (lf 3154436131) (lf 3154436131)) (node (lf 44535120437257) (lf 1044917583901818902) (lf 44535120437257) (lf 44535120437257)) (lf 128108608413863)) (node (node (lf 2214731785) (lf 9060483144) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 9150548947436481200212) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 891802890870915108) (lf 7449731147) (lf 7449731147)) (lf 15168323762)) (node (node (lf 100615985488019) (lf 8633941003393546321948) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617260679318) (lf 1044909887320424456) (lf 100617260679318) (lf 100617260679318)) (node (lf 48934106587159) (lf 1044953867785797688) (lf 48934106587159) (lf 48934106587159)) (lf 3244315)) (node (node (lf 8117414157133615939732) (lf 954862082686779444) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 909804095509299212) (lf 1581121) (lf 1581121)) (lf 14832853205) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 1138821) (lf 1138821)) (node (lf 14966579355) (lf 1116991671688233012) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 7969687075554907602964) (lf 14161633475) (lf 14161633475)) (lf 53332690018337)) (node (node (lf 81000834017453136196747268) (lf 864790093561856052) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3825508361) (lf 7896161332227578953792) (lf 3825508361) (lf 3825508361)) (node (lf 129206509478091) (lf 7674611231267590848538) (lf 129206509478091) (lf 129206509478091)) (lf 1630363545429098538)) (node (node (lf 10134659219) (lf 1035947770391609434) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 9150639029324633423974) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292496) (lf 972868784883171366) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 15973728446)) (node (node (lf 1269787) (lf 810742497369554988) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 5682263784414951669772) (lf 103916399648923) (lf 103916399648923)) (node (lf 999917878962176150) (lf 8560262138778398425162) (lf 999917878962176150) (lf 999917878962176150)) (lf 3375405))) (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 100062001168438) (lf 1335331) (lf 1335331)) (node (lf 13758931077) (lf 855765297222058004) (lf 13758931077) (lf 13758931077)) (lf 15504007331)) (node (node (lf 253969) (lf 100064618610742) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 954875276826345544) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 7969903251635556663322) (lf 42336231399437) (lf 42336231399437)) (lf 1648378493358686254)) (node (node (lf 10537312403) (lf 7822194192156302082076) (lf 10537312403) (lf 10537312403)) (node (lf 31339638464533) (lf 693629113164054536) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 909820588183715882) (lf 14295916691) (lf 14295916691)) (lf 3227913)) (node (node (lf 8043618172539944263818) (lf 963864884700430380) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559213) (lf 6051225687487578062860) (lf 12953559213) (lf 12953559213)) (lf 12691900403601495457864) (lf 3440955))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338083) (lf 9150620988537844842550) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453701) (lf 5903651740395191353366) (lf 44535120453701) (lf 44535120453701)) (lf 61029808365639)) (node (node (lf 1695883) (lf 105562176553024) (lf 1695883) (lf 1695883)) (node (lf 103915460059301) (lf 1117019159478976584) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989769924) (lf 8560226086891635212320) (lf 990906280989769924) (lf 990906280989769924)) (lf 1908945)) (node (node (lf 1237015) (lf 7084387479601361141788) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 7305658325498614562824) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330785941) (lf 936857579513495608) (lf 121510330785941) (lf 121510330785941)) (lf 3195157)) (node (node (lf 86322065875085) (lf 9150404814656219037748) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372703) (lf 7674566187574735667212) (lf 106115691372703) (lf 106115691372703)) (lf 122610379350171) (lf 3227975))) (node (node (node (lf 9731907717) (lf 864776899690758172) (lf 9731907717) (lf 9731907717)) (node (lf 6912663591) (lf 9150548933142830039098) (lf 6912663591) (lf 6912663591)) (node (lf 57730333810761) (lf 6051252716781923729434) (lf 57730333810761) (lf 57730333810761)) (lf 1071984270166999238)) (node (node (lf 10805715085) (lf 112159514951756) (lf 10805715085) (lf 10805715085)) (node (lf 1564847) (lf 1117009263874277460) (lf 1564847) (lf 1564847)) (node (lf 14027448523) (lf 1044925280483213348) (lf 14027448523) (lf 14027448523)) (lf 7986798679)) (node (node (lf 7896026205551422750854) (lf 1116978477548503068) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 8560145008904202862600) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 7674737351848366751806) (lf 47834326425623) (lf 47834326425623)) (lf 3440925)) (node (node (lf 2214846491) (lf 1116991671688036404) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421857) (lf 1071933684510556172) (lf 106115691421857) (lf 106115691421857)) (lf 14832803997) (lf 3260753))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 286725) (lf 286725)) (node (lf 4228112411) (lf 8486457135990288580660) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 8560199054298754662412) (lf 4765294659) (lf 4765294659)) (lf 105784551419033653416149022)) (node (node (lf 352267) (lf 1116978478555529244) (lf 352267) (lf 352267)) (node (lf 819750800901554310) (lf 8634112156672061128762) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99135754527527676485877768) (lf 7231844337501482516506) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 66527500755017)) (node (node (lf 14026940553) (lf 116557561462868) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 1053959967663194198) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 8191327236412815376420) (lf 14966972619) (lf 14966972619)) (lf 8120901689)) (node (node (lf 14563942551) (lf 9150539909450900865052) (lf 14563942551) (lf 14563942551)) (node (lf 4362543157) (lf 8560172030501967134728) (lf 4362543157) (lf 4362543157)) (node (lf 122610110882003) (lf 7969885260326791331908) (lf 122610110882003) (lf 122610110882003)) (lf 3244321))) (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 8633913996089433210934) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412128261) (lf 7010483405318030360596) (lf 46734412128261) (lf 46734412128261)) (lf 6510223393)) (node (node (lf 112711552868493) (lf 1053941277911760948) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920940896786177097736) (lf 963875879816708160) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 129206509461699) (lf 891797393312776218) (lf 129206509461699) (lf 129206509461699)) (lf 131407411765419)) (node (node (lf 12013723795) (lf 126453166162016) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 6124949611188743929864) (lf 12282405043) (lf 12282405043)) (node (lf 114912791199888) (lf 7969849215037097885734) (lf 114912791199888) (lf 114912791199888)) (lf 3162371)) (node (node (lf 85232590957989897410068490) (lf 9150422824656682041388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 666609714423037964) (lf 102816351084699) (lf 102816351084699)) (lf 53332287348821) (lf 3375413))) (node (node (node (lf 2483134469) (lf 3539307) (lf 2483134469) (lf 2483134469)) (node (lf 11476967587) (lf 954863183003811894) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 972858889278521364) (lf 56630687899719) (lf 56630687899719)) (lf 15235326117)) (node (node (lf 385055) (lf 1116992772475125814) (lf 385055) (lf 385055)) (node (lf 8633913991695816810634) (lf 1053958868151468104) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495239061920055308) (lf 747685502832132128) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1958119)) (node (node (lf 117110136283283) (lf 810733701276532764) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995749) (lf 6125039683181291503624) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569875) (lf 7969903260431649685546) (lf 14698569875) (lf 14698569875)) (lf 3244301)) (node (node (lf 18143888236557) (lf 1053936877919010860) (lf 18143888236557) (lf 18143888236557)) (node (lf 7084401006900703232156) (lf 7305604284502109274124) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16711885015) (lf 3277119))) (node (node (node (lf 73735) (lf 3539321) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 9150449853951027707962) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874311) (lf 7010501420816051503126) (lf 57729796874311) (lf 57729796874311)) (lf 108203214755541699262988326)) (node (node (lf 1695903) (lf 105562445185088) (lf 1695903) (lf 1695903)) (node (lf 12684992653) (lf 9150566957436944203852) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 7305658340891777351716) (lf 1695823) (lf 1695823)) (lf 811091)) (node (node (lf 84023517546408279781031942) (lf 9150422815860589019164) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104703966975552176150) (lf 855758700152291336) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 990910679573217476) (lf 936859778536783928) (lf 990910679573217476) (lf 990910679573217476)) (lf 3211543)) (node (node (lf 103914654638229) (lf 7822284277342989189172) (lf 103914654638229) (lf 103914654638229)) (node (lf 105015911309471) (lf 7010510422517748121612) (lf 105015911309471) (lf 105015911309471)) (lf 122610245001371) (lf 3457353)))) (node (node (node (node (lf 286731) (lf 3359063) (lf 286731) (lf 286731)) (node (lf 6375858207) (lf 8486466143189543338036) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 6125012668180596998164) (lf 13356277955) (lf 13356277955)) (lf 122610245099679)) (node (node (lf 1400971) (lf 94567328710700) (lf 1400971) (lf 1400971)) (node (lf 8486322024707295297670) (lf 963875879145504832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 7969714100451206758426) (lf 58829979639883) (lf 58829979639883)) (lf 1908967)) (node (node (lf 1204243) (lf 117656804655190) (lf 1204243) (lf 1204243)) (node (lf 1433773) (lf 1035947767908532314) (lf 1433773) (lf 1433773)) (node (lf 16040845519) (lf 7969759143044550311974) (lf 16040845519) (lf 16040845519)) (lf 16712007896)) (node (node (lf 14563942537) (lf 981870487116922908) (lf 14563942537) (lf 14563942537)) (node (lf 1531963) (lf 7969930263337716285448) (lf 1531963) (lf 1531963)) (node (lf 122610110881943) (lf 8560262135479863541828) (lf 122610110881943) (lf 122610110881943)) (lf 3227943))) (node (node (node (lf 1335435) (lf 3244383) (lf 1335435) (lf 1335435)) (node (lf 10805829789) (lf 8043645207327418089526) (lf 10805829789) (lf 10805829789)) (node (lf 11953868503918561476612) (lf 7969714097152671875092) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 6913024035)) (node (node (lf 6346382602072256233604) (lf 864791193073483830) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 981890278326222912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 999883785980280858) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 130857655943338)) (node (node (lf 7748434236364146507923) (lf 1053968765970890854) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 5682263782215928414216) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 7969885243834116915238) (lf 6107619411) (lf 6107619411)) (lf 3285391)) (node (node (lf 120407060603027) (lf 94564443029548) (lf 120407060603027) (lf 120407060603027)) (node (lf 846779546229620890) (lf 7453151215494289850380) (lf 846779546229620890) (lf 846779546229620890)) (lf 66526963769431) (lf 3506485))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 8486466144289054965814) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 7969876226739257507860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15168209060)) (node (node (lf 1187979) (lf 981886982677020730) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 1053959967663112264) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 882793492458700832) (lf 121509793849541) (lf 121509793849541)) (lf 16040943847)) (node (node (lf 12147925125) (lf 819740898920677404) (lf 12147925125) (lf 12147925125)) (node (lf 103366241173652) (lf 738665109437841416) (lf 103366241173652) (lf 103366241173652)) (node (lf 1531272257522516036) (lf 1044939574134423608) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211535)) (node (node (lf 1279039888305635348) (lf 7084369478396991160372) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576148527) (lf 6051252709085342334988) (lf 34638576148527) (lf 34638576148527)) (lf 52232909840411) (lf 3178821))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 1116994970222919738) (lf 12148056197) (lf 12148056197)) (node (lf 57729259986953) (lf 936831191234314262) (lf 57729259986953) (lf 57729259986953)) (lf 128108608643239)) (node (node (lf 1140957193) (lf 1116998270033264704) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 9150621000632472748108) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 7453250307880231714852) (lf 7449747535) (lf 7449747535)) (lf 1859795)) (node (node (lf 12282224791) (lf 7896071240443822080028) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 936823494652919816) (lf 105015642742935) (lf 105015642742935)) (node (lf 990910679573102740) (lf 972891874627551288) (lf 990910679573102740) (lf 990910679573102740)) (lf 3326231)) (node (node (lf 121506572181645) (lf 8486367063997741006900) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292335) (lf 7453250294686092181516) (lf 12819292335) (lf 12819292335)) (lf 999920078253801626) (lf 3293515)))) (node (node (node (node (lf 548899) (lf 3490135) (lf 548899) (lf 548899)) (node (lf 14966595743) (lf 9150566944242804670516) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 7305604288900155785236) (lf 13624729795) (lf 13624729795)) (lf 14967038111)) (node (node (lf 80999653353768227677749252) (lf 1116987274648551468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3825524745) (lf 1116998268757803072) (lf 3825524745) (lf 3825524745)) (node (lf 99740291233317385788735498) (lf 7969741122048971030554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1925227)) (node (node (lf 5570207763) (lf 1117010364661170262) (lf 5570207763) (lf 5570207763)) (node (lf 1417361) (lf 1053968763756265568) (lf 1417361) (lf 1417361)) (node (lf 53331750363153) (lf 891803990382542886) (lf 53331750363153) (lf 53331750363153)) (lf 1949918)) (node (node (lf 118757323341960) (lf 8634112140179386712092) (lf 118757323341960) (lf 118757323341960)) (node (lf 1414162721943142426) (lf 8781623031379431981064) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 118211661586583) (lf 8191327255104513048646) (lf 118211661586583) (lf 118211661586583)) (lf 3162411))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 106113677893777) (lf 9150449851752004452406) (lf 106113677893777) (lf 106113677893777)) (node (lf 14295802051) (lf 7674593213570546450452) (lf 14295802051) (lf 14295802051)) (lf 1859747)) (node (node (lf 7527046286980775231620) (lf 954863185621057590) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102815948431523) (lf 1116998268757999680) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 7453376403172240179226) (lf 1679437) (lf 1679437)) (lf 61030076833839)) (node (node (lf 10182836931262867980292) (lf 1117021359509012586) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824083) (lf 675614714654539784) (lf 12550824083) (lf 12550824083)) (node (lf 14430150867) (lf 8560262118987189125158) (lf 14430150867) (lf 14430150867)) (lf 3514795)) (node (node (lf 120409073868947) (lf 954857685445673004) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 8559955859918876213260) (lf 12685107373) (lf 12685107373)) (lf 66526426865737) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3539315) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 1035927976699232310) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575395639430) (lf 8191327227616722354196) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 61029942616135)) (node (node (lf 1695889) (lf 1053944576715079738) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 126450683084872) (lf 11611234469) (lf 11611234469)) (node (lf 114912724033677) (lf 972865486348288032) (lf 114912724033677) (lf 114912724033677)) (lf 16040927441)) (node (node (lf 117108525670533) (lf 8486322014807327686684) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 8560027915313891016712) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 999906875724562488) (lf 119311307530437) (lf 119311307530437)) (lf 3326223)) (node (node (lf 88521223397525) (lf 7896026217641687826484) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405495) (lf 7010483400919983849484) (lf 106115691405495) (lf 106115691405495)) (lf 1558295504352788506) (lf 3342661))) (node (node (node (lf 1122313) (lf 136348770959367) (lf 1122313) (lf 1122313)) (node (lf 3691307043) (lf 9150539925943575281722) (lf 3691307043) (lf 3691307043)) (node (lf 57730333745221) (lf 7969849206241004863510) (lf 57730333745221) (lf 57730333745221)) (lf 131407143526599)) (node (node (lf 5435957257) (lf 9328918600) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 9150566961834990714964) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 909817289648832548) (lf 6375989319) (lf 6375989319)) (lf 8121147495)) (node (node (lf 118208171532435) (lf 9150449837458353291292) (lf 118208171532435) (lf 118208171532435)) (node (lf 104465886920854) (lf 1071931485487300616) (lf 104465886920854) (lf 104465886920854)) (node (lf 52232775721031) (lf 1071975465952673848) (lf 52232775721031) (lf 52232775721031)) (lf 3277083)) (node (node (lf 8117414157133615939724) (lf 963869282075738164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356228129) (lf 936825693676175372) (lf 35738356228129) (lf 35738356228129)) (lf 14832853197) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 12819095703) (lf 8634112153373526245428) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 6051252713483388846100) (lf 15235375299) (lf 15235375299)) (lf 6510338129)) (node (node (lf 95117487743109) (lf 864790093830291508) (lf 95117487743109) (lf 95117487743109)) (node (lf 7046897701) (lf 954868680561950784) (lf 7046897701) (lf 7046897701)) (node (lf 120410282221763) (lf 7969759136447480545306) (lf 120410282221763) (lf 120410282221763)) (lf 1630363545428901930)) (node (node (lf 10403094675) (lf 1117012563415990362) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 5460866824533992112136) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502259728) (lf 999890383050047526) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 15973728446)) (node (node (lf 50029859676187) (lf 9150395803058917769260) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399583387) (lf 5903624713299868942348) (lf 103916399583387) (lf 103916399583387)) (node (lf 972895731106496662) (lf 8191327260602071187536) (lf 972895731106496662) (lf 972895731106496662)) (lf 3391789))) (node (node (node (lf 1409359877) (lf 3359083) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 1116992771199664182) (lf 2617548835) (lf 2617548835)) (node (lf 14295801989) (lf 882786895388934164) (lf 14295801989) (lf 14295801989)) (lf 15772442819)) (node (node (lf 385041) (lf 100064887046198) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 112156629106760) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388872717) (lf 7969930273233320935450) (lf 44535388872717) (lf 44535388872717)) (lf 16040943847)) (node (node (lf 12147925139) (lf 774704904257503260) (lf 12147925139) (lf 12147925139)) (node (lf 1387139475112869924) (lf 7010456377123196321800) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698602707) (lf 972870983906426922) (lf 14698602707) (lf 14698602707)) (lf 3260681)) (node (node (lf 8043618171440365453450) (lf 9150548925446248644652) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 6125012663782550487052) (lf 12953559197) (lf 12953559197)) (lf 12691900407449987498056) (lf 3473723))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 3557138469) (lf 9150639002936354357302) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964805) (lf 6272586621870053474326) (lf 48933166964805) (lf 48933166964805)) (lf 61029808365607)) (node (node (lf 1302663) (lf 918839886428602432) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 1117021358502264904) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 8560262115688654241824) (lf 936861435992506508) (lf 936861435992506508)) (lf 15973810384)) (node (node (lf 10256632915856606773254) (lf 7527109337371195686940) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 7969741112153366380552) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 972886377069330488) (lf 117112149942421) (lf 117112149942421)) (lf 3227925)) (node (node (lf 103914386186389) (lf 837768493180338228) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575607) (lf 7969714092754625363980) (lf 12953575607) (lf 12953575607)) (lf 121510733439179) (lf 3260743))) (node (node (node (lf 79174032212100) (lf 85771235688476) (lf 79174032212100) (lf 79174032212100)) (node (lf 30239724199971) (lf 981886979791339578) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852041) (lf 6125039693076896153626) (lf 48933703852041) (lf 48933703852041)) (lf 1071984270166999206)) (node (node (lf 1187981) (lf 1117004866834595916) (lf 1187981) (lf 1187981)) (node (lf 1958063) (lf 9150621005030519259220) (lf 1958063) (lf 1958063)) (node (lf 14027448519) (lf 1071946878650089508) (lf 14027448519) (lf 14027448519)) (lf 7986798647)) (node (node (lf 10805764245) (lf 918820092333621276) (lf 10805764245) (lf 10805764245)) (node (lf 66524279136309) (lf 7305793433487435923464) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232641372183) (lf 8560181067388035842110) (lf 52232641372183) (lf 52232641372183)) (lf 3490077)) (node (node (lf 2214846487) (lf 918833286473154612) (lf 2214846487) (lf 2214846487)) (node (lf 12953575585) (lf 8560145011103226118156) (lf 12953575585) (lf 12953575585)) (lf 14832738461) (lf 3293521))))))
set_option maxRecDepth 524288 in
private def p33747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc145428980e60a22146c07305190b2e04782ca8587023c16142c5811e0b12163c08f058d36fe0478dbe8593023c164445580ea11520bec07102f902c604580b0815f022c05740b5811602d26dbc08d1b6d06ee04681ba837302340dc41bf811a06fa22bc07508ad116603a845888a701d42294df3882e37ca783c0531bb93c160838e8a9b6301cc6d84f03810a044c0e281a2985718fc01c47a38f5a07ce42687a283e307cc38881f097b72f6c0e381c5175d2f6e5ed81c918553c0602780fb1bb5116e03a845a9dff1b0438e47c990661f223f8c7cb0fe11dc6434877082bf04440af4efd811a08747774efb823e00e277cc16b025d3bde0b8859e9b83023c6e04753809e01fa066c75301993bd60828ef38052008403f4ef1821a13fc0754eef821a3bb628080ea9dd73a5404d476190921d82774c0871d393b9e3ec87389dab019c0448e911da93b362068ecc9dcb043477147eb90d61faa771c08f05f203aa258c09109613b8618b80ea9dbf019c76f4e6f819a39bc0b04edf80f6002422444b5812212d276ec07305f603aa76dc4750a313b66103808502320d8474e4ed7807a026a76ac4e900ce1034234844a9da71fdc28d47578eae0332768c06702c13b3e0b783729d9b1a6424b4ecb8e7a1fea3a6c74d0199214643688510dd93b26033804308f601ea763c6210a3d1f1e42487c69cf700640668e7b0e511f4e42c87d28fc71f2c3f14e5b9cb63a9a74ace9501993b1612382708e9f1d3c0664e7d8722033473e81a29d870bfc36f4ec1807e019c07a81c500f61d7409b4ebf81fe0c6a75ec06701de025c03d8ebb8e7a1d1a75cc52f0c0a174a3ddc86d0f753ade40087cb0e953ad607f82e506353a6604580ff05ca3a62399c73310013ace17d82869d631eb43cac84d0f293abe0bf84028e6f1cdc405482390da208a42fc86110bd3ab60bf83728eab1d54066480590da2012755c32106813aa619083949d4f0c8419f475d8eba21ac39d4ea58a0603aa749c0fb1d253a6e0d083211d351e5e43487969d47090c33082808f1f21643c74ea18f0e1cf642c873c9d3f07141144e9d80d2033473781669d370cfc72483948f7321bc3dc474590d61d1274cc059015d1e6643587989d2f07f40e380cd01323a563a688690e853a4e045804f015d3a463f18733819a1ccc3ab47518ea203323eec8590fb93a3e206857f089d3a36034872e9d17014c6ed4e89841a3a1e034815e9d0b0244741c4fd01d53a0673780cc8e5f1cbc066476990b21da2737c76910b21d42397c72f0ea51d9643487648eef033473787388ed721243bb472f8e5e1dac0af4e7f840a057a3b9c86b0ee51f6643487d89cfb1dcc73dc86b0e9d39e63c1822a837b02340de4e7781a60c6a3c8c76b10921e4273ac76510d21ce2739c7851ce321ac3ae4df1811e39c23c9c0911be11cc63988792908321b44204e7186060b1a0e0c08d024a0702737c8690e9939b60398307048a0a1a735c0231cd300dc1384dd180aa3742733c08d0381399636387189cc705cc19883729c9339243dc45c38b861c32127c24f04a21bd211bc3bf0bfe08da39bc73710c939860b983749cbf02942724e5d8342073a72dc85d0f5321b43d44e59821608ea72bc6fd088e160272ac327069d394e6fa80389ca30ee40a58e4e8f6721bc3d94e4f86520d3a726c5370b8a392e2fe814d0ad1392643787a69c8f0ca4722c153069d390e29685509c8317dc3894e3f863e214e13e83629043214c376477d8efa201e43088068ef72084437877a9c7b174c1ca8e3b905220e43e04e39900638de43788209c6b042418d4cb7891a068465b47358b02123440985d10e6a2092719c5d31c631bb4412886110a538be2c08803101f21bc4074e2d87560eb419a82c49c571df43d5c8610f5538a618c831101d5389e12a8305058908de11b80a503ed38961df87129c470c0c1614e2186020b1270fc5fb0872137229ac52d0a6a10a400c87cf10d21c9a70ec5f70946137270dc5a91c3314ac2a74e17803e00d42204e1587560ebc709c08f048e0c0c16242dd848e0b741614e1187b60eaa707c5990b2604ba6ebc4171bad38360488505082e12d2705ce0b171e119c5c54e0b9c062e442358b889c130edc1d74e078a1608842cc86188f8b21a43e24e05877a1c4a701c47d08ca2e32700c59f1bc900060048005000213ac232857b089205846ffc7df1bfb21243b54dfb88aa19b633686f49bf30ed4194834c9bef037407180389beb092412586f49be701d428284529be3141c25a4def8dbe0bfc6f6c50f01d537ae09185489bd31bbc2ce4de78a02379610b86189bb3002400084670892376428d482b90d220aa6f1c0d101be08ea6f0c9ab076e299a6efc0e504753776037810500fd376e037807e9bb31f6443487f684c704fc13180389baf024428284ac9b9f02442088dce9bab13fc6e9c075081e11526e8c06f020e01fa6e7c4c909fa12b26e6c4ff08a5372e1378267007137262ca85870329371e2ff8dc5878a1c4a6e1c5ff0e25370618282c69b7f09341614dbd891a1a7a6ddc6f30432086c1b94db9891a175a6dbc12d037536d629d853d007136ce19283cb072536c61268301051d36be3028dad8a5e17426d5cdab0b5e16c45484dab951e16e45534a3b9b5228ec2dc8a4c9b5316bc2d88a3c9b4f2ab455b85ad152d) (ReplayFast.packedGroup 6 0xa227f4cfe9078a02c2823c4f5081a198422750458cc21132821c1191cdd410625784b5207f17dc7f8503d811213cc3a6503b81fe0b6c0595039821240de10a80eaa06b0424819c21701d540c66228475187d40be2868458a05b0be416b902b848e0b0a814cbfb008a31227dcc53f1f71409e40388429f0f3e1c22450258a1a1c5a20dc58d08361c5c33b8454a04700f4810c4bb0131407e2e78490a03b19ec147501b840a04640d1501985fa0fca80bc0f709d239ba785c04d1e154056047830301d51d7623c854d0eba01ea809c12b074618347335011822204645ce475d8eba04e2807c12b1ccd39be0348e6ea01b018401c500b8c761bd2804c4f90cae112a803c0e901ae3bce7798288a00b0864092817ca0071634800c50b08b13fae2828fea9d0307fc74081649fff0c9c1e1834e9ffb086c1d2830307e53fee1d28e229ff303fc0594ff787ae0cbc1d44c6b9a3a0d6c6354ff58a56169c2a84ff382960d3a7f8c53f0bd93fbe08f81b89fdb14e42b34feb882e11527f4c10101653f9e02d84d11fcb10442204fe38d2a3eaa7f0c6f10c9d3f7e34a864a9fbb17d429c85689fb70ca41d74fd98a7215b27ebc26b06a53f560b985a29fa714dc2b54fd18dde19343258061082611027e7c5370ad13f361dd87129f970c9c1a84fc987760d3a7e3c4390c9d3f167248eaa9f8705cc1b94fc1857638227dfc6330d553ef62fb84a30bd53eee0b985c50b393ee60d885ec9f6f18dc01c4fb58c6e18d401c4fb38a7217aa770c30f1dc13ec61db871292671b340754925926624927d7c39b0e253eb615d86ac9f5718cc3264fa985760ea27d3c7f5104d3e96190839692671c844998fa38d2a1c2a7d0c24705893e7e29685d69f3b022427a874c9f37022c07e80ea9f33007c13842378bfe08dc1df80eb011607da7cbc71109b93e562fb85f09e57103c229422984523cac04b4f9380b602c27c8c21702163bb27c7c0690afe215c6ff81669f1b1d943a14f8b8c721aaa7c4c04308c6112c7c3cee700f53e1602780b09f0714fc2f54f81843204940dc4f7f8bca36da7bec12b065206e27bdc1051ef301546ed4f7784160d847434f7582fa163c0cd4f21881e16647904f73837206f409685ea9ee300f40e38098985719046154f6f8bfa1c4a7b6c41b08321bd273ec08705de39f27b5c3c306993da626c81eb016120c6418860a9ecf3a8c2204f6588021c4a7b1c4ff08a93d8636587169ebf0bf418d4f5d85fa04241ff831a9eb718141154f59864e0d327abc50b08b53d5620785911b993d4e038821f01d53d4601e8475097e01ec75dcebb01313d3e36887169e9b00746ed4f4b8c66192a7a4c0511bb53d1e1c883d09e8b0bc43a84f4381d2149a7a0c22307e53cfe1c8820703453a5e1ff8e969e7b0b9c3894f3b85fa088c7774f39844637b279bc6250a313cd620384489e671b0c0754f31823a05f2797c06108813cb611580991e571d143c24ded861637b2794c6330d613c9e04b81371e4b1d7c3a34f23881e1634790c50b08a53c7e3b881a49d831cf43af87691d8201ea78ec4bf01313c6e39282289e3318941154f1782c21e441404f1582c200666fe80189e27135c788c4ff0a4d3c3e20784409e1b15fc0b34e798e9a39e2769c74d1da53c2e2a681389e13142c6e94ef1881e116a775c5fb0e253b6e2868dd29db30d3c1384ed78e5a1e9a76ac3f306161c5a125c27104961ac2768c1e9015d3b36057815b016e040470f4817902e1d62763c10109ae02ca760c1390b52058275ec1e903d61c4a751c41508261bd274bc21504753a3e3d987a69c17042c2934e038a5a10942a74dfb81063baa29ac0f11d2d14ce29985349bb301d46fd4da789e23b52437c4eb1bb1098e0a7826290db03dc76d486b89da3b1a434c0891d9921861798ed890b301b4751485789e63a3a42ac1131d81213e0418ebc909b1a14705484b9b56369a0afc1ff02bd1d4e037875280ff01d403f484980ea3bc2422c1ff1da120ee0418ed6907311fc701407b80ce01ea0d1c0850345026e041809a813b020c04e42af810e0aba0d2c0850349069e04281a6889701b422540978106025a249c089092511260368448889f01b4227444d80da1132140c06b0501059e034816682c301a40b0416380d2058a0b2c06902c912460448490892b022424a409981060262158c0870561125e044849690432184410481d90c220ea409c86110251ede43087b68f3f21b43cf472b90b21caa3f4c85910391d7e42c875e8e9b21a43a6472790d21c9a3e6c8690fd11f0e3e687c28f631f343d847a58f9a1e923c0c7cd0f01046e41c811a906f20e441b4829907220a240bc839102d202e41c880a8eff20e43bf483f909a211241ec84d10791fd642687f48fcf21343f3472d90de1cb241ac86f107d1f2e3e5883490031f2c40047d78f961f5a419c833109520c64248830903f212440f478990921e22394c86b0e511f4643587d08ddb215c376475990aa1bb2396c84f0dd9046e3ac811a80331cb400c472b8e560062394c72900311c9e39380189cff04640348e7e9e0707f47814eb380e63aca727c3b51c9d391e1da8e469c4f023c7134e21811e3882711c08f1c450b7604782dc9b9b01d46e644ad812212b205bc08b016d02ce04580b2850f01cc14344af812212ba259c09109650a3e039828e8517)) (q (ReplayFast.packedGroup 6 0x5f40d08bd7124121ce045808d119e328c0bf887290df067c01680d902fa333469e4427833e415401680d902fa109c666886e90f7022c0468c7f181e072c5df486f918e0f2c4774427879200b406c817d1136415406c802d02fa067c4378427049621ec0d083c90e1a231c06d802f1cca0a3c447893491830ab41cb869d117720fc3df488f811e023418a888f04fa324a447c899055a222e5e2893890f73334444486f805a03645eb817c884f3334490419f90de4154125819f084e41a41e4887b124e0f2406c802d02fa023c0468bd70e3239945e286d9111e222c46088c311761a2415681a11941223e01780db01b200b40be83c91cca0a3c5eb808f111e0e440d08c851239223e01780db079239941478bc5111e24bc046868904fa3262447c02f01b60364016817d07923994147871b0b1e023c0468ca9111e0ab464983591935223e44985b9111d22d6045808f011a2f0464081cb182121ee82a84270e422fc2437c0db005e067c1438315059a0364016817d20aa092c2139069079215c40678bd70e361c645e2887b047616642c786db0db2068443788c3079623aa437cbf1193e022c046848f091a22d42fd8d3b192e323c65c8bcd197e330403582f3040203c44378dfa916b237c1e588b4993f02440468cbd1916189465d44278496109c8344c858d12309e13e8d10884f109c82a802d01b205f43908bd7011e02345e28315117e246c449892903423056156838519352fe61568c9e97af02440468c46978b02440478f28924f1c4475748cf8116023446748e18e4224a2458c7211125109e458824b20ca036406d83f304964154016817d012202342138c4710f522e6045808d1103220445c44278df60c940ae81a1072a1ef43db880706ca0e0c69f808b011a2f1406c80cf0476239c64281cb182a060c0a98cb311c1067e06c802d02fa067c21380db07e6226e2c7871a884f092c8349055005a03640cf8183084e05f40c385c50b1e226c1e4871703421b04363905f064a1bec1ca87bd0e42241c49489270a5a18b4410489b8342418c20183bb070a0e2c44d4427805a03640be9059084d067e06c802d02fa41640cf842691033a4461381c917ad21ee39188e28f6b1eec3da419f81b200b40be819f1f9e092c82a888117f20364067823b10f52fe682e8ca920c922e68288c8491030364016817d033e3f3c125905501160234440818520d206846a388b917f22d0c06d802f011a0a5c1438c969a8f00b406c817d1f9e41a43908907195216dc47b4ca9811602341c28bf891030364016817d033e3f3c1259055110221ee43d88b9034232a2440c0d9005a05f47e7815d110132a6045808d19523072440cf9d0792100c1dd905b20ce22041c28d46a0cf06841c29063811602346418bc30396304a82dc08d1106241c45181a1026a0dfc6094f9d8df60c94390888303420e543de87b7070a0d92659c08b011a14b42da85511953323c0e58bcc833f0364125905502ba036c098819f07920fcc654815320b532a6016801d1f9a056a382c80b0aa1067e01680d902fa41640cf84278e42246a0cfd067005a0364125905502fa00740cf887b0342109c83183bb02b6226c29b85670716222c045808d1786025421c88b4884f0ef4458419fa0aa092c83481a101b200b40be905902fe067c82a81810122022c047808d070a109c6418ca91786326c59e8ca3040203c417780670e0a1c84658822d0f063e7436c8cb2a0d31c84441506782fe100c831c0d9005a05f40bf824b20c622c639188b0a0c7418c832c72310f9418e82c819f20c31c8447350598122023429f85f09a8f16d4213424ba0aa00b406c817d20b2092c6a3824b01b241540ae80db011602341e483f3046a07c4098814b20b7416c82fc721117d416e82d87211145416e37d832506fe0d0474783649a8f351c6c0c3bf046a100a6a3c0911c9a023c046905f0786052c1a787130de217fc2fc86b10e46416c46f88e311d612346a38d81072232f245cc8b90b6a22fa82fcd3f084e393482ec72320b723842da88e69a7f34fc4588389113534fe1c1837f113d34ee5f885b511c20f2c45c4bf191ce0f2c45f4427811e02346568d3f07223532125c0d920b2415406d8427078a0efc1e183f30122022c00e808f0e1a231c477889911560f2c1bd8d3b17e20ab41678939049633c2213d05920aa109c11a870d1a7b23bc392892c884f00b406c905902fa39340e1808b011a07c40fb8131029606042ff85f90e1a240449088c7121622ac1be852d0122022c0478eab0f5e202c2a98425084e3ca449c848d17ea2db469e82ad109d4166045808d0306061c0f85057839607145e5505581b200b40be8ccd20a7236c39088d2a0a330540e58bc49d2307140e38ba897bf07245ef4ccd8b8e1c32623c53f0c1a17ca61ec0d9019e08ea467cca317e2072461e419f81160e0c62388730796067c467487397e2071c666419f8706311c0cf88730ae202440458081079a234c1138bd519a607242e78c2519b206040c185991692335c66880ef0b7210342788e910891311e0468c831946089c1e588d297f3311c65681c917f13ab6180824d0511100608482451d660bec18d827107fe10041938ead069d413e17d9048a09b016c05946e18dc21b9c2c0504b82e614dc2b38f098b3a3c242cf425384a6095437a5049848a) (ReplayFast.packedGroup 6 0x2e5a598c06f00e62d7c5918715172e2cbe390893096471b6438c41e988d2119403781e916e12c865908b31163e071c5974b2196422c8c0e48b389643072c0e28b2083d3117423485130a2a145c06f80d100e601c40378065004e006c5ac8b3716d2158c2b08b3310ea07a483d8bed0e260ef41df80af03722ca459e8045039202641028e9483d3145428b806f00e22cdc59981110a9606446f181c303d22ca40228f2581323c9409c41e983d21c4a43ac06f0106022443a8b2909a22db283dc2f50db22dda83cd06f16d541de03a806f16d6119c5ba5075808601ec839c42b0fa21cea838c6cf0d0541be23484751aa141b62fb8fcca0d701d40378b9308d2365a7c4c4071f113b5e76b833e972f01d40378b970cc22e2a834c07500e214dc2cf50678fa210a2832c0e301a239042935063876a1c4a82fc3c31b8541762fc8712a0b70d947555059862a09c282ac26b20a33f841a64ff780e601c47f2c32706e93e762318b629dbf01d40398ed98c621a02748c07500de2dac1498cf49cf71bf440b8e569c6701cc03883df06ed37ee39f87df08d23b7a6a3c6ef0de6095a69fc2cb058a0cbc69dc3b7075534ae203845f089133be011802b006200dc6da856a99cb13a425c8491085232fe3e987ec997b37dc22a4cbb8a1a1152659c675209132a62688ca3882212b2650c0d30c1a05f264fc1130392069264ec5e51ccd326e12782868fdf124c35d88330fdd32661dc8dc29927173c0d343d5841e0bdc1ea4c87840a04640b34c858a82320620f86f498f70bb41404c5f8416059a62ec43f00ba193a611c1df1fdd305637a8c138a121a8c20f84ae904f20fc4134835906a1e9a608c3b31fed302e0398289005e03aa5f8c325034238ca3bdc5d303a31dec0e84bed87661c4a5ddc5370de92d060b98b3a86d31b8c3728368967f0f7c38d4b3b8a7e17ac7f585a29253085480a491d8946138a48dc64d0c9601847f248fd8c660ad435648e1865a051c1a948cf80b602da45ccb591a2a118c68b48b19a1a346434c8d22911f022c047826b05d1222e2e4870c90f70c54012c0251f46414a0fbc35b19c9009601280910116023c7d1889903ee092c490861f12022f1449c82ad091a2fbc04a888910ef0efc7b7461f8bf60244045843909c507de0128fa3121621dc447892d113207dc0408091011621ec27085f70bfe248444481a111160c94047808d055a327464d8c5f0c3e0d6c71e487b9216223c44c8091011e23ec2d986dd1e5224e443d88b0916b0f2473248b18122022c00e802f0a9e1544211813109c6192c32887110de23b6243dc2ad064a2024401883f0f7221ec1c9889b87921c6243dc6b5055a21ea447c091011a14a42968f95124121de0128fa303ee020443b488387760d3243dc69d0c5a1b1c49a48779202242c49680dd01b6033c018801d005e23ec2208527050e14542128d2b18f60d746aa440b8836168a11bc40d1cf507de0128fa3118d009639088bf11621c840fb80251106092c11b41f791621c84012802d003a023c0fb8883120e2f1449482ad0e260eec0ad88a3026a0dfc61d41f791621c84012888303ee17dc11bc91b034208dc5e28928846f023c0468c1483ef0e1444188fd012a0244045808f17da0ab479488e0804b037406d80d9004a022c00e802f011a0efc11a81f703e208dc2fc814b11fa228c138840a8eb31d64405854e90e7202c3ac486f891a36ba414c5ff09c1201e6128c13038e2e9a382c7050f5d1ede35a8718833f1edc45c8391033d1f0e18f83408f83307c0e38ba0833f022c046819f11711ede04788b50f6e071c0e48c228f6f22d4045808f174a07145e9440b8122023c390891b178a097c20589288ddb12342e8424b812202342fa824a884f097c205c2ad091a33ba1b4c55106820d963d8880c849714e42f8419f90f60d846058c5d03962eea040c0d920aa092c0cf8427005a05f45eb8ccd1112231c490832503420e543e0882901021b8c37f85d3126a180c0e9c6c70e2d020682a84270496067c06c802d02fa21bc6668889118e0c944398bd7124206841ca87c10efe1efc0f987bd0f6e0574045808d06ca02040e983fb06d22ef416a889906fa09ac45543698262096419e83551155020682a819f01b200b40be886f199a231c192815d084e092c444887317ae24840d083950f7a1edc1b483650f821dfc04081cf06fa0364016817d199a22ac1dd8131069e1bcc06c802d02fa333414b8131011a0ffc59c81891ef6323c2b58c870a9a242a040d055033e0364016817d10de3334463832502ba109c125888917ae24840d083950f7a1edc1b48365011a072c040837d11560a5c597811b87763c1c1aa408181e2092c0cf80d9005a05f4666888903964154463832502ba109c5eb892103420e543de87b706d20d943e08829100e1f0c43b80910102023c0468181111e2cec5a082ed04860df44558153121614b42a986ed0236174c2058049040613cc73d488f8496067c4449055118e0c940ae842701b200b40be8bd7124206841ca87bd0f6e0da414b836490e700b406c817d02ba02346668889118e0c94439888f072a1ef43e087b71052226c0c08927167e416449088cf052e0da2467c6e31187174c301871a91370234463802d01b205f40ae88b9030a2cfc14b83690dc62f5c38d89210c06174a447c02d01b2))) (q (q (ReplayFast.packedGroup 6 0x35ac264852682bf41a4237834b00e634841498cfd00e231d4088803f00ca0224278840d04ea1d9c7bb8d4f04ee336c0af81ff1e4a09e43a8427781c6038406f80d107fe149c11d909b1b8a0c6a13ac07118ea01cc69080e101a201943948e9504ee09d46a0872f05ae07fc105831b19b60ffc6a750a580e2065a851c20d0afe058284bc0d10056006c05884410386425a850c4c91b9e427e7ee8440a13b427423a847b1b2942766c284811b11426e06f80d10bfe08ea84bc54b027142462b08440a10317dc2705047869604c4038806f03213c963b4811102be09dc3954e9183963a4274ac08704861ca2748c0f1013135462fe8fce99571d7c3ba41db81be009c0ed839b037132260e58f2c97b301140788bd898b7192c622c6ef0ad90d2e62d8c45069601d40378b6b170b1b745c24c5b988a0d2c03a806f16d62da422e8b6e989b119c6444c45989a31148404c4d989a11d46228c5a989b31141a580751aa13116234834b00ea425a620c6070f961dba418c8310fbd1cce399851c92330ab46d9490d877206ea1a5c919069601bc03a908116d50d2e48c8c41121a01bc1a58c45166601bc015801b088213245b684b7212210340378071166e01cc5ac84f700ca196c42b87db0fd612442e78b3d1e4a1c4a622c34b09ee2464015801b1882110426b807108de311463a8bfb041a15fc07780731a4201c463a802b003611042648d6b00ca1b6c6bd82f5165e411a622c6dd1231310648c806f189a01d42b18b33188211bc36e8c489233313403a806f1232158c5998c4108d2311248cc06f00e624646558b6f1a3611bc8424cab86962464486806f189a11a4599818b169218840378071166e15fc10684f70e263c9459e811902c231be3b787cb0c15246603a8e911ab92436626834b00ea00ac00d8561088213542fb84cf1d2a31bc4868c411aba356c65385cf031624643108cd098df01bc015801b0ac211042fb8e95099e13545b78b3316da2cf42e7818b123218845a4490d8056006c6268561088217dc74a84cf0bfe1354388834b0c0601d4038802708d211bc6228c6f1ace32ac6b8815b0afe173c324834d121a426637985a2a11b111c697508388d611dc5bf4c4d921e01d4626807500de2dac5b8846b2121313636e908c921f01d44878c4d08da3b7e2348d6e989b357c61dc47f1ab930e661c8d870906362261cc47908f636625cbc46308de11b46c74b3988da11a42378da0921f01d40378b6b16e211945b74905971a117c5c347ef99aa11a4668434b86963e8c49590691672169483e8923088e1a1c37b890f0e12217440287ef08c616942e289048fdf0d2c83e89231f4624ac343806f16ea0d2c7d1892b20fa248c3438b390b4a1bdc384885d100a41a43f7807300de2d643308b770dae2dbc22e8b690ac624162aa8904970b2dd42308b68967341a41a5807500e62ce45c2846d21062e5c4918c391dbd2e1659c834b1f4624ac0378b851dbe248c3438c4d17292e1659c9069069631345c28b97124601d40398c398c861b1c3414b97888e30e25c2c0e301a201bc5c28b830bf611742938b8e96730d2c7d1892b120a16dc0378c3b20d201d45cb884d172a01cc0378b5f0d1e2ce44914b9780e601bc5af90990dae1a3c5cb8922a13301cc0378b5f172a3b7c32d892298770d2c7d1892b120a16dc834807508d2420c846864900e630ea841c46f08c611a46c786dd1b1541a6841906900ea41bc84bd08921271b74845508380ea01bc5b55069a0d23a4603a807300de2dac68b84811ac61924748506980ea01bc8418b6a989b0d2c7d18c4d1255316e03a8d5c989b16c461cd069121d30ce619847f09023662619cd93090636523f7c7ef00ea31023f7c34b00e6424c234846f0fde315461c8edf1246198436d8c5a8fdf424c36e846308d231343f7864918654256384872d10b5424e0378b328e6f1cdc3844b2f8fbe1f746fe8751001a05821a5c34b00ea01bc5978b6a991311845c04b2f99120d2c0378b6f165e424636e8b74965f01bc1a5807316b23e8c32d907d165d423e318864c98971bbc2cf4b8581c6037c03785670a6e14e430c8b9308be2e1229ac0850a69310e3f5878c987730ec1498c3f8dba34ca61dc6dd1a0930de2fd8fce8fdf01cc1498c368697322407180e101a201d40398029069631146208c350a4e118c23784b7187e312426484d50dae310c3898c4b09e2103417a86610fde1a5c34c8c3b05960edc162508da11a120c2368d62a11b357c2378d74a117422c23d84631ac5422e6a8846f1ab142266ae908788c635521a5cc8900e6420c231846f0696346c6aa90859ae2192467cc29319f10d2e237846301c6034429386dd00e6006c0148d211ab20a4c26a8cfd0e260b8c1a58270a10701d46ae908180ea01cc68b829b0dba358a792c0df004e006c0ef8c23076a056a644c07503d201bc5b5906f090201bc03a8b6b1ac601cc68b82930c9233d25ecc1cb1e492f1e5e38c8903922f625e3c1cb038a2f1a83fc4db1e7941f63478edea0d7128c3554b31815a13920f4c46908ce01bc5ba845d08d201bc0f48b688a27103424841e988d2144c28a85171f4601cc038806f0056006c0f484411662172c2b88b5916e62cdc43a907b0c1a3a5459e9043840a410a74ac0df004e06ec64c8e6696631a3c23484651f462cc48354b398db2) (ReplayFast.packedGroup 6 0x1ad438b5139a1f2436289bca0b0e4228122efc0e3076e177a89ad0f9222b445455ac721156944ce4ca872512ed44c654d872515d944be318868f0c9944b62a381b70bd9438e27e84ae982b04d487145df8e361c4c38b83a10bbe3052895c3e90e3544a6197900aa24f105c28284aea24b17e47d840e3a1d2038c38d809107da3d8477051238b562622890c6d70e2d447e06b84b4a23b12d427e84e4a237050477c4efb8122159c2b484111df544662dc85b1160d445e71d8396a1b3434c86c4c81883a320288acabb0e4a2c6a888d11122271c8439189eca223287439289f2a21f288c39189f0a21b0be416540e38056038a885c17f0b4144262a08038845f08bc07540e381c612d2883c8270bad441625a841f0822192a881c5b50b6e2b62880c37321ff086409281baa1fb21743d4880506821bac2a850fb8846193a87cc3db0e35409e8138550a1ef321425a5031a0622cca561c5af0b722b0a7cfc039066e21362a186f49073213441c4e398a5a3e7c71c854e82f3150c0bc85a2a1eb0fb438d5097a12e06627d2cfa51c923a9a879c72515f12a8e57d8725154543c641088430d4143be123864ea1db038401c50eb8e4a1c8c58d50e98bee3ec2873c37b0f8543961bf87c2a1c71ec43e150e1887a437e136864ea1bb208442150db842203aa86ccafd0e462a7a86bc72315212ad63918ab49d0301a474050d58b6616d456f4e2b9c560d120e7c227039d434e39287211549434612683010595433e08f815aa19b16cc2da85a715a1432e108823aa19316cc2da89fc9eeb08847ba4e7d840e39f2766c0571d9941ee07b907a8fdf03c43f74dfb81ee37ea672c40919c9431e07a822aa097171482550ab8446404a7c7c20d1f1d369e07b8da6a10b1bc48554bdf8df22f7a6f6c511210931360458dec987311bc6264b97972e30e2649c209192524762fb891ca08b13e48224f1d81e63c7281cc2fd20713d460798f5090d703e4435486989e221a242cc2f110b1215e0368856909f00f442741b18bf206c274ac4e91d29431610e834a96db03fc5b64e91808a3a42598c5ff166139161dd8e449fe70f0c7f9501d861240727f4c1011fd13ee62fc8fb8a187085c72c4f6981fa3da203fc10500fd20ee077883a9c230ecc70850af865242ba64ec21d193943063378b8485bb0c0c16e488f8782223a7ffc14b1ffd3dfe10e8f7e9c4f1a947134dbf860236fa85fc623045506c60d885eea17b143c18280eaa17719843418924a173091414350b7865e0dc285ac6910e1542ce1ed8718a1630f7c38c50af876a0ea2856c2fb051942ae1d583b1076e389a768c0fd1da142a6122828aa14f1bcc1ba4e759cea01ea84dc329076a0eaa84bcf310335424e08080b498f7090c63d50918a7e18342cd508b8c1a3fc2844c05d02b5323e6b58d7b0d3235025efc5ab0a5616120afc15f17be323a842c46921392ce6318867c909b2ce44264c33875e0b5c70a483996722e4441c8b9496732ce46194c9d825a32726f6c06f01f637b283dc47f0c4a147a7c2c0fb1f0941de29c85eca0d308747f750558dea3a8c823c63d00713c962078dcc9d2b102425c84909c4319c465d4de3849a3882644c12d0bd2399a637c3c120a92f3631f84a10d552e16377824f16e70bec1444b6d85b62d9e02d80ae96cb17fc0fc4b378bf615b2491c1d90161243e0ec81ba90eb14b42a747ef808a3222397c5cd0c310d2e2f381ba85bb0e6416e427f84e2193a13cc6c10e2d08a6078822884eb37fc22741db8a921bd20afc1cb038a2f32068c57f18de428a032d069069601bc0af80d116de117483b8b6900ca012c3248b4e80cb09fc13c806f02be0d2c0388b37022203445b7906909d611745b481db041a15fc13a876720ee01cc5ac80650c922d3c11f8729081a2db42688b2901e641ec737427f80de057c1a58071166e0444068890f16de41a422e8b6904ea1d9c738904720ee00ac00d84410a9615843248f65169e012c09c81c31bc509e613a87671ce2057c037906901a22dbc22e8b69069601c459b81110106000c43a8b29096e425a0f4c4b70881076e0af806f20d203445b7845d16d241dc0398b5900ea01c45b981e903b622f41bb871516ee0dd433086f10d06248a0edc06f16e601c459b807316b201d41b081db16cd09d60af806f20d203445b7845d16d241dc1a58071166e04440398b5900ea3ddc5b390a316e607a40edc71516ee198449186430d050346834806f01a2057c5c240d1869601bc038815f166e04440398b5920d2019413a8b29008a034425b84c909aa2db4278840d04f22d2439787671eee09fc5b38205167a076c389472f810601cc0378b5901c2019401487eb0e523a54249823f16ca1a5c5a782d7058909fe0af806f00ca0d2c0398b5900e22cdc13a8b2901a212dc83484c916da13c42068279169204447bb816116ce15c42bd857f16e22dcc7d18de70b9614e47ca81db20c909e60228083022207fc74880f10e8e1d0c3b4872b0e9a09fc74340d181c60344293427581c6034413b415fa0d2038c068807508d211bc0af80ef04ea422c6b88bfb04ef135c29342758dba057c07a80ef20d211a406880750036243c8448bf70fde09d438982e71da109d6015801b09b642420afd06908de11a403a807302be42248428d1a82bf01d484986dd20d211bc07180d102be)) (q (ReplayFast.packedGroup 6 0x2bae5758abf153229042db83db063e1bec1bf8e6515d21a1c3169094916f3264504916b116e463c39090d31216292c57b8b0115c20f6c18f8e6515fe1bfc31688250a5e469457a4825891a20844129182a31f28248b588b7120e2bf45238ac50e460c7c37d837f153e0f6c7328af90d0e463c42e87091586469638c90f90a1e185c714518f8f52463c19f51a38a5a12342d99199884a14548cc51a1884a145424691998a9e13043fa880894130ee45518a09154206a48cc519f8a5a174a8cec17306f1466e0108037088146661f4832f22561c643658e270c32165437a4fb98c1a3ee28cbc4350c9d273e1c2838d139d23ce4f6838313b522de47988b706fe24228caca5b0b6628fa8c9c31f0df60d8a8c8c6f10c6e27ea8c4d189153d463e12f89b6a1932c442968afc93eb27d44fe8a1d0b66282a4fad18f219216e44fa518f93f216dc50251898b722a328c3ca470b6e28f28b8c38b219b0df48b84e5f9cbe45ba561d189219a2b0c8c3518d9b42337c3108da4a31745ec1d442bd8052095c15e80eaa31346348c59188a31b2bcc57e85b11589462e2d585b71595462656d85a91611461e57a85ad159145fe897907d1bea45fa4fbc5af13ed460e8c185d0a04f1234813518587560eb4047917aa307180c87c5181811a023c1d6517f877245ec01c81ad13f545f606b8618a2f70cd419b8038a02f022480b51798c6e095a8bbc3ad011e38b28bac3db080545ce1e4871aa2e30e1c51b511da23a138a8b7ca5b06f62ada8b6c2f9058945ae1dc8f6e9c5b0f6c71683ad22c70c1438c4a09865e0fa45048378a2ab18642878718a2a303a430c513b8752443e71386f4a1e704e4739822aa1df104425750e5866a18dc37a50dd8d221c3a813c5151b3525660a689589f5f097c19f4e5f86fe0e2451846818d0219fc567c50d08a52aae6fa827095470cbc1f483aa95430cbc1f483a8952b00e419a90548b031604409c8131049292602b80ae948b1e7c42e4a358b5e16e45674a2d870e2aea50fcb110e4a2ac231ec63d0de9284602b80ff015d28266f183a893f70ebc1d583030589038e87c80e292e717ec5f6493d8bfa05342b640e393f625cc07185fb1f6224f2235c47d08ee11ac6c24a078de20ea24fdc9fb01c5280e392899493f717d429c85ed1f5e1c6a4eac6310d1e192a4dcc5f50a72018402e856c936b0cbc37a494992920b121afc32f0761038e1af90f901c5262e2958b0281c724f4071898a932f17fc72f498b86be25ce7b084b092b308d40fc49498c6e43ba49ec27f227a12d2453c0330589221607e80ae903b142436f47058e461c844d445df80423aca1afc5df22aa127c24d85f7225a43e48ad87170d6a0d7c442871322d22a8c89581d3091620744538aa1151a2a7431686ff0e09229e0e9912b103a3fac048837b114e43cc245862d0d36210c3d5825f22a1229e479871303a624f44dc89b5135a111c39189bb0d2a1c6c7db839b2072422474c8bc71852089c4db481d891629245228a390c5a1bf4382c4470d36210c40e8704910b0d7c8aa85f70e2e1ad489581d30916282450389d50c5a1bfc34d8843103a1c4c4fa91691406214e22387058d16198a1afd1550bee1c5c366915b21f244ac0e9912d0936127c04887131fd645a41af88a70e0a262c4428975132e2564380831f06f61c8c4cd86950e363edc1e4825922a21e9c3d988528e0b1c4c8b4912b026a3e8c3828a35152a2aac8728aba8e0b04d43918a5f15be2c3487385a90a561c12453c1d3129227ec50888a7143e111c88786950e363edc1f6839b211203ac07f903922d50d7e2fb871322d21c5c35a915b21f244ac0e9848b06be44ec516896f12e643744a64a2d8e2645a438b86b52256074c09a8fa3145a409c5498aa9157243962d4852b0e0a4392813c31f026a18b437f869b10861eac41090e50a562ab2516ca37146628b4316852b0b56409a89dc5f70e2645a438b86b522b644ac0e9848b227645b434a871b0e1e0e6c2d285ed0a521bbc32584230e4a153c4aa899322c6200a8b6c7231332256c4c690dd8c5a1bfc18f852b21b944ee89581d309163e8c89d435f8bee1c4c8b487170d6a43e489581d3091645b44f789cf13d2278c31686ff0a56111c2d4869b1086204c40e88210b0a0d7c335516d8bee1c4c0e987170d6a43e4245872522221a5438d870f073616942f685290dde192c211854f101220fc34d862d143145ae5e3868b18a545a6845916787361c6a86ed0dd0d35409e813869aa2cb1e9c8b1c62d22c30c7c37f872ca2771c8c89d4fb78ca2193421e8fb691e70194479515f863e0cfa8aec5c70e1d456e1dc8712a2b314fc8abc1730b3945562ef90f9229d454e1be833ea2a30c7c1bd833ea29f09fc8a6d13d095d452e02c80b6a2930c7c1bf833ea28f1a5436f514583fe39ba13fc037004609fa89ec0e901ae0c6a89cc10d063544d61d9832f07ae0eaa13fc41f082209fa892c4410c9d3f7e02c80b08bbf0edc04880e30bbe449438985e1075e1bc47ef8f61095e00ac7704fdf81ce12bc2088fdea24b44e489a912509161c6c89590f90792444489e9143a2664506390872312e144f60e98135227a44ec51b8ab9063e1bfc13e837d227f0d8c74787c2a27704d43928b1914b618b41bd913b0f8544f609a87210e4628c455990e50c5a44ee3d6883f0d36) (q (ReplayFast.packedGroup 6 0x28e651c9194a51f14e429e8e66a51b18dc132864c8d931afc36482caa5170ccc73352898c6e490a0d6c039035a4612943c54108414a16237884e9a1334245ca82931a6d4a0e502887514294a06174830f0595050e137814293c70e341c589e2a4ff0e1c500527d8716279293dd1b7142d49e61389277848a398293ac38b13d549ce193900aa4e30ab41684a8f8d122a4a546ca8d0b5616dc547526f855a483c41ac8350d3949b689e84b090cf1ec44338708a4d7279421289e2a4d310dc29d856ca4cf1afc3565265811a023c1d752458c9e017c9225249812249221d5c223075549169229124953b033c06d831a835f06bc54e526385f20b1a930c53f0de9497e13f84b4a4bb09fc257525b9faa166a92cc2f905fe1ab292bc91b1f7d495617c82c2a4a70ab41c9516f81a645ba901c6330c9a480c928c0610c95493e3448ad69cef039473b4e699cd2110278ec0491e39493612382c8a2ef1bc41249176a497086c7334f9980663e62572cb0315ca2c32924c411007129a65348a6b0b6e29d2534c5b514d1491e2598635248b10443275243804200dc892524184fa2be291fc161001a1d3291ec11102c148ee18182caa41b48344cf52398d320aba8c3c41d095928e68c385b9147148de1c38a2082870f0c0a1523582e63984919c37324630c1c144522f83b207740cd522d8a161152915c57f208548263198fbf0d62091c9045229893e1372913c2ad05a548962308b8aa38b17e48e2522382da064a8e2c547035e4714910c8b70be147162fc91df0bda12bc0d78df6931747144c58af6a43f06ac2f64a39947228f42da8a3e8287372c8ff8142a43b47dc37a414382860d3a613c68b184d486e01f807aa43304448a25217881e47fa90aca13145b0e1c5564a23945a288a909c38d071627a24f3c38b071a279a908c25f054929a62dc8a68a41f097c753520d93c20ab4511520b88ce12045b552098d621b1416152078c9a1bc431a863706a648160a18038935b26bc2da89aca40718cc3588ec50c9948060f08712a3ff0cac1968038a3ef0cc48fb4ec780b63b1a8fec9b1139216cc4dd51fb844206622c5c58b0de947e629f91dea3ef0ccc01c4da78a02149a6b7c309051135a668e8cfb05262dc2656cd6f1ad234746a68d5f16e235dc65682f50cc2081c6d351d991c20d4c1958038a3af47648eb51f58a860ccc37a51f38bfa36d401c81450ad1455e0b991570b42150422a51e5a3ca2a92056c0ad105147c60b98376a3df052c1aa51ed8de60dc27eacfd50b9546568ca8a4aa3d7462454b8aa50b662ada8c4d1890b6e16d454851e9950236cc52a51e786721bd28f2c3871415478e09081230de908be119822ea3c32e544278c08a3bf17e42f551dd86420c7c51251db824e167a8ecc38707162ada8ebca1d071a27b2866c51521992a762a385ec939f273c54e51d58c660aec8e9c6c10d59433621285b31b152a7686689dd070227ca4e7c38b139d0c3618680ea854f09f41534a8d951a16c454e51d199da33fc34c8cf6a39f103c22b4ae5891a2b928e6c06511f1472e1f48e6483530ee41f681a9075547261f591c78d9a1c628e2c52d0a5e2bd246ec06511b9470e1f59163075136e62fe8568904f209c6dc50478e42288a2eac69b104e175231dc6f50c76411a8e0c63d007146fe301871ca37b10cc2b651bb90021e2a8dccab106f629528dbc387156146d675b8518a3671f343a151b18e4a26aa76bc31f06fe3b5a869d0d30f4d3e9e2e4870e89833e9c26051af8a0218628d6c50b0e2d46ae13e8664a3531c64287871aa34f184424d85eea34b141c30c51a18a12320425a5199904e1a6a8c8c0370a91463e7b6845aa3071c8c54c517f8c2a1c5a262ce511f4613128bbc64b00c209c23acc52b0eb145ce0a58352a2df039c293516d8c321c7244dc6b51135456e28384b0a2a7150437a51379ce21f6a869ce370ba542560aa826f06a538e618f825f22a538b63019172898b28242624aeb87b645da504c5f922b522de28384ae904b109470d47f3848e45b2262cc9922d613144fa9137222220943908a010fe627f2412c9ff13f2285450d84250a5a123484a47f3942e288c29691a0898b282464c88b7098a1c843f98ad514aa2c5448f8a1f15ce24842d98425063e0f6c7328b130dfe18b43ac852b234a2c0a3f9c7250e4245ac1dc87f315d6209456185b311f223ec54b8e2d21f206a471c4825863e14b4392872115da12348cc8a9707b6399456e86ff0c5a2092576d0d322292bae2968a5f147e46548d047f38e42434c89844c5916e3264504916b15d624b452d8aed15b643245888b1b084a123486984c50dfe2c6431887f2a1a70f6c6c044c594b60c7c58d89c915da24b48b5916f098a18ac3168b190fe7275489786c70d1e018433e8fd1081e45fa262c72d10421e9c3f98843067e131416786a095d71c8c5758ad314a6270455785b7063e1bec1bf83db1cca2c3c3438b178e1221743d48fae95d71c8c8b5852d15d6434c18f86fb06fe2c5c56185b711ee23d454890f90c2e38e630a8e28962f14b43918b17091a38e42118425152220944ea862d15ad38e61dc88751c722034405819d0f6221948c8833f0e120964342864c962f445456c83db084a399443a8b1710161a1c4328708a1a714b48c38a59147a28c42468425212b153c4018e372305) (ReplayFast.packedGroup 6 0x3a3260fc3b324c9303659c8031003a00bc0168cbc898f02542634bcf8d0a11bc84e47c18f823032459cbcf18fa072460f487f916623340cf887e846f13c411b47a3a41e1e8c9384b398d0a1c2c59c89350d1623ea5e8c1c917a12ce634286c716714ef61388c178de219325e3cbc7182d4eee06d80d9004a0fca7a6c0cf1e994ee6047808d276f0fa41af53b5838e08aa9d9c87b2763023c04683b307594ebe1c388ee9fb7023c04683b51fb54eb629f85f2a7570b648e953a99fd63d8c27053a7806e00d419c53a5828205b42e28196988b17ec21c8c451f8d4c7e01a85451f2a4c7c2f550df887e437a9d1c2bb076e4e86174939f81fe02c21a0c63704ca3f1a191c60d0e2d04ce191813306814e7675690c10d594e6e3908a30a7333c040c853978e4a296a9cac2db1d254e4e39089daa72304441068160945b0e2c516538f870a284a9c6c38b070a276a9c3d38716114e2e2f38de4a71304440b153878e4a2ab29c2c0f500f54e0e3ec88189dcf3b9c97453818e8a3a429bfc81f26fb16ec39085bca6f71f643e7537989ae3e4a9bbc20b24794dd607b8f86951b1c8c54653738c2a3d829b8c72323d54dbe3928b18a6db296c9b5c725146d4da63928b08a6cf4a9c36f52e185fa1c62883cf01033536f602692e08dcf4a6c30c45d58baa12346de86e7220d175624685d4a3571bfc8d55365a696451a63acd2118ea0d846a74eb19d6248429b1c3a71efe44ea9b0c2230c314d7e1e28f6e9a0316346f94c9b860e326a20ec41d0bc612d25a9cb5308da34029aec057016d4d6e2fd84390acd4ac6363868f25621b7a953c50f254d4d6636787168363128c0d853578c2e1c6a9aac50f0a0e3e2a1d5c21d075541568fb9054a6a714fc8c3436384fa0c941b1511b8a720cbc0db911aa6a314dc9a7c1730b3d4d362fa8712a6971c5c79d8718a1e704440ff90f2997f32fc2155299809e4a627ddc5371f754d2602f85669c5f38642958e2e8ddb14bc376534585760eb41d486f10256431435852678c72499a5e1d3451786072464153478bfa15b29a2c1cb17854d0e0e581c5177d4d0610080f90ead4b0637f827d25814cfe27f8458a67b4a9438d4c2f8bf615ba60bcc171759303e6078ba298533734610c0231bb530765d98c1d038e30ba60bcc29038e305a607cc0f038e30825e1cbd5038a2f0a99dc03502f94ce60298aaaa66f010403d5335849e0a22999c11902c14cc612982c29ee7141c2f38ca298ab086c1d28f72962f16c437c868d07162c5a629cc5508d2314a997c50719454cb62e681baa657094c711532987f61c4a993c40d09e2112a968c03d00f508b6968822ca64b04a40be532389fa43ba990c32507294c7e10e81b8a63b018498dc43700714c6601b803506723a8a631cc6506b2318a023c1c7008e0262984c7d70e9527b61c0837d13d93c6607c8f189327255413e89928603093418082869e6f141420b845a9457119479b401986ce4c24034801893cb128c7ca49d386120a321c1c38314560e244e9438387060dfc4f247c3826a1f0a98bc5f521154c560b98198a627054c1aa531189d2146a142c28504e14c3e8ff8039027e0d3a986c3b506a549de193927724693abe19383bb1caa0f7c7578372a6171bbc2f685f1083e22da984c36306ce082c0b053078e2e1834982c50709594c0e379859ca6031c442b452ff87763d6297ec5430b3d4bee0309248a5f318348fc4e3b9c76174a97bc5cf19294bd633086591ac53a0e108808d02163a0a979c21103714bc6127828aa52300fc08981c501ea0694948807aa5df08342bc923ca5db13dc69552eb89d615ec6954eed820e01bc1118eeca5d313c42068448a5cf044c0fe81a484ab0b1c16182550d554b9630e8203218d4b8e09290c48ebb00fc3ae43fd87fa1c4a786c20d1e194b86203845f0a9a10a296fc10109fa13340588023095919ae31986ac8b0719ac2c18366a0ef17d483b52dd84fa19a23f2c8050fc935361b08d4ca5b34b6475552db8f864b661b28ff4a5af1c9445e45838afa1cb2298c1110a62160a96ac6a7095d4b4e0d08eb8a5a33a8403d52cf88c63632966c72111794b2e03a8071259314fc30685a2a58f345c2bf8d1ea58b1bc41ba492b86421cb247acb590cc22daa45ec8bd1f4624aa45ec8bd11e94b0e2bf8004a5830c941e583629f531b047df48e5876e3ea245ec38d070a239471988bca57f311432748f580ca23d269fc30504a634fa95ec67b1add4aee1e08e549bf713ac6fd51ef878647ba8d3c5f7234d42561e19094989b088c62641af8bf206ba7f6c5f51fd92cbe0348b2ea57307fc91e4f8788ea010c03d40059bf611a46fe8845002a00147c35043810a410a95bc0531ca50c36189830ca56b0c4c57552b3888e357a958c1d31e763992957c1351d554ab61e08712a557017c22052a982fa0cb41a751c38e320c148e183ad025606ea499c6cb12654a9e17f9034a54b0f8c1f080eaa2eb140c38b5103876645d2563d103158e16e457d52a380b6017c0f852a181160244271529b811a02442f85225972e2e0c9128b94945f35cc2bf8d5e93d74a6c51789eaa53f05ac1ba529d8de60dca517c37f145d4a6e1c4838313b14a6607d80b2a52f18d421b864a91e7397c47952958ca2193431a8440a1db036c876529383e240140c852918ee61cea8cac4fd0a4d))))) (q (q (q (ReplayFast.packedGroup 6 0x840698ddb0499113610e871a87ef113432980d307ee19cc33a8bb9175a034c7bc8bab06ae30845cf86bd17623c145d093f3174d1af627c840701f21174740844b17521f7c10d82231bfa40447868bb4889b034c0728ef2849b039458f824d20923bb2126d3f5176e2c7c03381fb0ca619cc33a8bb9175a13e41268b9b043e08641098ba9173a2e7c17b808501ea1d5441986bc849b4fd45db8673177219d45d684f9163e215c1268bb5042e113242bcb1f01ca0a1c1228eec889b32cc5cf424d975a15fc5dc865303f6039c069835702ca1dbc6fe87e31bf6215c226844f17622ebc03c8463080a004400a8e8d17560bdc17884c917522e9412684aea7db03940b790b9051a2e9c5d0867327d94ff62bb883125d911362bf844c99672c7c6598eec9d0307ec17b84f91d0215fc5da821d173a40449fdc0851d193a065978e81010e4fe60088ba5089e194c7564cb3a7ea2edc58f80f501ca32cc8248bad0ca619cc5dc84f91f124fde3248baaa7eb430458f53f1909a114a9eec357050d1076356841ca79f143422d53cd843e05f2860c2a3174d3bd608283f79bb62edc02993cc87a70f4c36e8bb087a73dec5d58ba718422e7c1b78ba907ee4fc41ab8ef50cea0f4c22e8bac9deb0bec77a828887a7194c33a8673175a2ee4275840705ee112c1e987de9ddb4f745d04275a7ea2ea46108b9f03fe0a7c1488f4d176e2e8c7bd8307020a177c6ed8bab279e0d5c01084070512194c6448bb11dda2ed42bf827502c93226860836b0dea3dec5d5840706ae0c1c9e7810518422e7c7a681ff00de4f6c22e8baf08961f7c6fe81651d0e32242bf901106362ed410e85071dc14fd66108b9f03fe01b41ad93f3176213ac1488ba3053e2edc7bd810505f6376c5d58021080e117414486530ce6112c5dc87df0fc60bdc6fe9341001a3a1a3e3c29117450f4e3e383d2a7e71b749f6c29f176d30866108bb702062e9c14f93eca79b2e8414f8ba68f1f1e3c5d14c2198424f345d64c2182061e3c5d18c21200d4f369e693c38db22ee278bcf6d08a91e3e08193c28027082c0348361001e1d4474e878f00260a02007c00d001e3c5a933c2eb05f60bf45d18ba904860d84643c2810f22321a706cbb909f213ec27a8bad176a2ebc933860d1c194fc60ff820117360dbc5d453ef8e2a2ed233cc6790de94fb67458ba0a7d7041c9e1ce8b27854fa602993c2a47f1fec3fb8769247d4f9e7458ddb1742008c80393c1a7822e8a803c675200e11529f2c06f020a03aa305c2030c42182a9f1c08705de1d429f0c297174d3b961768ee517494f1e27b84f9278e2ed29efcf6d1b994f7614e8ba6a01b3a8c80653dba7b23dec5d580f9081a13a49ed844b0fba1fec66153db820a194c7458ddb174e2e84010829116e62e8a9ecc45d1ef62eaa9ebc18917654f3e27b93cf17694f360c28b9b279a13e47bd8bab031e2ecc22f8d2b0fbe1f843ee8dfd0e621fec5d393d717460bd4330835d0502004c0b153d79ef62eac08193d706ae177a9ebc103190e05945ce81fb017a08340468edd176a141c2808baf19862ec29eacedd27a34f145d153cda79a15ec9e853d388d2119458f93d1831e2eca2efc5df1bb51b26283841c849b3ab4180807306de09349e88b9a849b1db441983011d5a194c12683e7044643445da86c90d2e2ee427d86b8a7a30d5c9e9821b27a14f4e77193551ec132261ab83dd07fe0f5c5cf8c8903fe404474353d19cfe2e72991c4c926454f3e27884eb175e2ec40488eeca79b06145cd53cb8bce38329e4c1fb044a07fc0fe8b9b173a04942f392e31cce2d961dc8b64a78f1c545dc53c59e0e4f0e5d093c185222e9a7e2cfc51d514efe1cc83c51c454ef69de8b8308d2362a9dec45d08c62e3a8d8d1b11391201e5e188068b13162437a41df83be1c4a5a2c3b716894c465528977026a27ca921c171032d05ee0bd859ca43f17e490f51998a5e4272830c25124853d6e275862508ca147a76bc1111d1931f60438c7c9c7b079467e4e09882e373267ec05702b533ae02f815a998712e49884c1f840a37f43b5878902c23d6c0d24c1d81ee11fc28f8ecb00f505a60b4812e981b3adc28d4bef82de0de25e0ce6f165e2d8e00a8448969f2d3467e8d2105262dd25a6cb4d05360a545a74b4d99c60a845ac4b47968e33ac1518b4c968f0a7414f8b62968b382410d83a8925f24bc661829b168924be1508295168d23ae09581b891d3068471e48d588d211745c348a588e6364a44ac4cf0bb64cba26ac68509aa2f0444a872303ce23a244ac685062a2fbc0128eaf062a1a145f78bc1178a135400e808f005e09c48978895125e229446a825f071623aa5f7c01d005e3f6c9de8c1e97831a2426a4aeb844e39720f3c6310d8e074c0f3867c92071bec76b48eb855a33b2446c3b315d521f643e888c8b5723ac2d585b5122123ae48185af120d238e29585ab0aa1237e048808f011a0eb41d887110de617c2464c72320c121f643e88eb11c6237c46488d7855a0244045808f011a02545f78bc1091a068446b415f82be30725e4c1cb1791225626a8689225e225259cc271225d135659c84d5006200b400e802f03a632f226ac4d51819427624691990ba1135659c86850d8e079e06c80cf1cca27548978f230dbe3c4479084d51e0e4ca40cc81970e26079c11d4c7d85de) (ReplayFast.packedGroup 6 0x4344308ee31c19001e01a84550ca6114c02083f70cf22ed42c68bb30a422c7c0b1847f0eda37f406587310e7e2e8c03d8007050119e61fb803508aa194c22985430ae201ac5cd8041021e08342768e9d010a003c5ce8ba3025619e2065c033001a000c17d80ca82c701ac5cd810f0ae2058a001c06b1736043c01a800305f60bf417c8ba317522e9422984550ae2194c62f866d8f2231ea001c06b173601040878035004e00b400680eb10924f94076810917622c7c5cf81ff1d0e3a346fe808500061cfc5ce807b025604b42408dd9176d032e7528bb90cf60a22063c2fb00664f72035c0c700d60bfc5dc406b8f96031c0928b9d010a04a4093804105f62e8c3cc80cb278a2c7c14d8bb700d619b45d6406b974601ac27c874f01ea215c5cf40cb8f321e3406382fb17460bf45d482f9174a30cc5d680cb10b130ce063812505fa049c35a80e9006a116c707871e8f3304945ce80c705fa2ea417c8ba507220bec5d182430f9603a4020810f006a1e643b982b1034e1a5c34c85cd096a2eba3e5c0c701d204945ce8027005a07f41038b9f20722ea236acb9f18424f8458f46a3896a12bc2fb85ec8cfb1a8c37a42f5804e00b400680ed07ee03ac2818bb0818f031c5d1823f974e0a4414b8ba11e0e2c7a065c359174d031e0b582f48083031c5dc823f0d9e010417580330511031e11f804105d600cc35a80c71f160a22063c04105d600cc143823f05e22e9435482f717521ad436a8bad0082032c06380bf05d6043c019835706660dbc37a8b9b0a8e0a24329867d0f962c7c3aa8c8917611f2e7c48e87175637f46e786490e7e2ec45d08469266d1b5611f80410daa2ebc3e58c3317711f2e01a8033203a19ec35183330f9530ce175804100660a1c36a8baf0a0a08fc1788ba50d5200d419993f08f9721349e746d58082122c01986d5257a2ee236ac23f0d6a3efa17ac033050d08fe02082eb00660a1c020823f17720bc45d290d105ee0fa45d4423f80820bac0878033047e140c286850f0a122ec45d68bb5175e0bd414783570d4a1b545cd857f1e1a37fc97446d58066010417582f5051e0494094836f175234fc73a46a588d24f6458f42f58daa08fe02082eb005a00cc00693e5163e0a2433980c5a1822eda061cd3b1bc60ec2020c2eb006a007c013802d001a2e8c17982ed17522e9402093e5163e030c8bd83a5073203146198293174103165d182f317520bd45dc93ef17460bb45d282f517721a9c5d7869705e62ea406183a5173a0e3c0168041004e40e45cf8ee51762032c063810f006a18842e78c930ef21fc43e584970c0e10342b88acf1759030e5d1800d005a0bac02093e5163e0bcc5d4802720722e7c0758ee517620bb45d282f51772032c05f803500660b2c71186a506260fcc199884d0e2a3e1c3678bb502524f3c5cd92c3175901065d182f5177214245d7850d175a10342878bb5004e3b945d882ed174a0bcc5d480cb018e031406182eb021e00cc36882c505960b5c1c783a517422e7411f85cf19261dd43bc872b0f9601043048b1f0c4242e2772c2f5177200342818ee49f0f1a9437a4f778d322e92643c2f50afe19846434ea589de13e427a8bb1175a2ebc04888489ceb0bbc5d24b2f89de0bdc3a847558eaa04346ed80231e0a2e842ef900707a62eb45cd8275174d218617f8ea490af308458f93e117451e3e17892388eab4fac5d14675965e1122290c52100463772290c50b18422e7c91684530ae216342cc8bb3173614845d1867b0cea2ee45db84d510ae1d543c78bb08eab13bc3aa4857801a0bac9f2478f976e135400681071db91d560ff806907ee189423e923f0a3d148628584530b322e6c2c98571245a194c00693eb17621d541fb8521176e19c46ec8bb905ea410c0098b9d20262ea23aad3eb176213bc5dc8e210a422eda35fc7151751148614a8f07174109363988c7a801b2e9c1268ba3001a39d458f400d801a1d545d883f70f1e2eb41268ba301ce11fc23a848117662eac5db8dd31e563c8c32986710ae216445da8bb91736215c17a801320862ea410d8b9c801b1d545d8800d09d22ebc2768bb50f1e2eb42908d01176514861268ba30eaa2ec400684ed176a088c5d482211736085c5cf821d20221e3c5d684e9175e105c2778bb907ee18947bb876f1002148425b91271bae1afc30793ce801b00344304e759e0e0a445d0400d8eaa2ec41fb824d17463e1c0428003001a2e7410c821b17362ea473a8f769f0f09345d18f8705362eda7c3d3c30eaa2ec41fb824d174601ac0fd82f50ea21cf41498f8727ee2e821fbc0f701f20fda85ccc21173d1e3e3c78b9b1de7087c110871a9d03117479a478f8eaa2ec4275824d174607ec3c78b9f01f23a042bf8bb5044608745d48b9d20220bcc1b093fa9d031d545d8878f173e13ac07c800510c32c7c12693d08f1f1d545d884eb049a2e8c3c78211042e085458f8b9d176a2ea407b857f10c1215e27b885717591d563aa8b1f1e0a2e8412693c099670d745d3485789f613cc5dc8baf082e38823aac7550dba2eda3aac24d05362e8a35ec25305950fde5cf8c21163d09360fd80d301ca0fdc5cd822104262ed45cf824d0d7a0a3485c8ba103122e9c5d993ed053e18745dc8bb709f63de433a8bab27fa2eb235ec3f702de2e6a1fbc6bd07ee093235ec0e5050e)) (q (ReplayFast.packedGroup 6 0x15146e54b9da3fe1bd2479c8f317392d3e5a78299168d2e7672f8a1c96af2d3c5a3829705222d5a5cdc03705860b241828bcc963f128c7944b0f89b21c4a492c3a5193924361118e6490d30aec1db82e88ddb1c84376870890c309bc0b148598d2a3f8c0308f4a90af1b0438c46c58d8a3cca418c3c123fe0d4a3f0c3bb06a91f2e193814f06a11bb637d86ed14a642c43918aae88a314dc7e793510ace05440a0845120a91f1e15583928f330f140fa479180ba014c0cb478d864e39823b5cd4f1a820e44658475787823f5a376c6c70dd91d5627284e10e63104425a472f921a0ea2376c6f7161d1b5627e84cd09611afe048850720651aee10e91a48d530cbc94546a58d5a12d2260d3bd08ea2e2a065c48d09821bb2039c07301951a0e29b935a8cfb17147e7467b826a416c2aa4679886e10fc2b291d88cdf17dc956466d8ebe04e2290c2bb0d6113e625186b087ef09a40ac835287a702bc06a81011c3a0b12185c101015d0a06378837084eb0c2c81b424d9c4a0c6a11fc0ff00b202cc74c85ff1c4a3ad20b3c4ed01e612ec2e781a50ef21dac3f887490922002404c416386524c32065c2452019003625b8f10800700345db8003163e08fc5d18eed018f1a3c827400da7ea000e77a81051e0e376c5d38ba10046000c5d690070f8d000e00182751735000e00187551761000e0b18c21173e000c00680c7040608040fe8bb517522e742cc8bad27b62ebc28393c90bce12b473383a31909031e00681051e9a032c0638bb50a0e4f52065cc21173e2ebc9ed80cb1759031e063807f082e401c9f48ba2818f13b47bd8bab018e058c2b88bad08ba101c418844882c7000c006817d07a64f42065c10527cd031e6108b9f0c4a4f5a062c6330c9d01ae2078e20808301bc852401388de4022007c2032079001e0868860800700d40018bad01962e74095812d000e139c27c84f709e22ee45da8baf0bce19f425a400780262ee40078bb5004e00b400392a7173d001e003801317720a040078bb5018e058c0358b9b0082043c8a24013801e2ed400380c702c6032c5ce8003175a01ac5cd8041021e009c016800d1dfa2ec40098b9f03fe001458f93e50a0e2ebc0448e6e8027001c0078bb5004e032c5ce8efd1762058c0358b9b018a2e8c063804100062eb43308013175200b4610903507fe4f4c58f8507227a41141498baf0fc22e8441982d71eee1aea003c163018a2e8c0018bad00d62e6c02080070a422ee4330801305fa2ea2003c0e902c603145d1800f176a000c5d6806b1736043c05e83f71762001c17f82f902ce2ee45d2876d0cc20932290c163018a2e8c0358b9b0082043c185830517522e9410583611dd1058e0628ba3001e2ed40018bad001a15c40b183f7018e2ec4074800705fe0be430c8bb9174a198463d8c430a41058e0358b9b018a2e8c0b181ff0da9058e0358b9b018a2e8c659806b1736010408781630cda2ee41408e8c8cdb01ac5cd8041021e3a340018bad018a2e8c33086b5001e2ed40658b9d006a021c0448925174a2ebc28385e7096a1aa43414163818a2e8c0078bb501962e740018bad006a03a40b1808701122e945d783050bce12d45dc86a92175058e03581631735031617d80c48a43032c5ce8003175a17342f38869175d03160628b1f01962e740968035003e009c0168033050e0a2490e866f1de903160658b9d025a04ac01986f5051219bc06242f58a0e4e2a063c027005a003407683f701d614045d8400f8066003c5d180c7060e4f740078ba3018e0c1c0358b9b041a000c5d6857f01962e74096812b0082043c17a8e9d010e02245d28baf074a434435486f485eb00cc33c86530511031e5d48003175a043c0358b9b018e3c343b787e30ed2003c5d1820d0afe01a402082f51d3a4f8c9fc42f581962e7409682fb266a194c33c40c7801e031c5d1400f8cda000c5d682f517721984290806b173608342bf8041021e19e40078e9c8cdb01ac6598b9a8a43000c5d6806b1736043c17c82fd174a2ea41b0866d1e190bd60358b9b041a000c5d6857f0082043c17f82f51cde0a060658b9d006a00cc0438089174a2ebc28486a7059606dc25a40cb8a422ee41408ba300d62e6c102808500062eb4020810f004e00b400682ff05ea19ec075810d176213ac9158e8d01962ed233dc521177201ac5cd8205010a000c5d680690082139c284850f0a061d5c5d78bb517621f8c206857f0d4a1122290c52101d2000c5d68281174619840358b9b040a043c00682f905fa2e945d4824324ce0e441b08c870ae221645da878d0ee61cbc0d3452180062eb41408ba30cc201ac5cd8521196619e2290c06b17360a045d18cb3000614845d6467980062eb40358b9b021e009c016800d01da0fdc0758bb10a0213f45da8f8f175d0a060198b7300062eb40198679060e19ec1438357278e0a0233dc65300062eb40358b9b021e009c0168033001a03b41fb80eb1762140427e8eb3176a2ebc1ab8f8e8cf301ac0198eb306660dca290c4f9050301ac5cd8085040a058e08780411d19000e0358b9b0006058c063800282c732cc5d140cb86c21afa003c06b1736009c016800d1e7604345d48edd06c22e8a001c0030a162ed40358b9b09ce083427f8bb107ee043c0208505175e02247464003800e2ec401a845508a6009c016800d0006) (q (ReplayFast.packedGroup 6 0x280c1ca9279199a174c72483c1076e0ef44b68a8523ae073a371c77f10163974721822507f316940ca41cf8e22073c1fc81310dc50fe658881a11d561e9c3d787b90efe3aa41fc8e5c839f2c440d0854b026a4abc3d387af1c6e1ee43bf81ce92db1c942e9c395077a174c6668ab68ba7174c93c83bd072a333455845d3872a33341de90c9154a1c441db83c50ba625b41668de103422ae47249279209619f451b9171028209f40df90ad192925b64bb85c312d943267248395078a0ef416690c921ae33344bb50d7826a390c401880d1c6e1e048688ccd1bc143460d08e5d0c46467a864c5a50e1a152c1de91ea86cb0d9472147b5a4e61ed48684e49999a4b9a461c1bf037a43fc096803501ce11542d147558e221d5245ac68313e9174e1e083bd199a174c888463d843a06f22e9c3bd072a33342e988ed11de4ac22e9c395199a0edc65385d324f20e5466688b511861c9445e892d16220684724863d14b539268738e4924e5230e66683c1077a230c39291d6918722d41ca9279199a174c1db83bd1186329e3928a8491873aac3d387af1c6e1ee43bf81cf0342287a0e7cea9039e0f2458890c9118522d61ca8ccd0ba61c4409881350e4a1b8e33e8afc8c7b1c4429b863d2611174e1e283950dc6174c4ca46e3877a0f141ca872512ee174e349915c872b0f141de91410e421c8c86b930d25da4b0c93c83c507820edc1de8aaf03421a344738aaf117a0c843818711194e174c2d291eb08a223cc75587a70f7222d41ca45d38e06475c1908eab26661e9c3718e370f72174c7168394994f2acc37b8703194e475c999c8671d55329e2d291eb0a6e3f3c2b38141037e4c7c8d2859f11e60604653846d16794c7e207902508a9435e39083bd21ad4c361db83bd0e424c2e3918a62a61314dc33e85c5234a47142078566a5db1c0c973c3c1077a444296ec1031d151cc6272873109c14b4631986f4a5870ef41e283c125864504381813522212fc63168bf0a5870ef438881310e0619f486c52c1842a30ca95bd22d18954ad60d0852d1c7738ec99052919bae461c2cf528b9c2e33aa82dd05b1c8549e61db83c5081549ce1e59320a4cf1bc4746523f8e22193c062930a881714fc388860d0646422c7f892390bd614247c0840aa47314fc306908b1f0216721c1c38314022a6c1bd8a4285e70bcc1778d0ca4570d941a14ff18a7e1834845871b0dea086c4754b3b9676163c7c08ff0a4531b0419150258c2a409290bc1272799481e65985f08e6b14bc39a40cb8c0a145406551d98b8a114c2858acf0e2d47160a08151007141160fe9044a38707f49484bb780862eda7adc0f91eb5079e34781e691ab119c46a449f893e4c7a8e0c3b7268943461c092c0808f03c40234e8180664342289c4f10a251fa603787e8977313ac740436f86de2ee22efc1050bbd0fde1e083f6a37b17ec8de51b981de4b428d2c5c526a1464e2bb92eca2c707149734fb38bea3eca5d3c1e5174d2ea60eb8ba8838308640e0515982024de28a2c3eb2385442603792b6a1eb0f0c90342bd866a0af2760c1111d8106b61dc81aca1a3007c8e250c187c2458a85dc5f7245142e61bf9192a14b184c87a463d866218f283cc40f083215b282ac4ff1c153106620923ca08f03f47c949eb93d646e450b492381fa248a35dc5e70d75394e02e8e52a08b03c49da503d89a23f9c7268f84a06f081499950338cfe115280fc5e70f253616304882b0f05130626093bd08da119422f8b80898313046c2847908e22e226c2cd8508fe2dfa260c4c11b0d407683c8d5ca0231bc45d14307860e0a32804c1530cf9401e30685f52122449c7d94f4d8d163d327ebc3b325690d8e37f83629f1f0a2482786370c99286e50d8fa3208d3e2e36390b09f0f18447b04f779d5a0ea27a6c701088e4b72799caa3065e0fa48804d318b6e380a511c68b04fa34c2260c4c11b2527c6511838b071a27c2786c5f7093e10d42714ef58c261c5a776c0eb0c223d3a307c60f243d3ba609383389dcb17ec2b34edd9f32422276ad3a71ed93ad641e86b50cc93a9634a864c9d3b0c841a14e8d86e60dd41839334872334341c88d12851f0c1c1474827891a209c34d4e75a5320642739cd410e35397e1ed8d4121f1387630691589c1f05cc735879123ee49e23e3c7190d5a0f243e34e0d864a21426f1c60d0bee2d026ecc4430b3d01260248429261202625abcccd15492d3e5a78b5686c3338c678836118c900162758004923b07fc11543d38c6613e4062891d048e016416f83d29a9f4a949ab893293a719cc4e94d4188064a9c38c46e18dfa1b8433347318a0e1cc269fc075242d32ce0dc81bf043a17aa649cf6d08a532261838f40990f00cc01b8fb72335321607e80b498f713942fb84b509bd317e36090b080a70b5c029902d1c9e3b123f4c103125103062dd88190fd21f643c38449019203041154c4389ee18742bb8449270616ea619ced50e3530863ed873b0892030403d4bb9843e0c1c1f9460789e618743034bb788f24b947509384976b3c647398f0a8ebb044c3ae4bb389e6407a11bc089046d2ec610a823b01aa0fca45dc12322110e4e34e88bb07252ebe193927323812eb67da826b0c9d2eae08f81ba9753047c10881ba974f03f45d2c05701612e8e7b68456974309ac33cc7110cf23f841a94b9f8a8e) (ReplayFast.packedGroup 6 0x6c0d6422f803608ba79cc01b21e93bf600d92488287006c0a14efb803647ca77ac01b23fd3bbe00d91f69dc7006c8bd4ee18036461254ac01b152939d600d8fb69cdb006c77d4929803624a272fc01b1dc5391e00d90349c8b006c80a4e33803640e2714c01b1dc137be00d8f9a9bdb006c7c84dcb80363ce26dac01b1e7535de00d8efc9a83006c7774ccb803638a2633c01b1bdd098e00d826298c7006c6e540eb803603aa01cc01b0071315600d8db498570cbc1f48fc297e317dc8454b1f81be3eb2503c01b0d822f1450382551dea3b8212ac6c109462c7c12a8bcb8606215a59dc0ff01692a461ef8d80947b449c2f94a07803603a406b80e71dd9279659d9238926f1c9456b482183421ed23dec8210f7a0e5a498c6f10656247e42b8e2323a524563908a3c92131c844bd48738c5a21ca443c88712f923fe02d8ed0912f0c0c12a8897265501c6794807123a522f645e86de90430c9437d882091f31c8456948c5918a2a5c3908a9091b3006c36086df178a1c5c79d8856918b1c943918ada917b006c9a548a98036350244ec0332321225e8c392b71e9d221e39189688ef70aec503852089f310fc62e856c86c302dc4678059018907de0fb83a513c907de25187150d5d06c67de81b10dde17dc25184f918aa17ba070c6430de9037e00d8c2a80eb08ec84b40718c7e4c12037c60d0b3901962198ee48083006c0aa920480570d840fb8c6318cd00a62038428804f357c68e86611aed006e7d188bd0e42332c44e8e33118a006c1be88a8803722f4390889d00e201bc1dd802b110e006c0208153262601949a68eeb0b8a0644135891f11fe245411288970342181429780950ef5006e45e87210056221c47c889d01be009c48485b30036247c0dd80290262390c401880d1c6e1e0486888d907b6426a014c8bd0e42242447c801b123e14b40158887113a0eec71988c501c201d4038806f0052065c3f0834f1c9e172c13586f30de22364161907d0b46474c4988603126e1bfc5f8402b913a01c403782351795006e44e83bb00ea01bc015801b2596419483685cb0882130267fc09505a923e645e87211f4623e2665cfa3259a4732662c3291d5131e62ee871a969717d47ec492f925e33145a58293199531be275844898db17340d24bfd817a01ea5e5c14b03212e36101822a913b4b5c44e48dd91ba33d2476ccf519c623763308cfe86b70d6c1ac8c6c915f31e4694489d91da237445788dd11da3fdc1c5889c915f0e1445748ed9f4623b2474c5391b6d23561d983db2302397a465c52f11d122b64658b91259e365232fc0410b8a39141dd81531caa1f84723865f1cda485c10acf07042a064232fc65f077639ca32fc3bb02a63954723888f004901061dd81531caa1f8472380410cbe033c0408e8b032d197e0a987e11c8a1bcc2b58061065a4c2498d40659c8a1bcc0a988ad0ada17d459b93470cbe391c1dd8e5510f6222c19686f126121f841378c6f0c9602dc032802b0e4206fc43d8a6f14e6259c4d38515012a1b745e58bdd1eba39ca465cded11aa2e32456c1530fc2018472383bb1caa21ec722888b065a4c2421b80658072232c45688d9070a0192465c8cb00712f0e8028e748cbf391c1dd81531caa21ec72287e1065a4c2445e931d18de391c45e81530fc2391437983bb1caa28944458a8510f609bc95785f514fe15ac2e28a790a5e0cb49a381bf12ca169401c91bd14e21bec18e89a5016e025400192970d0a0e145e18709047208c442e868f1266214454190a917fa197c5f2530986563912976c3250642276a973cead216d316e21c85fb18b54b562fe856e9d1f478c2af8e5286cf3a3c1b350db8c6e09143264da387e24d5a6a7d1c90e321b7c38b83ed1ddd30b66a792a50e3122ce1f48856907712ec41d47c191661f025eecbdd0392071c6164bdd800607145ee4bbd811a436a459c8b3039607145de4d9b97f6072c66d4ce199c218946d144ef89de13ec27a8d9aa58707c42628e66914b11844524bc19b1e366422e8da08ceb1c3456140119782004433a52b78bc6141c8c34c7d822231f204dc4e90976146475b809aa55f36d42b6430986120a1a93fd1c50ad549e61938372885b1534026842ca4e7070c86245478dea15162a3854500712536939894d070a25da939c381071a256a72ec0451cb9467e1c38976a1cf49fc54d5021808a07248104c7d841631f26f5c55f1bd5435e8448ceb0c9d136e26d8f92a19314842848fac8c83190415c86ac8e5f1cbc1d84dbf9b7e37c41b850bd8a124b527f2c08f21793c9e10d83a311d5396e72d87089d530f6c1d983a89d2f038c7d941f786ba07da6f4d2b71bd133762db85b5135d1fa63f48cdd0c36463263cc35d18f11fa630e918c8d6714fc2ce44a98952040c74b44a9833a1fa403781030bf212a4359809104ea19aa359c5f90bde17c437787150d6512a606e84a90bde17c479c86ef0d651fa62fc810300de023c3f484a90bde17c479c86ef0d5539ee10f8213080639da72ec11303923c9a724c719254e1c6a10ac21507fe0bf47f283f29c3707c40fc85f92495350659f83df1a81378615d866a96cf13845b384dc904f14bc0d088268fcb1b6433545a9a6aa1862242c5a91c361f94242496da6b61bbc7e345d38b5a14bc3028e7a872b0ef41e29132839f0f141ca85d3199a)))) (q (q (ReplayFast.packedGroup 6 0x14ec8de423780da08da08cc119183d3b060729144857b00bc15e4d59807e3b0217dc2fb1f1d181e101860682cf08240b34a2b89d628aa66ec3272469260e4c191fc9743223c5d04bad911e2eb20aad1811f35050e0a18154935b35646b1845d1ae1260e4d68cdd0b7226da2dad1230b6a16bc4c14ad9a59612bc0738fef15b14f4e37a8ea30abe4aaa89dc71522754b06960871aa7a31c6430a8f90a79f383442e4ff985ca3fe29e4c19927864f328edd1db0de91cd63028734a2eb14048ba53c3833604740cc41698dde1bc40b453b5843e1c6a770c6170e2d06ce1db8035003e3e6c77082b3036603aa9d6c0e30bdd09a6134814f02c5230631688c0a687184c7d94c7fa6e6298661680d319951a6e34d869d091a0ab45304c0f866e0fb40d983b097a3303c9a18bd118fd4e6e24690f08c1f183c3068c32a6cf0fb49ab4a4f8dee293a9b2cfef069d05561e18f6b06aa055477a404180820d4a9a5c223043e168299ec48b27594cce19483b51bf23e841d4524f8e464e6a878c32521e1293e37c86fb149d489e0f99226a41705b49875151a76a1a34390924e9d1f16947254c39887e10dc01c4bcf8a7a318a5e1d2cb1fb92e2610e8e8e83f317f41df8e4d029a08d40fc8bc303e92dfe5e78c3916fe11cc5c44d5da4162dbc2378d5c8cfb419433e4efb9f3206ea547c54318c50f661ec8cca8e5f03948a8456d886e3bea11fc3e90e5d05be999823f09aa1a147ec929702de13549b3826716e505be26a823f0d0a4a5c7ec933302de4a34136935f16e631548328eef267a1bd40b58647279e04bc5a583f107d206f20b7c23f26663e6434291770ada2a3c36593c109aa3f649e193c902dd413e323934a82df413c38d816f0c3115b62fa92a70c8e15b2507c6f90dee283a554c6f90dee1c8c5545355886a192a767c3f11d9d4b3e07f8ba49db319ac79486d109591a063188ed9081e1a0211fc4d51fb208fc193933304ce09bc5b9933d006a4d9a827d04906f13cbe2e58198951f135434288bc847f4ccc54793c1259e13547ec8685243a0f7c59f823f26aa3cbc73583bd877a22a211fc4d50d0a08fc03084351dde4d9211fc6850c96413c31a8221047d4f3e378816b06f14cce9998a8f89aa3f6454753338d0a13547ec864d0c6e1bc41ef9332a7930f7c54753c79f6a454a9e2c80722814f0e9da93731b4613546658a8f8e461a34547423f89aa4c34966823f18f54f061f791c6a77b10e432553b589aa3f627c1c60d1f05477e8ef8f80a71715142f55379823e38520a3c6350c6e051a9b3d20518c515b6342929709aa192c377856ca6cb4ccc86d8370a6c71c848eb53558c6e0a2414043dd87ba4d460b78376a247448c4c24f2f8c963cbc326534b8aae1bd29a4c8b701c539668b78e58a68b1bc498e533d89aa1a147da900d0c954cce1b883110511413e328864b0de2413c1bc531da2ee193296ec19725ba065298dc63720c94c4e2e28682a61f18d46f4530d8a4a148c075530981ae039c11d52fb8c5a427296bc6130e354b3e26a86850d8222f27bbc32f1eed4b3626a8e289eef3ddc8ce4959877e256256cd0770a0e4b2a307c53f0c1d28d651a8ad8a59714e42fa92bba40e047c2f852b18e22481a957d1f91f024eb2953c5390de94a969248038a53f315480a527f87de03aa736c021078209a41a9805725010f961f283e701d515be0e782e882b34924736414782b2051a21dc5fb087615a42b3843320c910ee2fd853b18aa419421d856ea4934d242b4456d9ca615b2915c22301d5487659f850f2161440619783d7220244d2869d0d31d55051e0a38038a40b0ccc94f51ff8a5604d4915855084c70f0419392bb04c60d3231dc5410c7547de25586aaa3e70f6c42b90f91dda087418a888ca22f0c941569116a39b0cbc110821d01860de244bc6c1112e215a8e2c619186524de49b8a92a3230f6c1d98b3f21624d8c608518b9bda40e2565c721159543c615690f0a30f2cfc7c391858c26332a88bc48d0a5e068488b85d68b53074c48685a8a2f71b0436f41d183a2175a8aac60d0e35225e44b8070a1a706848695127a04a166a881cc550ad1279630689e49bbf03546ef509b8c2a03aa64ecc9d213535561ff8e4897ef2fdc5f9cd55097612e45f94d559aa612fc5fa4bf797ee359c25e8d54a137426c38d50f5a4964d5c733509b9f66492a56bc21f0b452b3656b85af159930b69b98c2c9ddb0f6c8aa90f8998b0f6c9d88329198a426c44191031c9e0b5c12382f9046208e45d48eed05893a3e7bf81bb066e44ea00dc01b1d1d41f600d92ae9fcb006c7f24bbd80362ef22a3c01b0a8d151600d85449a9f006c6a748d580362352836c01b24fd197e00d865e9ca7006c7294e4980363922832c01b23893bb600d8eec9c1f006c7074e73803639ca81cc01b26cd114600d84509743006c5d04831803620c25cfc01b173d2eb600d8bac8d7f006c35f4c878036321a45dc01b117518ee00d863a8cf3006c33c4b9d80362e725d7c01b175d1b1600d86c4985b006c6164e8580363a12806c01b201940d600d92fa800f006c0034275803609d280ac01b24393ed600d8fb49f3f006c7cf4ff780364cf27ecc01b25613ef600d93649f6f006c98e4f9b8036462a186c01b06193e4600d92a49d07006c7414f4f80364c3a499c01b12653cee00d92a6835b) (ReplayFast.packedGroup 6 0x180425285f2924f0ddc9d983110db6350438e491587fe0d661dd83151aba3ad4063c3bb1af6031c6fc92ff10f60eec1aa814f11060cac7a7832d0d2a1b6436e8eb31f9a249c48a819907fe4bcc1ac8ac316be34fc8284b5f96be13042088cad052e0a445aa49158d2a172a10ace551ef9031e34a83bb018e245472a8e4f069e0cb410a84030b9608c47be435982fe0d6248ac315077624540c1817f1ab931ae37a86351ca5245663580c70d2a31dc1acc3ff03162b0c1bb8359122a28fa63bc6951e5d31ae18a813f06223e8434a8fcd1d5e249c6358f2f07fe42bc9794927a79a249a635c6950dba0c543248c6b1be63f3475783490776385443d8e9909be3cbc1188ccb0c02142c5cf85f2975b2eb466a4c6b8c921b7434a85cb09810b3e6718be5059e34321aec4cb21c50d6663583591a9a31c21acc35d06b231da635cc6b1a4d2d7e5af8d2f08d234ca80ec3bb1af53ee61ff93c89efb4aa40cb4ecd83e633fa75ac70b0b9508569e682149af73c1c6bd4d5d9d5e357273dc2d70fe535ee1aa80511bb935760cc8e7b212d32761339034988b0d3c61dcf8f03212dfe01f803d000522b65bf88ac920b2e5c4824b759aba2dd25b4d01d16d2421c5b74bf597ea2dbc2328b6a97eb11b461d4b7596ea35c42348d6288431bc42104bcfa00240bc38b4b69a0de11745b448739fea14ac380832510e52eb623a8cce956b3594691865b1af51216212848495333ed47778bba935310fc0ab8b4a8203040462249718a7a3272080c61f087217ec934911d00b241f41a080af01ae040425a8e1e91cf14e491084110be121f6197849f1ddd183e7dc860e8f7b0a5c33347378c3e31147e3814102a23ed22aac3c110f902de05b924e828f187c0a9814680df14fc037440b988a10e41a0826d20f902de55a8723016d0d8e0e790fb066b023c04582e8816f0e142aa80b706c6239c4b883350cca454484a8721228226a453181e7064a0ab4559862d08161ef4389440b94c61bec381840b23d62abc384852d279d0cd61b1897111ce155405b83850cca0ca41da8fdb0df6454484a871326e64d9c2fb91c9261a03ac19a8e151b6e06ec37a80350c8e03fc63d43358e0647ac39b83348f7b17dc557852d03421ef24b8c36320be02da473c555016e0d8c0e7887d911e09ac418814f027e2eb421a8ef5069920c6135835310621bc48cb483184d6223c1a988310de243823e1cf7d26c91c1e2fb92388ccb17ec8044363816e15548a8931306c61c0c8f58bcf0df61c0c384885d0f524f5a1b1c555016e4c4c1b18703098a47ac9aa86fb22a246f21b1c703139e155405b83632626073c6e181e70e064254390914122222abc55987c30a5a45921b1c555039e390405bc72306c61c0c8f5887d0cca45442aa83630b4a1c844b889a911ce2a6404a900726e62abc258848d016e054c8048fd3119e301c3248678816f15541b1887d0cca1c8454c85a512e226a48038aaf091a4dcc2588707012a239c75a8021016e2fd275ac1e70a6e3ad47e98437087e3c240b680389d6b05047668bf491e714b49cd487d8e460d8c38191eb06c61c1c2aa85370e422a649ee8aaf091a079c9b98ab325e212c487946658e460d8c2aa8e4d23110d8e39185550df64544479866510fa1c840f38ab30c5a0e14384886310b620f43d991ab0d6a1c6419183c90c020d8c9ec871290fb19944798eb50aaa171429b8153201217d47e9887d086e10fc33c8ef50c8e1bd2479ceb50aaa1bec8a88703098a393447983c3070a1c2442e872121b2298c0f38713156617e4316909b155d23ce2aa8e4d1d6a1bec8a887030e42444486c88f303ce4dcc3848ab324ba216c316916125f24f6a75ac5550df645440e791ef0cca0fdc39081e70e260e1455986010e1218b413e83231d6a218a332c6fb22a21c0c390911111e6079c3848ab310c6216c316827d107a1ecc85c889b0cc94f760e7934ca3df4f7413591eea7bb155472681cf0df6454438187212222436447981e70e261c2455985f910b618b48b093db8a5a2aba87dd37326ce38a25e7c72111e515563918bce87ef054c1fb43359fb6058c098814f027e15547da90fa84d309ac44783c104d2058c09f8bad086a00e43378334a57f1c4495f53d58b7216c45824c1f9cee2a7489e8e3527ca425a43ecfdb10f92f3e1c291510df636ac3848863107a1c0c39093d4974310e45a541478872051c60f8bcf166d0fde5d0888f04d60fdc3ab9269087e3bd29ecc3b514c54f5e86c91410f8644429eac8c5154e079c559862d23f94d561bf9110866b0cd415b83af168a2eaa98fcf9b18c639d2910c539244241da85dc43521754c3e0e78712a59709f45595235886e3bd290bc79301c547f613e84470ccd47360ab81451f6946f6384885d0f521c0c39091111352483c53150f384fa3462706c62d1c19426e2968e0ca12b1c0c86c50258c2e426a6a2c88f0c9a1bc46a24f3981f243ca6a2d0951e7123862238d44828f3f1c30f814718890fde1e088e1175a193c37883f68837409420d41b3805a06ca8a2c631261d0f9e1f391cca04303cc8105123a63e473a643c02f190d182e276860aa0c30914830441d8a0e1072515c0f91455001607a80049ceb3e6c73a477b876e1dea6f5c4131bd5079e0f38fd8893f17dc24f4e81806a3a027cdc63526a93e3e1b69216983f)) (q (ReplayFast.packedGroup 6 0x481c38883550262280c439494d88224532437c0b717d235323c0c0b70de2193c5c7824b11ad032e08d894d0f02032c0988987016e21cc501849f08ae21bc2e58ac310e602dc6af8725118a2c642238b0890e702dc55b8a3715722ab45338aa510e62aea501c0b710de02dc9ae8a0314ee44c4392809514b62c6413e90ad17c929de05b91b0930f09546014781929a032c0988987016e2b0c50f90d91c86200c4068e370f022fa455b897721a2299a4d3c0b714be2aec72a899a930f18cc60080c50b96496473b8e351ef6425a4a6c1530195247e53b898686a3269c4d541479f6a151a065c34f0e220d447e4826704de032c60080b7028e172c56192dd01023e043ce85450bda247c4a6815f2265253664e90c30c92139248fcf011da2066a3cecac30b964934854879d129a02dc4378ab11356299c55d81a117f121be1c093968f3b02dc4378d1d146e09f455c41479f920d441a780cb180202dc85482590e22051c899914b0b962b0c96e8f811b42057c5ca914c828f02dc9368d4d0f3a269a065c35104de099c1a787111f92051c934891f229a032c7ee904f1695032e05b88d7019641f248fc633123d169e2d38a4a9db32f2c7944eb5821a149a6d9c4c1118936867c085f10bde184c9924c9da18640e2601c6c10c6619ac92c8c028f6b296c58c87b51509300e815928905852fa605b886e94fb111c51148a58d821b7c89e8e77021a3d7c64e486f9406329c3928b1114b6208458c479d940602dc6a68be91b4249c4156879d1c6e1ee44528db323d2296c4378a50819702dc6a689a70846473c4678a7d180626444ca8981131a25f4065899a980702dc6d08a1f22621c94462848d012a2c645848447180529f65408a7314fa2a2c54280cb14dd36866d08a5e9d6705f40c94e559516368658a882116392fa65448a29150229cc545827d091a025459d8be8934f268c4e589a7128220844e14d95932a261c2d3898c94ef2bdc5258aff104229da413c8271601363e31690f0989f43048154c018c66474c92c902a8cbf313c600865f226536360ed864e9b172c0c7fa8b109797498c5e58d049b1300840574d87a57612bc45b80e71fde17b257acaf515fe111c5644d83a47e193c0468fb49a0b1b046828856904f2bfc31688269aff2c2c6bdcaff0b4e2c6246bc9391112236c44c890111ae24826b2ced908223ca22d1c60d0a7e305c619871b0b46086c3514d5d8836168a6a6c9ab12ee28dc54d8aad14ce2ac488b8aba9a834dbc55c46b18046008436986d1058612b43584d3f8d5a1abc31f84ac889b06f410d844c9a674e8c02b88689a4f1c64682cf410e2d33465c78bba83b73a8c0ed4b5f895a4cbc5af4ccf8a6e17140a98c76995b1b1435640df8f86023c06f91f70071327630c8efe99134c1438b4c77a6023952182c0df00723204182437398aa41f4806816b1df20dcc1f881bc98a70c2c26e4c458d9e4d646448718982f183403793b518652fd62fa89e4912f1b04914889697a31b0444bc8970e2d2cd66298b34978327ec5cd8baa975b0ebc5cb8baa973703941628b9697332b7c560848d15a92e5e1d4821b075d2e56109933a972347ec84b4b8f887e48d2452c8a514e524667b68df7231d118e5a48463199d229654d8a431366246457844218de61082235c8a508d62e3c6c684651b1122965e088a51b16119c6c34b8f88e2117c6ca4b7d96fa360c2348d7e947b169477b8ac2860b1ac418286aa903b226415688da8d47163451e435d8bda17cc1ae881d0d45118e2318cd0970f115c916930295c30ca477a8b9b15c12e0e5d68b48970300d42fa84ab240d2d7e368871c96ab1b448bf4ae18de22a3c77a45ab8b56242c49685a7122d209e4c38af714ee2b844138af4951f128435849c79db620e208dceaf02350f6629280fd09bd046e18c831502360f64616492790f630b2482c721138d1b0e3ab826b182d059e089816688fb1b0c59044738dea454c547435986b211cc241847708fa2e02426d225172e420c482465f839232d231dc639109a18ec01c44a59fd632ec7df435988e60d6423c847117210d665c3847f1b19046e252811b06b112960a580c688e7129432f847308ea2e5232fcb8f08f636821acc0c7046a052c1ac40c78cbe031a441c6370c9d1b0e3e0829317a119665fa8b5486030c044e9866a8803249c5ac43d99fb600921ddcee50c3e31521bbc5fb09c508c611886590cb63592118cd170cae348a10ac0c51dfa3ca2063d01d042a100410a8377027e053c06383bb047208c44418bc50d890eee10a8377027e053c06383bb0806220c36183d91e5232747a543d9811e0f6481648838f86023c06f931f24ad129e6bc8b99052e34e210ac0c7042a220c3f08df9065a0cac0a783150db249543e142158d2a0eec5af82390462172c10a805d027e0eec36c87c3011e091c72f84a71e9d2d7e1dd83590806017409f86d90f86023c123902d1e9e0f64253c4a71f7d2d566af8edf16e1249e68b84691a3524566f986711f7d0c1618282c28f871ab4357809101bd12966c78d8b09022e0a188cb551a0a11a468140c7877635ec06383110803305c4414311818e0c441bbc3bb0e160d6411885cb04290d661dd8c4508050c4606383bb00ba04fc1ac8231047205fc18a89150622100499983770f864ecc66589270e26318c98f8fd118ce) (q (ReplayFast.packedGroup 6 0x385c3608fbf049e0c8c77e85cb00aa09be0cd8197042605f2131cf790206065210ac0b7018a10fc21b88cf0c66091438189cf178a474c360824f0a724d341e3839f05823b8c8328fdd04c6061c9e2410b818a18cc8cd8e1702161b4c35882c30429098e160839f025e00e212bd3a1174a035416542518c6a0d4a020c3c30de218d431b8040849f3efc89e8ca2848b1c0c02941db96e233ec1498d1d0db24e720a7d2550fc904fe1068c40821719ac7df82c301d2328a029c0531ffe014c0858fdb076a0fa45518df91c9e3ccc55090b7036e09140a785451d59042e0f3805302164dcc0b9878d199e4f041938ecf19ba49dc7568c0b1d1a00bc01b82511f963d6413191d30a7e4a242928a110ea9042e0f38053064e042c1e0826b0699042e0298eaf27820c9c09f826f2092099c902810b153a051a085c053064e04fc133826f27824124902830512320dd47678eaf056e1c5c35a91a1049e095c0ed810b030223140afc84d0dae1302085c1b9069e1c440858e93030a138c7498ac302be450432f897d104e10944c0410b833608ec0858db284af099c137815318ee31540678c3d1d16066a127c053064e0dd40c185cb064e0d3c388826704de3abc54e8372827f014c9e083271d9e04fc144824f005e436c7c393e500a63abc12b836f1645095e0298fcb02a6172c75793c11c6a066209fc0531f9604fc0a987cb1d5e0c9c3da89871b7e2a747da82570a8d1ed602983271b1a2a747da45458a8a2eba127cfcb02a63abc3da836f0e3235bc44e824e8f6b0c9c93c8e8d113a48c2357c2511f6a036c14441db8c8e076a182cbc5060919e64648d3c8ccb1bd412b8c548bab0fc493f417587e205d41bc42b78636058e069917c818f20e44624053818e0ca47f9816300a6031c1948fdb056e2d141d7d3731c510d467f58cbb0d5d0ade0b18053018e0ca47ed82b706a20d4c1d4c63522a50d46063816306521d5a0b1c053018e0ca41da8fdb07520ebc0b1853f036e0d446358df886a3031c194805302c614fc37a83b507520ebc0db8fdb10c23ed20b1c0c7076a0ca41d48b97075e014c7ed8bad21fe36dc0b183510c8a353c89d8d5d0295168e2e28fd28753031c0298329076a3f6c6fc8e4f00ba091c45d86f518d618cc9bc414b9b6e43fc2ce4053818e331406383291fb6014c0a58b9f04de0ed413583a91c2a06dc7da86f48753031c1948fdb00a6052c5cf92d0829737e406340df8d82037a029c0c7076a0ca4029917304d6326426286c110ae19ac1f583a502960ed41949173068e38d40f84353827e053c01c405386a6031c13480c7076a0ca40298bad07522f041238df88753031c7ed83b506a61c4c775832900a62eb436082bf1f7e2f3426785cb018a38d478393c318c5014e0f380c7076a0d4c3898eeb02c60ca4134826700a627ec5cd90ff0b96168c1d483eb1c6a3c1c0c945a39c263e8407486cd22d9014e77586c110ae229431986ad1f7e0fac1d2864909963cdc2698ac30b96014c71a84c102be221a239c4471b21100e5a281ba86a7031c1a981530c02418a1a9ce4f018d0cb65228708833f2a6c55d848d1561031e0cf80c7078641720cfc0c7033e417c196435188e60d4a196c3c31fe6052c11a87e1065a100c70d834780b23fe20cfc0c7033e09ac6a2830f0db2349a0cfc0c707861c4c2fe81e720be2f4405b819f15722ac45338a3715362a944d58abb0c5a14b424686ff21e1067e063905f07862f4405b87130bfa079c86c91152262287c392852d091a296c5428b19068e363c4e440c7818e0d440cf860d24521c6c619821b0b450d469b9887b14c1067e0cf81d3018e399430b9018833f21cc063819f0cca155405b891f0f6a269c1a8893110de4dac2ea86b50e321c5c1e48603129917561928a1f0e4a06844608ab8833f21cc05b87b5033e247c30092ad1796269c49883510cf24dac41085d50d6a1c641e4894da56a287a410c3510c0630cc96080d3016a0ab441080950c462f4a498c0b72265175633c936b055a208450f81a10ba919e65398a81234629ba0cfc873016e031c29b815325e219e406c80db010230f446d88c711120fcc0cf4679818e17140a98fd3201219e43238cd08b47087c81f85a290e7341442b86c1060619aa418c25322190fde2458f28818f031c1fb81d31cca088c187811b07e519be38b93610e310fde0638e6527763f62063c11b018d032e05b936c818f032c06383f7016e24c433787b5078220c4098872510e524c61e0826b25124a0418b939f1f263f84736482194e626045778a9b10422b9a063c0cb07ee253450386c104d618cc7df9245018e24c43ab494d87ee032c95686c10c0209ac7df84cf0189247e48f8aa492631bc468282b523a521be3928a668f6b1ed454243f787ee032a3dacab7162226540d087b48f3b329c53347818e4628c21aac35514a21bf452e43558dfe1c04585434794b61bfc58c41bf9ce60f8c7c38cca8197046c065832d06aa1e041a3834904de21bc08087130bee06fc3ce410197420402437cbc515c11e06196832b0de21bcc327843d086a3bf477a8df7011a03647ca91c486ab032c1968355068e1e0405b871310de1804498817d279a4b5a498c3490b964b72437c347065a4d3446b926d18c62e3c5e784208f0324c4065435581960cb437886f312621e04327886f129a) (ReplayFast.packedGroup 6 0x209c34d87048357053472693c10cca1bd42ab82b70e363d841b7822f03290526740824b13523ed46c192a7086e3bba031c867013e131412282810032454438180630c9e18d40a48ac3035505260b98de90b4a06aa031c06310ce027c2628019048a0a048a88703224606ac70b93c10b4a2b0c9a7937321ea1bcc0a48f6683571c0c390872322221c145598a6304be1bdc72d4149803a08bc951406380324f04433809f1d023e1c82e886f1b0648fc00e814903560784075807d00c521be8a8824510ce0a0404f87031f0e497497c8ac310c2217440284230e061c8486c87231c322a9a433c09f0032031431993c1088a1b0442b86ab0e2e0fa444a92b71b8a4cc2430caa90e11026e079809a8a8b0e2c4f74473871a49f21c4cdab0712085215cc38d0716227a04fc09f10c20a041b941758df21bdc489409f8502209c140809f05720064381886110ce23240ba88830c9e18d480887e1248e11348a087230e4244544628aa715662abc5318447196d05d6140809f0572091400c886110ce23248e7886f02ea0a0404f82b910c21c0c2a292470e461c8488a88c5154e2acc2398aae90df473c38183c7119e1c4c2b091410e421c8c4628705012a2a9c5598447180911ce246847282eb10fc21b85570ac64f0477786f50c6e3ed414481751df211347c38e2890d31bd498d856890cf0cbc9dc83e922561c641f3850f0c3214e488d92a721ca051c31a843f0fc10ae600c809f178a0314319843f086e3bbc37a92a718aa359416082b917a1095e02b825690c30064213809e904f1c848c1482197ea183474b47e5a23228d23e5c5f50f951f868328b4a8f9706dc47344278b8a109a2a8c5370b8a41b22a7c3b707d24b9c550409f848a0a043708281212a0a0404f8a8d048a0a0404f91510aa21be4295870910ba2014391854e8aa31c8c4f482d512dd027e3e58551039e006494487e107e20fa4389910d250218049d0808b0646027c49947e1839e2dcc8ce8f770de20c5c9408f930c9d1f2e2a881cf0e2648a430047b58c1a2d022a8c281048a1c0c9b185508dc31c0c9b14551850209148a887030dc22b0c2a846e1a2a2091414086e1251200649e082c51b4605cc3da85a51c3a4514300864f23ea1c4c78483c70de608fa3dac7030aa344448a082d521b1153e2a7855124d604d44b4842512d51abe37883710cd205ac35746e18032215c1f48c028d631bbc8e693468cd31bbc933459f9cc647c494e92bd0b3d197e21f80388adb10fc21b8a988a8b2f0c7ee8fed08222b62213cfbb234a05cc9169145086e193a1b4c5fd12b10a0689782808593478c86b4281803242c414086370db21932140c3df21621b646b782810c990b0e3068b3e8217066c2e581730321037e1df905c8033006412280df07164e4a06fc3850033006416180df10ee02da06fc0190216091406f924e85870b0c05b83150586042c00c80b7077e41749239289048a1314164872113b629645208a531342109c51242c3858600642fc8dc5003209141b442c385860312260d0c1058d0ed686f856c865b29fc43a8a7484f30f1482e410b8032042c2fe871310ee4d7c1dc80b7112e031431984451db210fc13c86bb24b238d481d814d03e1042e00c810b065a0dd618a80b6865b0f14062905d0585042e00c824506d202dc1df905d098a21ec897810b22a20dd4196870318fe2b0a196c6fb0e12130442e8721136e27144e0832d13490dd600c824506d2042c8a88905158e13021b4c0c501be093c5048c02865b14b4706410b8032042c05b83bf1ede091438189f522a209140858019016e0efc82e86fb0e1221744028721140a27fc4fc84252505042e12287032222006412280df90ee0efc31980c520ba1b04355831504fe037c08542d5826a0da487e870881bf0f6c5af401981be0c5400c426187b64432099d2230071006612280190e424e3200cc0df048a454400c8721225e0c6409982d504c226bc44985b1185a26f216ac721147622fc616426184be38e43d6879503e6484416a827d1326025457441338e4208544518c2c80330cb400c87211341006619683b501be454437d831f0e122174431885b0f5220f43d9880f0e42457c49f8893112226bc130825b026644bc18c89c5185a09f400c89bd21721ad422383c9237e1b82196c3b522a2097c260872114822554897809506ea0cb416a44c18df6219c71c44458d8219aa1dac245076a1c841228b3b13b6251c4ff8095225e42b450c827d17c90f0e78485a2878311e423f84c6876b1c844ce43758dee1bec52b434f87b6215a00cc27d10b61ecc431883d0cd23d342228018860b183487c4215869e16e44fb40df816e031406f82150c661b047df93ab099e1c4a06fc0df0b4a0c1405b80c5042a076c3818375182e2b0a06fc0b7018a085406f81dba746016c43440df86ea0c1405b8fab018a18cc122919b1c2e0ce493080df122a311483840df860a02dc3198375018a466c1228e170672498405b8305018a466c70b83751f56091438180df139e172c02a81da86eb02dc06280b705871b0416184111f7d0dce3918daa869f28342d889f8860b085405b8633060a17d49d58712860b02dc062843705871b046448fbe842b02dc0628215048a18cc8e986c11f7e133c38983c70732215a127c6c1049d08561228703016e031410a92892516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x475c2a2822f0dfa0f1414e8389088e1c4c9af85f913820e343028e2e88074a3421986510c9648c413686ae86831c2c170c685104a02940618fa323ae08bc2a2829d088e371c201935f0a2a12144e042839262261a061c0c309420292061c1e71f46030c2e5882507120a7411791d7014a0b342a284472782153c1708021006600dc31b8265066224c48cd815b08ae3b3c6c6930d1b26340c62881b90bee469c28b833d19721c4c1418e5d18090b864128fa3045e0a741c480c30a8a4f0437e84471382172c8eb80a505120b8421986850682100c28a848486834f04144843310e648142a7930d06824384327895505ca137c24c8e28868325a47da871101562462170c52b084625bc70c89c51006057435140c3814a030c89789d50c6209941368437253d030e4128fa307120a7411780a50a8a111c06180370c6e0994946833112620d0422b82e127a63144681833d2221030e41280a50a9e4f047d1854507120a748eb891f0512481443981b913c6100c28a89e90866279c34282590c8a1bd418e80c293d310dc21f895493c710e44f1422fa4264852061c825014a153c7d18389053a475c39091110e4a485406184470dfa287c27c8b4b13e204c431683430f5a1f9c41e822e93cf100c00c864f018a485431a89f10d36111c37e87350719278e39b85fb05ca2462170c9050b950a0e1988265014e0b84075828322f1271694582629383279c8f2438d871a49ea4d4c435007205ac8f1826287130a748eb83890b5a4852219c64b0c6a10ca2a2c545246e2ae24d3cbdd191a2f7482b8c1a934312e483a4987818a4a024aaceef12a925be21a8915087a25524b4c6331f6a1914055928088671944136843292ab00e40b59233240924c631b82650c9d247e37790df18a9244e6fa8892920b190c48948e78c0a4272412c3bd01490e361c692749047418414447bda0023cdc22b84190bd51b8e56e8b0b15fe209457746a3901e1612334c25f23fd178e7498c85120902967d180a507ba0a764f189fd070e2a5a052c0a50539174e3608857088a1c5c7df83f107d24cac28385e30c31029639080a4890f255431b93bc814b029414ecfa307ba475a052cfa3014a174c14e82c322210a762e98fa31fb2288434580a51f0e4f0450984590b5a111c37e83dd053a282c2e58d990db20c6c08291390e2e2e2c6c98603123d0a7629c8487266a0a74148831b020a2d722e9c0a51f46174c29f860d1ec2074c7dd915724b6378c0858c2b1b4648a420d858911d61a8a2e9c387014a3e8c9e08f871fb211641ee88e7109628b455c825f088e121c2e58d03209221bc533902b088a350c15689f0890f14e4498933519ce21cc14b80eb020a2d42142c9d50d1e44bc3408061050908be3de8486814b3e8c05283dd222102967d1838727823f641ee88e7236e2ae412f80c31b464dcc615817301d6299c33491f50ba62d5c371822f104627c48d184030a4a370c052875490474f049b98da301d630ac4b446e3a33e4c4486b8e9d0dc61eba2e9c4270b8a383a061c84b145a18142978e571022208c75c8dad033a122c0618a670642174c3168fa913e1030e19783e910de215c0614673a3e2398c7e18d6f0de219cc98e496ba05632b24b4c959020a4c524acc6c1088a1c5c2c393308efb04d4721877d15d525567cd906518b5253639b8018926314e449848e791ce267a228c4512095250637c86f7160924c64dc8aaa8ad3053462a926920fa15a4777904e923f11d471748698a723fb492484371dde21a2358d011239e192a27cc5390bea18cc95386b109f23bba48cd30d09c9245621a843d1ddd244e21f8557086e4052482d35d0335153e8e5854e91cf0e1c4d548c1933604d458048bf9b764a3a45dc9bb026a2502452c1a1142d12ce64084b28f6b48743da489f8642174a185c0590615224e12993a0912317ec62983768f6b186459f43dd87be461c7c593c10f6a0f722cfc17321620f7c2cf43dda43a2cfc4488f8b0c320cc45b983dc9123487459f8ecf0c31221e9ea8acc84c7098c0cb4545871a1512250cda3075d10ce902803885bf17ec29d843309420b7c271487387e24d42437c3e9216d1f1e3e38c61041a32ba3e3c205041231ca0d6c7c70359219e36088571dc20c3c1f941b18d82281c83586ef0362215a3e3c2c102a91dee3dc87c68947128c290877b0dde06c2430c03503751fa60e783c684af095c94047b5a3e2398c1444705812a123460346e18a6e20c2358c53917010eee21c83ba8d3717d4910441d8dde107229dc63f151d019629d80648b6f3a3c56144518b8a11421b8c3df06e111ce318920a83ef464489a41b183ee06c2201c47321cd0dbe30187e8856f16dc16a4281a3821c6a0edc3db27624dcc9b38cca83570aec9d181db1a66007c0118b4b03561bc42018fc08357148486484ac83534e9c6404149811a02442f74019a25e0062085c5f90f69027e77e938a8033006414082450dc1018e21b843f04963bbc7408fb5254d00664338019013e1c0c031935f251237141e2905d02924a0475e8f0103de042a0a4c32f07d22a8489581a90e323ddc0b18fe480c7027c14080630292193c46486b08293018c04f82811c9a0dcc031809f1c9a10dc21f8867098a00643818f6f02924f04163828122a2218442e884111923bbc0d5862b056e1c5c35a8723222a) (ReplayFast.packedGroup 6 0x8b4634903720263252116c57102061bc407d810d1a36035c1b685991a2e08e41198c6f25d22ec438a84051a320e8484886a482cb035c06a80cf1396344c3bf820101fe2f940418571020603ec0868d1b01da019c01e882f1a3a189411693850e721cfc3b2874d0f120bcc1e69045218e059464a81c318d20e9c7c0482f8b1a266468b422d8c4a08b2081c1030dc50c262748d188207033c06b882f01aa272c0828b59007a24d468e882f01f6043468d8625270a1cec39f87410e8a1e244009045192a0c2468a8103096e12ec510410381f6043468d80ed01a63a4404c8519186a13a40814309820a2d6449a8d1d007a03ec9c2874110021cec3a2810d1a36189441780d3097e3c7440e8e9106110d2e1a58c3494c32eac64a4935820a033c06b882f01aa24d468b80ff138e272e7238cc6938f2f945ac810d1a3613ac07d80ed112e1e1c3fd89c71a2a272c28c9045096e12ec52ecc9514433dcc68c49cb821a189c68d49c789d612fc28d49998ae2163c0028c68926b20bc06b858d192520be0868d1b1a3e20bc3108836905f347c07f8be5105e20de0848cc6905f1dfc101810d1a3613b407d80ed01ae225c3fd882f0a3212dc25d84bf1a32345441b8ca2912f03ec52c400980124e1241bc5cd0c111b8e07f8be48c4737cc68c40fb821a346c07d8d1d08fe1dfa184cc3502070d2c68c40fb821a346c07d8d2109021dfa07dc6e3021a346c06b883700d621b433885710b1a0c247f58d1f01f6040c5f98be5198e188c3a1860b9056182a41bc717021a346c3718f231a2a11d43bfc10516b11b8e0868105080119a60ff8629831231a2311ce91031a30d22ebc479090611b468a8d2100d6345a1a5c1c3038e325408f834a898f1c5468944c3830631a21fbc3a51a190d862c78c6886132d6468d840108ea374c68a42d3a1b60c220f9c7e90c1a45a20eac6f110ae0e848e940039a820c540018aef03aa024c33485fb0872139449a86dd090d07560298a210cd2000c577897315121b8c4e585d714ba4c4c39b8b0b04b20df471c83f70f5a489c58e4003912e272c2eb8a5d1c721b8c4cc89cb1632025456e8a610cd21eb43d387af0fea38dc3bf88370986131c245842303aa188c31481f30b46000a0f9c9cb0dc6266453087ad0fea131c21181f3012a0cec334893502a205047da864f04b20b4c1388ec50492111475489c71639000e4e58999012a12dc58c800316960d8405a909316262c740b190268c5304c40e28b4b0b462c4c75c8b0a83ab07540988b4b0b462c4c58586050b5a18a2530cb190a2a2b724e3c2ad151119a6334889780a62882334caff0dc626644e585d714ba0c7c44b8b0b1afe19a244bc93518fd1b8e43b8aff0dc62c7458c8a2d15de0efc82e8b1323462b72371c8771396014c5108a2d0bae29741a78e390f5e202c44b86e28baf24d41ee43f793320fdc211843915fe35ec33d43f7933203141e9825916263a9c0d0852f0f4e3e9471b82ab07ee175a1acc9c706b1296639e91b894af256c09a8a4a9367280412f89b2813735c48148d6b01362fea4ebc38b13ad294e1be938e948b179c9824a4181e242fa473c501245504be37786f1025d22be29788e6810f021c7a2435b98ea0d6c4574a35838e2fea45dc8bb133d28b61df8dc293ef02941c589f686cf0c7c13e83671c71281e7d18a069423096400c4a099d6238e2503cacb15a120d615688351d55280e12f87a288d311a44f3431186222d4c23f846516a127ee05289f7947e0df44fe49f184da099401c49e982223a224f3cb7f00f5273e05289ce8b6b16d46ca49e39dc60ec24e2c3c722ee0ec24e0c2491dd1107e42b841e8e3b3c1c7bd864e883f024438e8411083e192c38d86950a0e456c029925d0c2638a238ec4af116e142438e49a981fa3f7a4c3c06d011213c43a8496f80c2255602d9280922f022c04884e090b32c4c13e8a5485bb091c42c891712aa0b744b78e23277e191438980530d820f6c35585f91cd644f4256496f90ae255216ec5ff12aa1c4c16e885692d332ec7b186de909b0d647b1884c92ab13149264917a05a236426248598d2a40b464c84c522d63d2c42c84411ca239aa205cfc10de2148216fc2650bf60b7c832840a91c3014c4ee453b8dba1392251c4a30c660aec870853b1dc63f045a28db70de9164e2c98df490e7035406983f290db19c48174825a28a193a40ec4e9097221b23abce4d186e3e4a357c10701f6137a351c3a3201d15a60738f2a8a8b1f3474a44f78eca1f642bf84f716c6428a295c04300f64dd407a8cc8893322746fa446786b24f7c42644338902119c5bc440382c6369a1dac0d51e850e263ab826b1fc10dae59089a708d22f1a1a0c05711210ae668b84f71a3d029606180a4853b0374018845b09aa023c49a891711f60b8447040a5853a02947d182b885c3207449c42b985724ebc455429d814a0a7400e802f062a2ce214ec0a501ba036c06c80cf18160a741ef91f0853b029400e802f062a09c406e80d9019e036c60580910062023414e83df0f6a1abc8f68f9522490a7605280d904961ed2052c0a501873e8c02940a5814a128414e8631014a0d04325908f04da4a3417080c30d020e2420183b51ece0dac7324403a11e172c2fe85688713121c2e589a886831a3c14e42e1a16a0a7641280a501860b8420184230682)) (q (ReplayFast.packedGroup 6 0x9340748dd321ba260c12f89f48233103c02b8649049a03a417f9032808f00a402f840f0882371c0e180fb192a3c8c0c681830316347c3e38b5918d2331c07a8119008e192412485890d02473a023c74901ea019c2ff8085096e015c6718c87008e01ac5f28d2309ae3f9c12684ef05d6033207dc02900be103c220811f02fe347407d818102b503ee0468fb5081e3bd463185890ad203ea0bfc0570052017c207808d023e3ed40b285a502fe073486b8f8118c637e20e6c02900be103c22081818bfe077a0bfcf790331059608f81d72196046c86b40298262152c0b28d1b005234742b98d1702fe31a40c085f316b203dc304840f0b26054c0a6819913f225ec112860b0b76206440f87650e7e40dc8dc93371c560732305c5710af2114c2858d1e8b2715cc68b8609081e15942af81651a3617cc5ac80f7005234740bf8c690302189430d8cc71a3e142c91684530ae2182c64a90371bfa1cfc8dc933717ca338c04585930cf9182e02f808d03ae047c54a90688c1317cc5ac81651a3600a468e85731a2e05fc63481810a9634547f693750e721d9430586250bda331c2b886088c174dd43a088010e7e207c2dd881d0ae2188a2f9c0571e91060602b847108fe34545ac805f1bb505fe0148d1d02ca346c0bf847f03022d620bfc0291a3a059468d85731a2e182c68f861b029a06042f98b5902fe37ca305cf211fda381a2f9cd191a3e3ecc56990ff25ed05fe0148d1d02ca346c23f85731a2e152c2b885991a3e186c2dd817f1032182c6634573805234740b28d1b0ae617cc312817f198d15ce2b9853700523762304d037175232522f9c5730ae200a468e81651a3611942a585bb0302207c6fd8b588ae700a468e81651a3611940988a070aee15ec2b98d1f18d2054c0a6817f04423cc4663862511ee27e44bd85f30bea21a22f9cad310de434c53545ed8c4a186c6638d1f0a1637921d3cc9502fe40dc6344029805212dc2e283a68053059468d85631a2a16fc2a585c5031a2d6402193750e761f4401484291a2e102431145bf88ea06345ac43a78ac634540b28d1b0a9616fc68b818d1be62d6468c847500864dd425c8409074d16fe2b18d1502ca346c2a5805708ba101c0a6818d174a2d645f2804326ea12fc1d3d0670e75059602b8165074e34542df8d1908123c446d38d171a3e17b40c688b90b8a281c2bf84c28bdb347c68b854b1a3a117c2bb8c43140e442c66345bf82ca14ae02b919489574e0c2de43a782ca015c7888d170ac634742b2805f22de0ed46d38e851a3e34642bb87131fd22f94195834b9bb62d62193c6dd169d05960b280651a3a10e468a8ee51fda14dc193432b88da0ca677391b882cb12dc2b18d15031a2d642a5818b0b8a331c0b2847b11723484347933e864f373468b845f140e15ec2bb8c691a3e08848d7416581ea010c03d87390e761d943e880290852345c202801509fe114c2b88591108a31a2081c0f3181a026207ec18718d1012625f804881f73dac6fc81b880af1b8c0b28d1f0212331c101810d1a36188427680fb01da03f428c87fd0f1208ac0818c350212331c02b80d30386071c53040fd821a346c25f80fd1a29040e0868d1b02ca347c0848cc70c4213b407d80ed008a072c1a58d1501fa46d404c40fd80ae043468d80d7096e12ec6518d1880af173419383a7192a015c5f281c7106d015e0b281030de617341d385ed0bee1c4483b85f3192a0c9c0e180cf01fa331c0e28c350242015c9ae8cfd06920ca477a832b0956095a1d3c6e302060c9c0e18f271a2604ac06981b9074e34340b28d1f041e043468d84ed01da04145ac8067112e4f8a193c327106d0d2e25f91b51e390c9e0b28d1f0406043468d862101da08ac0b28d1f0406043468d862109da3612116c82b0c11059607d810d1a3608b40b28d15020a2d64295873b0e8a0c9c78e86e2864f1b8c0b28d1501f60434116810516b214ac39c87cd0696331c0818d1b01a6071c1938c951a3204ac0dd836d8b9a3a521a5c1c302ca34540868d1b020a2d647a886e282cb05943bf4233840207fc6898f8f18d10596116807702ca08cc0cc432783960d2a11cd1c3192908ce1168cc700ee08ca0b2c077045a331c0b2819b04673c8c68b80ff138d0596081816501a6049c0be83271f1e344c1168cc7019e017c0c18eef1a3a08cc0e1843719d508ce100810d1a363c643c388970dc508b606780d701aa391a0b2c103021a346c2b881651a2a04145ac93750e721cfc3a087d90eca1f343c488011772345c2c685991a3a31a411c90371a2632549bb820b025630d41168cc7175217342f38e951a3108b631290c7103a070c8628d1882cb15c40868d1b02ca032427584e91a2e346479185991a3a31a408280d701aa033c4e58b59021a346c312822d0e721cfc3b28789108a40dc863810f24e63252116cb5901f646e437141658ae2040c0868d1b02ca08b468e858d0b1e345c634810516b220bc6fd8cc71bfa40dc64a82331e4d08b608285a502ca15c408180fb021a346c0698b59045a331c31286a518d20db409385991eea345c02f8dfb0f12207c2df85bb0e06152c49a81fd192a328435149359e32070c029815a8d4b043468d85a5045a331c11c876f100241ea11cc571020640dc8558c94845b15c408180fb01ae034c06a8def17ca46e439c87d90eca) (q (ReplayFast.packedGroup 6 0x35447f340119fce2f94079818b0822345c2758571001230d402a8441096e145c68e8011030a331c7488eb7145500462b88d170122002402b8c690b42312c0ca85070d7e0bac008904304163254689901f125209d43564517801230d40c78189198e31a474881ff027a1d0a0c5c4110a2215c468b8009186a11942008d1d00aa40f40c785c508822f946638189096e3a4463487470ed24ae2023c057008e182c0ee404780ae347c0c58f79008d062e20885051be6015c3148dd70b9a17840c585271a35062e2b88009186a015c28884ed031631a409f85170c4214543118cc717ca07647c9418b801216440c58fcf00aa1102314cdf30ae2141402b84b70992134468d8be501e613b43118c691ef2062a311c083001230d402b8111041a39bc91e82eb0ece2ef43a28e91198d011e5ac860b1be615c40048c35007e325431184b70992134468d818b17ca03cc63481c9008e0262311cfeb082214146f990410c72375c83b868f1235182e02b8d011a3a11fc68d84c91b4d18262cc8df2840f002461a81c902261ce43b88207034917ce0048c35192a07245ac8d151ea2346c27e8e0a840f08241038d1f1a26141c71945bfa1fe2d940e0459f801230d40e580f118d207fc2cf84b71d221fbc3a487891e35167e63485890b27015c7888da7258d16260ff8009186a072c02b92b90ece1da43a287871d2212dc6d38a411a3d15a60048c35099a15545f287470e921d1404180f10ed21e242c48c950ad206247048c690ae24ae22c4c0f1001230d40e581fd1e3641122b4c009186a15a410e85e7235e15c42c78573a57231a22b4cd1700da002461a80571a3e0ae4101834b0e9e48f41758c6904323a12252c009186a07140898d1d094a3c2c5ac84c31a2915560048c35096e1334277ce9117c90e4602b8e8509fa002461a87751e06397c17e83908987104402a90a0894b002461a81fd1e32346c1fc80f525ca1d7468f8d151e42373c68b85cd08da470a24ac5cd1b9d0fe6112800907f1034608880d0874f464c89b8f0a86db31a408890a2869b173c64f434b8aee15fc3148d1c86933c1c3264309896e12ec220805b17c909360048c350442085c10e8c69198e32540e2891c83db063c5ac41e59fbe00620efd3751d962072021c043270907767bc8b5883af340468f41cd9ba22d620d3c4b709a20c2428c403d81de46e401e873f1a3e1e245c6418b9a362d6423f84010b2234720c1c2050eca1dc43a68e7f20360bac1e78357071e0fcc68941819bae166a0bfd1b901de3aea0b2cb5923722d3c74c8be4827b1f643b28449002a058201ec0f9007a46e439d873f0e8a1e2404c9023208a12dc52e412381f21fec39e91b9266e2f9474c8ce2808f3e3481b40298a161aec10e8d1906da1862004c0470246011c0c68b590052002468a813d02fe059423d85bf1172348468d86930b8e4cfa0bfc0091a2a015c25b8ba517ca12fc02f8d1a82cb011c01485c7031a2d6407a80091a2a42d483a8bcf080e345a0a1cda7096e10aa09ec047031a2d640048d15038604f468d81431ea22f9209ec047031a2d6407a813d028707b40f78712827b002468a8047031a2d6402181c30052015c5f2805f01321d1c39e8ec92372348445c86931e223fac2ff84e280bf015c25b84bd22de0ed47428d188053011c014818318d206345ac818b198e172c0048d1500be11ec2df88b91a42346c2c69120823f0d24844405f808603d42b8805700f61ce439d87410fb21d943e88801108a005421584b700be346c7888da71a2e0ae479a405f905e21ac68f40478012345468e85f316b211e4014870d1586015c462859f11aa249a004c0470052002433a8d1c808f00a40048fa30b9500260238d1700ae15c4004818d16b2017c0c58183198e31a40028d1b26e6149a02fc571008e345c5ac805f023e346a091c18b198d047e5ac84d717ca132468c811d8652046623780fb8dba348202fc0090ae2011c68b805f198e0014261405f831600262b880fb008e345c01480571a3a04645ac846d023a12dc08f8dfd0246346c275800901ee331c02f87dd0fc61fec3a085192372186c5f28d1f03ca38f410b811b0475017e07d80471a2e017c014805725d2346477e863702ca0e9a004c4eb08da28ac3fd87dd0e7a0024224412389ae13245f2832b1a3104760238d1708da00a402b92ab0822346419592e917ca1f7c5d38f9303ba1e2466381c3192a4b940fe8d1f1e32369c68d411980be015c6ed40fb808e048c08e80fb023245148ed411f8e7e11b46fd91b91a36135c5f24119823a31a408f8c9501f615c481b87670e8a00a470b84b7008e345c0c5818d198e2d6407a80051a36135c7b88be481f700a408e8c69008e345c02f80fb1a3a172c8f186430e1503ee02b857b140e11b41a5404780be00a42078441096e03ec64a8047023200cc087811d18d204f431891e2827b08142078feb08ae11549168edb094a34642b880e909ce347c81b85cf0ece1dcc3f581a7092a0e3c16588b08233046402f840f0882015c675931f1dea318c2aa834d14921c4434793a88233017c2078441005e023c01680dd09aa2f1465e8d0d19d6114c6908691023615547ed878d016e0b82023c05f081e011c017802d09aa32f43478d20808f04f4014805f081e110401c8fb5008e17fc6e38119081e050c6718d1d00ae) (ReplayFast.packedGroup 6 0x30630e8009186a101420884171a2a345c2a6845f0aee0302068c057008e2f940388d1f099a13f468e8009186a4b7c6548dd7095a076468a8d17080a331c2a6845f188501c626680910bce087452286d5006a008c31f8e6701661b147d640479a3a002461a80570126011c66381cb0996015468f84fd01a232542f3821d1b9e3a1468a854d00e231a40888bd9096e4a4435d40718bce13f42df81c109620afc03840d1808e331c2658d1f001230d40e580551a3a044c0fe83f904420e443af8f0b094a34543c28dcf0ee631b2023cd1d0122002461a80d116b203bc0238d1708da46e40968c9503921d741038055092a3452096c0d116b234740238d1708da46e439f881f0916152c68f8009186a179c0968dcf1bce34542b8854d26f904b624580d10a96347c2f38047042e141c02a81c31b6e4b8c7004047891603442a58d1f16b234740048047192a179c7038196808f105c0778009186a07243ae84a9008e3452068c0d1099203440048c3500aa070c0e48c95042206146f9812d218a1acc0dd412d9fd637cc0488033003e04b4095859d0c764f2a068c009085a345426180d0885b345c68e818518d2117c68b8407001230d42bd86391a56032491e87670fa210b231cc54d26fe1f7a313d2ef1bfe464a068cd171a3a002461a8d1b00aa070c0e48c95030a31a43138d1f0c360342313c5e70a0e3dfc70040d189d6083406844cb8916152c0048c35008a347402b80f10406072c30e8f2d00aa08ac25b84c30f0e34543ee91930996345a264c057099613244ea8fea8a972d64077820e8a2f015c26684cb8a0a149a25fc0f501e22d64234cf0117c90f5607781ec841f347468c8009186a2d6401f820f1a36186c2768c1c8473002461a8213043208e4663420f9a3a2d6402b84fd0a4e13f40048c35007e015c25b84cd099613245f28d1508f201ec0bf87390386072c0e487c50eca331c64a92ef177a432c63482eb07ea0ff47c08d13071e083c1e842479dce01ea0d1c1a300aa091c69083d516b211bc68b912f1ba90f566e88054855706242cf42478dba01520d1c05501f6004c02a8dd11699004e02a81cd00aa002461a80452372213c39c873b0f8a1f643b287711ce2091c64a86470db6002461a811300ae004c8168e7b05f20e3c3558e8503f6068a123c4d5048e1b6c009cd230d0a191c33593231a32004c68b867f1ba9004e2068012848f0b340308259001230d4155902d1cf6091c7fd82f90c8e0e3c6898d771a3e12fc09b82d10f421eac8af89e907aa31a42348d22897f002461a810f02223bf463486ab08d3086400342758822427c6eb41dd830a331a024c465008e345a014c44916b1005600a818f198e062463481ff1a36002461a8f230a96347c6f986211a3212ec3f740159a3603cc68a8f511e3a2d643a48789002a11c468e818f0312331c63486271239005668d8d151e3a1d0c3e68f5116b212fc0048c35008a024c00a8d1d0092345c2a58df3140e346426f818f1d2a2afc4bc860503e200a468f40499e3a1d1c3e984bf080e10aa00acf1d0e8e1d7c079854d1e16005402440559a3603cc0048c35008a09d468e80551a2a11c42a68f1d00921d1c00a866c80ab09d468e8d1b001230d4022805700aa346425d84e9020611fc0ee405588d2103c13a8d1d1a36002461a8045008e145c68f861b09da040c60e84b716b2375c02a909e8a2f11a413a80090a2e18240ca451788d2011c207805703ba12a60488009186a01148dc817f096e375c52285cd040e3252234c2751a3a346c0798009186a01140498d1708ca13ac08184b70976346404884110a2e331c31c8a45265e22dc64a85cd09522d641038468895312a420f46399a36345c2758d1d08ca347c30d8c1d0a3e2d643fb84f70b430614634451789d6002461a804508ca040c25d8d19096e03cc3128f5b0ffa1e241159045040632545228d1e84eb346c0798009186a011413a85170ae2152c68b85a11a2a063c0028cc70312346463484bb25723e3404c45a189d616822a5c0f3001230d4022858d0b22347c634818b02221d9c3a28e711e3a026409c8d15096e152c02a8f0e8a2f09d468d80f3001230d402285171a2e37cc68c84bb09d202643a1874b0f9a200428e8639031e3c8c66386211a3d18e66f98d191a36345474a85cd0c16347c3108629831e331a305d0030a16243430c45179a36002461a804509d6145c68a85a1897e1174081451784ea112602b8f7884eb346c0048c35008a2d647a88d1504ea46e40bf87390e8212dc25d87711002346404880051be6345c2248d1f0d764cbc64a85cd22c6081c663444990d613dc07e8cc684eb346c5ac8f511a2a03cc2008481008e3c8c6908d191a3e408c3a387690316473c0f4c693081e47642e5418b801230d42b88591272231a201ec03d00ae002413a403d8b8a3f9a002c4110ae2002461a8005008e34042c88d1f18d2083491e87671bfa1d1439f91b916b201540c78cc70b8a07a47484005800a346c008c4c90a5500160028b590b8a0042002c0f30316345c2758009186a01142b8807b0e721f642248015000a31a42c78d1f007a145c663403d801230d40e586210079145e2b88d17031603cc0048c35008a01ec27587390fb2112400a80fd000b37ec6fe8009186a015c00293772146331c6898d1f05fa1afa13ac4d11f26)))) (q (q (ReplayFast.packedGroup 6 0x44c2fc86190446344c73e903b1a19017e2958d1b09d6001468a840700da017c0498603007a331c07c8009186a013424593751f121ce43ec877117721bf435d8c95010a044c0fe81c510aa069478187271b5a14bc190862f1c61024e01e8cc70a56346c07c80051a2a347c1018621010608ac0e18f8516b211d4091886a81071e0c0248047000a34543c3873d26ea2d643ee8d1f00e30d2c5dc405f800a345422e8046807b00f45f2805f09fa1334705405f9a36017c023801700e203f203fc4b7207501c6275801700be01fc0028d1500e22d649ba87390eca1cf407b806700ae428c68f86bb0d7e32541758085040a1d4203fc009186a044407e4071831e005a02fc0051a2a005c024873926ea07b2024c571000a345400b87d90eca2ee468b858d0316347a01ec017031e00f42b880930106001468a8017001230d402b8b5901de01240e48c9500be141420b858d0b222ef468f8c6905d6062c088820d1bfa39bc39f84fb1d92348c7108d2080bf2d642b880051a2a005c0048c351a2e22e44f387390fb21d9479a80c9057248f41b0404996b203bc0048c35000a34540268055009222e402f817e8093015401e8009186a001468a804d002e41542c684b71a3e02647c6818a807b001400b818f007a37cc45c403d8012005c0028c35007a32540e4818f16b23454026817f096e17ca01ec083002e002461a818718d2044417a8d1f041a00f474182eb1be6345c15c857f07aa39ba01ec017030e31a417a8d1f001230d408880051a2a346c01e80479be6345a01ec45d09d60046851857f0ede1f8c79a4005802e002461a803d17ca00146f98d170022346c02a80f3039607246638c95031e2d6420089e70e72061c63484f705ea347a01ec05b00ae1344058904d08224d7c22040178012011c5f2807f009e00f400b8d1509a209d200bc049038600f420b850500fe005c64a80711a3e08240048c350226011c5f28d1d1e161d6c3b2877125de069463485cd095a133468d8bb503b901260238be500fe013c0388d1f002e325468e8009186a015c05884cd09a230bc68d8d1508e2186c2a680490b7617042b885790e0631a42da8185038a331a024c009186a044c40d88191ce21d9478592ef038a02aa01ec04717ca01fc02780711a3e34740048c3500ae345c2bb803d016212dc26684d11a3634545dc937b1b7900f60388d1f1a3a345c2bb807f001230d400b8c950226011c5f281c3074e345401e84c31a360124503407f80e2347c0238be51a3a122c5ac820f018203d468d8cc7099a145c1a38d1708da3af42bb8009186a456400c8d150a9a12ac8c94071801230d40238be51a3a01c425b84cd09a2346c68a807f16b24dd439d87d11b7a345c304819680ff01c40238be509a234542668d1b096e34740048c3500fe345c6de87cf0fa61f643fd92eb145602ae0ee8c6880ff01c40238be5016a02ac03f40b5808e2f9403884d11a2a133468d84b700ae02d405781c301723af466340b5801230d468e854d009a11c40278b5926ea1cec3e8843080e3141c0048c35002e3254089804717ca347402b80711a2a02ec05a80b32532070c0118b591e161d74256875b017a173478f40bb801230d40388d15009a141c00b8c95022602140238be51a3a015c16680bb0046013c02c84ad116e2d6467185cd0d2e019c23c91c3198e1afc17582b51a1a0904157879b0e7a1cac9ba84071a36145c68b40bb80e234540238be500ae02c40e180b9198e07ac6e240b9801230d468e8017192a044c785875f03fa2ed468d839104420fe2038c04717ca015c82688951b8a3e4a00bc04717ca024402b80b91a3e141c2f3821d01d6005c0e190c5037a007c01a812b015e407c4728dcb11f9005e0388d1b1a3a011c5f280b91a3e141c2f38ca91a2a11c40048c350a9a013410e8057012203ac05d8c6902223c2c3ad87630f2e1f643eb92eb1a2e375c9e584b70852005c068863d03b2331c3128f3881a31a5c175838f057e0ac468640bb8172347c0238be525c648bc0238be50172347c97181d9198e07842f381c1024a141c6548d15043a015c04880eb00e2346c68e804f017612dc068901f057e06b46e587c281a311c40048c350a9a013420284170852345c3e987fb145502ee0238be5009e02e468f85e703820494283821d0122015c94c84b10d8a2c7a05cc0711a36011c5f28d1d0c3602e405d81d9198e080c07c822b0f1620040688d15009221aa068c0f90c36080c115878b100211c443540bb8172011c5f2848b00e2346c0608d1d0c36002461a8f8509a23454617854d130902e60238be5091601c468d80c11a3a186c2768009186a070c7c284b709a23454026854d08e202e428c87fb0fa610c205cc0711a3634740238be50386122c0608f8509a234542388009186a013425b8e930c3613b40ce80bb017203e4663818505b63a646348d0d19c615e4120813f0a660742060cb5901ee083a038c04717ca122c02b84cd00e2347c06885e10182070c7c28b59041e03d46638f652195030606885e900ae011c5f280711a3e133468e80c1243e08447c29159198e2d645db8d14818303442f08057008e2f942668e85018202c4849801f1f6206e2060c0d100ae011c5f280711a3e133427e8d1d0122122c0ec81af198e0304257812d16b203d4107412d809e4a6401c82ff0c81) (ReplayFast.packedGroup 6 0xf468a84771a4221b42cc81948017005468f82250026002c0238d1a8017002c69180151a3a004c2eb8b590086374468a40438016348c00a8d1d0026175c5ac8d1f08be11dc68b8d211e0221b45f285710b32162463440138016348c0098d130402005468e8d1f000a34640448009186a015c0418b59007e03d49c280990e7e0bcc3c48fe50086093410e8be50c4a325416d8d1b038a1d747638d148107002c691805700861d4c5f240438db601c2005c0131a2608040028d190112002461a82f7001634540218be5008a03c40388083039a026603380988107002461a804317ca072c078800b1a2a004c68982f70402005468e8d1f000a3464044808316b2019c23687511a2e35647908c688107010c5f28071001230d40e5800b1a2a3c140d140438016345400a8d1f044a015c0218047010502663bb93848087002c68a80131a260bdc00a8d1d1a3e08940048057007a345c03680430107346c2808276808708040028d190112015c07c8625268239e440081c3034e3e4a005c0131a260bdc10080151a3a001468c8089001230d42a6804316b2020c0058469012f12f45ec4083800a346404480151a3a004c689820105ee010c5ac8009186a3c045f280f1097a01fe9c0874e8087019c23c80f50eee010a009c015044a00240cd8009186a005468e80131a2a153468f80051a32015c03f8d23189a372c5f2808d097a2f640898c9480ff002461a80131a2a013468f822300ae01fc2808e451a1a08940028d1905e236d4046808b192a07c44038be510e212f429a401380fe073468f822300ae01fc2808e451a1a005468e80051a3202240048c3501ea004c23685d71a2e348c7928f2105e215c490c8c68802703d40048c35007e347c111805700fe140472293850e761d140418be50396025c167801301f5020e0458db480ff005468e8d1f000a34640048c3500ae346c03880f90c4a2f940458dcb1a4601fc5ac803f03be11fc9c28d150e721d0402d87971002069c059903b068e0b346868ce304821e3a03fc07108d1011e68e800908e2119468a8d17007b3c840ca40159a3e005401e804700e211a42004047807a347c00a8d17008e345423080fa808f347c28080570a4e00f400a8d1709ae2f94155811916b100f668f8009186a015c023808316b200fc07a807b0e761d1401e85010a4e12dc26b84ee807b002461a8d1f01062d6401f80f500f61d0440087390ee21d9439e8047000a346400a8d1709e201b40448d1b00e22f9402d803d18d204440ff8e870e9a01fc10e8223192a344c1e78f02807b347c023807117ca016c0458d1b007a281c00a8d17000a3464278840d001230d40418b59007e03d403d87390fb2112c37e874110021cf403685a50112015c110807f03fa08cc1008c951a2604946e58d231d46197401c823d0e4e045408b88170a6101fe04580051a3213c4036808900ae1d3417580eb0a1e348c0438d0d00fe146a041c449008d01c60048c3503960152023c4bf008d01267808b58808f012428080051a32005468b84f1081a345402387850ece1cec0048c35009a01b4044805700f62d64334874f05d6062463481111d0e01c404580eb11ce08746898c95079a3a7a038c049001230d468a804d000a346400a8d17081a011c39d807b16b2017e0c4859f17c901260028d19002a345c2068d15008e1fe468d80f91985011e3e88009186a01340028d1900ae011c0a18d1a808f1f4425c842a807b005468b80051a32002461a85710b1e4ba404c8c68802b089480190b5007a163428584530832008c02b8009002e3c8c2e58b4b268e381c30c80b1032208745f28807002900f602b8009002e3c8c00284df09ba17dc7039398802f1634285852708a6400c30585f720f242d42e54005802e001402481d6800b011c5f2803d198e002461a81cb00aa001468a804d002e14ac25b856916b222e40bf4049807a331c0238be5001230d40e5805509fa005c02b8df303161d9c3a285550a4d011e01e8cc7016a347c101805f099a346c05a84d3000a345404181c3008e012439c937516b24c3c749404780e2011a05ac0711a2e340400b4083807a331c07c8d1f0106188411540ab80d2024e0338c69010b06245ac4071807a331c02f84cd1a3612dc0028d150156325404281fd016a02e403880930122015c17580eb0446344c17b82f31a461a9c16d8d89058902e6004803d198e02ac64a81fd010a01c4049805f099a346c26984b7000a34540488057166207d41dc80b505d603ac1118d1305ee0bcc69186a71b8102d622e84eb00da03e476940ab80be134c900809300ae0244038821d01d6179c862863d003e02bc1f581b280e3017c2668d1b000a345422e84eb007a331c07c84b71a3e020c1018621045614640e187fb02461f740388b588127017c2668d1b000a345422e84eb007a331c07c84b7001230d4283849b1a3e020c1018621045614640e181c50fee325427b90ff18d1017e01e8cc7000a34540048c3500ae14ac68d80f900be039c27385071a3e020c10186210456070c0e28f85016232545ac801f26ea06ec39c85cd0459017e2958d1b007a331c0028d15002e002461a809300be15c42c6858f1a2e31a4275845d1e6a02666ff92b880bf011c02f8b5925323e140e1804f0a56346c275806d012600f466380f9001230d435d8c950f32)) (q (ReplayFast.packedGroup 6 0xb9468e8d0d19c615ec00082411e29003e1028009186a044468b800b198e001468c800f0ece1da43b98987034a0bac2e78d1f042e37bc2878d2305e20b6c686400f840a14440048c350222001468c8d1709e201b40058cc7011248f4851857b1a3e347410b818f16b2100401f807b1eca060c39c400b801230d402b800b0406003c68d807101f218845f280131a2a005425b8f93038608ac3c38769007a345c023836c807b003c68d807117ca004c68a8057002a12dc7c9805b01660f140028d19081e3dbc1844015801e01c45f2801500ce012200ac00b001e346c31080f9000a3464279820301121ccc007807117ca004c68a805b0116002c68d862101f2001468c84f30406180c02b82eb002a31a401e80470086348c1788d0d16da070c28e91bb0455011e0078d1b1a2e011c20084650109011e0028d19081a1cf43ee800f1a3603e40048c3518de02d490d8b588087103c76d806b0a1a2b3c33b80eb0b22165c5ce86f502f605dc8478ee304920ce201ec00f00e22f940098d1500b6022c0058d1b0c4203e41018603000a002461a80570f0e08ac0e181c5015e136c64a82db05ca049487f809f1a8e17aa00ac009186a04440098d15001e01c45f2800b1a36188407c80051a3213cc101851d0ff61ffc3fe876910661e2495c90a3045615c468b81c31e56473c5b6850d0ca6348c45886b88027003c0388be50016346c31080051a32077c024400f808e00540098d150016080c0028d19001230d401e804317ca03c425e8e9100fe1d1c3a186050ed2003c95c80928087011c00a80130016080c0028d19001230d40218d17097e261c041876900bd010e0218047002a001468c800b09e6080c0448057012e16440c58c691bfa01a404c80cc810700540048c3500263454026800b0406001468c84bf130e1f7439e80bc807b010c01e8047002a001468c80131a2a10240048c35009a002c279820301722f9405d8d17097e261c04187dd0e7a1fac2488425017b01ec97480b516b102ee0028d1909e6015c04b818b0ece1fac00684908173102425e8e912366124204bcdcd0832008c01a8f1109b21c4c0f08cb31f6202ba041c015000a346400584f30406022403684bf0e9d010e01e8047000a34640098d150812002c0048c35192a173c8b187750ef21da43f88bb3096e10948e18b59031231a42c99036807b002461a80131a2a013400580051a32010c64a8113038a173c01e813880ff12f43f7405f917206241a585728087004c68a80051a32002461a804301ce08646348111012e2f9404c8009186a044400a80051a32002c27982030c06022473785710afe345c0e984588087011c00a8009186a004c68a804d000a346400584f304060224041804300fe2f9404c805f16b2019c3a8873d0ed201ec76488b91a4213fc0c5845901571a4c2e5409981ea012203fc047002a004c68a80051a32002c27982030112002461a80f1097a02ac03f40439a2a001468c8009186a015c5a588e903762cdc00f810f0162010a041c08d00be070c0098d1516b2020c04c405f808e3c0402f4047800a34640098d15001608940048c3500ae34742a680b9192a023405d85cd008e086487f81c125aa0ee405e845f1a2e13fc07583b5161e16fa05ec00b1a3a187456240bb9a3a02f440c8009186a001468c800b0026345405c8c9509e6153430e840900ae011c05f86070b7620b422f87eb017502fe10c8603000a15c42bb90051a2e13fc6e684590832402c89491df0d5102f60028d190026345400584f30812015c3ec87cd232602ee248800d1a2d02e608981c50b9e3c2c01eccab22c5005602b80150ae200f45ac80b51852345a05ac34b001500f60098d15007a020e23d80fa807b004c03b80150ae20bac0048d150016089402b80831a2e13fc6e6803101d600f40c84083817e001468c84f308863e2436d823101f500f60028d1904324bdc11c4015817e002461a80131a2a01340028d19007a31a400a8b59010602d468b88b9048d02d6175805709fe16446e68459140e00c423d8f531a42344c33882f71a45020e11280090335005601e8c6905d6004c68a800b0c0600140048c350106044c64a808d0432005442481c11f02345c8fc8a0708be0212041c0831a1a0bc436d8d22810700f463482eb002634540058009186a023c36d8d2305ee344c10f88491a2e020c1d3808583123472041c009186a070c0e5939517c900f60048c35257200f45ac858908d100f66fe873f017e004c68a8ec901f5004e1128009002637440c84015811a015c17580eb0a06348c17b82f107ee344a009c0131ba22d6407d848308de34747aa8d168027004c00a8d1d007a325404680830432021404cc0051a32002c2798203001230d402b8067007e03d403d87390e7e1f643e6800f0f120bac11580eb0a0613fc6918d17081a4ba499386050d6e125a041c03d192a167c5f2915903c6480201ec0151a3a002c0028d19001230d408985cf2386458c5ac87750ed2062463490a32572345c2b88f24802b004c0058203001230d430e81cd007e4e1475090c68027002461a81c3039645645f2400b844a347c00a80051a32002c2788d1709d2346c27a8d23002634740048c35007a34542a68047044216646e6886d0e1e00d46778d21159205bc0be4047801208940ca4043812e2f92009cd1d0012) (q (ReplayFast.packedGroup 6 0x4e0088d1b0002001c0078b59239e281c23f81e91a3900460038649001e0c9a003c00f16b200040058cc7000a34640048c3500ae34840088d1b09fe3c940038c691e262f9407780130906347400b90551a3e12dc279820d0316188c3b38c950ee60d32009c009186a044469084d5001e2d648dc87390eca05849bb820d1a2636d468f40078002348426a800b198e084c7908013000e1c7a009c00109fe348426a800b1c66331a008cd21001230d40078b59007e00040028d1909d203dc240807b140e1d04400801118d23c842c8851f1a3e186c68e4011801e2d646908481001230d401f80f700f61ce43b2800102ba48f41068d1f1e46065a007c449001230d468a80051a32003c68d84b9002234742a6847100262af478084de802734540028d19001e346c0088d1d08e2002461a804d0a9a33942e684b900023f4c61785ed157d00460058628801f002c663818f1ba2002c66385a11a3a345402b8e8b19c611a40048c350a9a001468c8409009a12f42178009186a0444034854d000a3464204804d01121f3c3ea87270ec2096c09d40018016331c00081850016331c0008d1716b2003c23681871a39003e008800f000a346468b800b198e0ca40234011801e000468b800b198e001468c8009186a004468d818516b2100401f80f7048d0046007800b198e00040028d191a2e10340048c3500ae06145ac8187007e3474195846d17ca4ba461091590fbe1f4468a881f1b7a153425b81e50b79003e0058cc70002084c68b80050012015c2b8800f002234742bb8d1f0476004c68d85011bce3f7438685ab0b6a3e44014816b10de22a48f692b08053002c6638213000a002461a8057264a05f4802801f192a3e540e480b117c9004e68b80111a3a00040058cc7001e06145ac846d001230d401f8057042608ec2b880051a32004c07b8d1500f61cec3a2802902fa401400f8c9520422f9426d803c8053345c0088d1d0002002c663800f030a2d642368009186a00fc07b807b0e721cec3a287cd0026345402b8213047605ac0148be509b6016c01ece05110900a60058cc70002084c68b80051a32002461a9021097632549968512802b002c66380051a32002461a803f01ee077c03d8d150e82200428c84b70976411c5f240118016331c0c38000801f002c6638001030e003c5ac81c30ae2345c0048d1d08da15dc68f803d003e09bc00891ed0051004600e800b198e004400a8be51a36016c0098d14807b345c68e85771a3e003c5ac85711a2e3474236800b198e00041098029264a00040948009186a00fc0e1800b198e001468c8d17081a01b404491ed00222f9404581d9002a325468d811301ee004c03d8d150e72104c393823d007100a668e870d0b6d00561f78dec8023002c66380051a32345c20684f100ae01548dc85011bce1ce449485cd0e2a1f344588496801f002c66381850003345c0058cc718d2003c000857b031e3472000c00f18d2345c0008d1f0016331c0048c35031e34743138f7b1a29000668b80051a3231a400080110ece1fac28985cd0eda1f243b9800b198e015c10b80151fca3434014803d0e2a344c0218c95037618f400f803507660552021c2ef07ea08147a340298386010c0148c948087002c663808d1e7500a60058cc7042e015c7f28d0d001230d40888f3f098d005668b80051a3210342788c690002005422780110ece1fac24986970eda1f247388745001e002461a811100da002c663808900ae348c45886b71d16338c0258729047a00a464a8205008600f40e1813704ba0274023cebd17c9010e13083f51a260f441c7910c807b002c663821700ae08ea014c06d000a34640448009186a0444206804b0e5208f40058cc7042e13c43f584930d2e144c2e680570052344c105803d0476002461a804b1ce21d140058cc70386076409b8be504ba027201ec3f507a20e3c11a81bc80530e9491d4011800a346468b8c6900021034278800f001230d4088806d0016331c04480572712428c81b937706ae347c64a8d131d16338c025801109261fb439582411a1a0ffc7fe401180ae02346e580050d2e004200ac009186a04440028d19081a13c402b87db0fbe1fac6fe8493214640dc9bb86971a3e3254689808d1b9600464588925074a20c2007cc691a2e001468c8009186a2d6401f800f00220054974401196b200a468b400f80222d640008c691a2e15c42bf8d1f001e00a608c8400801f002461a803f000a346468b84f1001e346c07b807b0e82200428d400f9a2e002c66380051a32379c00785cd09ae144c5f28a590fd900460048c3516b200fc0008c690222001468c8d17081a13c40058cc71a2a22e400880291a3e15c40098d1b1bce173465f85128027001468c937501ee1d044008cc2801f015c6d34001801230d46348111000a346468b84f100ae12dc0008d1b001e345425e8be5002622e40088da71a3d00a60268f35002b1f7c3f18dfd0e822ff491e4013801230d408880051a3213c40058cc7009e3e14491818f0386325468e820508be15ec785813d0eb5003e63480011a3612dc68b800f17ca00a40028d190b260472007cc690002346c0058cc71d7a4562000c4b7001230d408880051a32345c206806d0016331c0448057097612e45f28d1500b6411c8268923038607ac64a8205001e03dc5ac818f05b6) (ReplayFast.packedGroup 6 0x207cc3451d3a029451440f7864228a207ac0d90f6a21ea079cfc7003103be005921681b71b2c49986131fed028605280a11435034629c8fd0819b266c4c8848d1301032e05b819f13d60e0c2468a1b06f6297a064c05313f90306928864c817f32c451a8cda817b0a5459340bb97c62fac1498b2c8173192421089f0816b014c4e740b38c5a49bc53340b1911a21ea056c11b20b102ae89c86de81430df452f409f84fe1e4a04eca5713b902665378adf136227f4316926e812f1be472d409389aa2264444893912021c14490408993662372043c3c70e25021631a864e80ff25f453789fd1d362b52038c01f006a3e64892406da05a19aa035c0d501a6028448c400b8bee418c38981b10016459c9d6400b8bee002c64c806d00d63a64270406b801643a42fb906319321c4c036806b0c922fb40308271005e327421c8edd1f3214946e88f83214a24cc9868fbd2782172c759406b80d63e5a036c5f7001643a48318c990e262fb40d88e6b0122407c364806d0c8a1a3c34a89b5139e02dc85480030196001613e800480db1fcc4e287151b6a1b7a035c30b09c5002e0d885f717da418c035800b036e44bc05b808d1cea1a5400189cf019609f4023400b8bee2fb403580b7225e418c9d6806d139e000c005807f0dde18d403892f1245a020e03d800080ff44bc2fb8bed016e4eb40368003139e19343278435087a48b436c807b000236c4146830701b6278a03dc29311b9002e897806b0bee2fb405b9063275a01b400189cf0e26326487487370016430c48b90bb207248b4856807b0c9e10f447f8ee321021b2437a407b80e2190c0218f0109c901b634a8ea50ca21bbc0388f952646451a005c5f720c64eb45f6806b016e326489789cf00062fc403687bd009617dc5f6906300d6273c005871c80972d2459e8b2916d6071c025400ba25e17dc78693a917da02dc00186ef00e24bc4000800b0c8614ea036d12f0bee2fb405b8003193243a47498b3d211601b2038c715210901b68748c991d262d242fb912f20c61ef45b5804b038a2ccc67e85cb278501ae2fb8c9921d201ac03684e101fe2d9a036c06b00da10f485d85f7122e418c87480e3203e1b2419783e90e32443c4f1406da17617dc48b871320c643a47cb88830936038c80f83e700da035416293b680db0f9407582f906bd01ae03585f70a46149403692a10ca20f9436b871880db0cbc2fb8713264610d421e806d25363e541cf81b722f200e2036c5f70e264c8c21a843d00da149429190e90dde17941f382bd276e4f04162406d829244b42f785eb00720e7c6a3406b993244bc75693b7225644bc7bf93c1266901a65f0829b1649019e38589ce80bf01949524057814a238202ac0e701ae0374633404f96fa10cc6be846f16f5013688e80af223e2242025c98d088e25f2024d3530301010e47a8b76807f010c01f8a9e808f42b4000404380860c544db4043807e2a7c4838043069e317c3608a75148e0c947de863315fa014c1c28a05241e1dec3d3404395f6241c7d18afd00a6281412f838b00860c8475387a70f723f649298af9079218b43db926e80873e8c57e915115f600fc54f890714ea0ecc1ed8e6515f218b402188a9148d010e57e803f153e0f6c7328af90dee014c502838b04be38e492083671206076c3d68af3107a15f4333403f87ea00f67d190d88053273c58d89c9150a280c50e401791aa273a00ac08f0116135449c890117ae24849dc856f091a0b846a44013939e135404880b71ad6248449c848d1201004650e837d14b5003e1b78ce1231900369e8871680174bd455a400781b2087409780388003003c5ac80071a2a000423d84751a421b7468d40018022347c00680071a2a003c5ac80010016331c009818b1bfa1cfc9ba91b91a362f9475e86dd02c9004e0038d150002001468c8057002612dc25c8f111a35004e0068009000e30d468a8d1d0a9a003c0cb816d2486001468c80111a3e13cc2048b59007e002c66384290f9e1f5c3e6874109222ecc8dc85cd192a243c5f24011801a003c00080090b3216340cb400d801a004c68d80010022114c20c8459000e34540078b590016331c004847b08f2348468e9055166e02aa006c0131a36000400884530046003c5ac800b198e00348dc8be51ed23af479e8884801b001468c800d000e34542048009186a003c5ac803f20e500360098d1b0002015c0064013800a34640038d150812003c5ac80f708ea2682008c0071a2a003c5ac8001000a346427f850b1a36347c23a937503be281c39c86050a89001e000840f000e15c42298acf235a0002003c009186a003c5ac80670002002c66380051a32022402b800700d6348c27a80111a3603dc00980151e46164468f8c690316044410687670ed2405c59780870e8a0bac6898d0d07fe0c6c16682db10762f9200ac0170026004468d80051a320004003806b1a4613d4207800f16b2347423f80291a3e186c55f80151c9a0c22014c00f002600040048028802f004c0078b590022346c07b80051a320004003806b1a4613d40048c35007e12dc00b8d1d08fe01ec3a088010a32186c68f80298b32065a00bc00f16b2346c07b80051a3213d40048c3500ce00040058cc70112015c79185911a3e31a40c58111041a1da480b8b2f010e0bac6898d0d07fe24a418d80ad2611))))) (q (q (q (ReplayFast.packedGroup 6 0x190c3e091f521ad01fe00a93c11b464c340c08fd926e6030c052917b09423e6c36f845519964f9404d80ff05f631ec21e8439122a059425a88290e1646741e483e90e2a04f40bc8e7502b6096403f88c5166a0dac0c487231176252c4608a0312cd06264ae89451276280c4ba407f814a05bc001868b00fd059629f860d22ba496a00ad3b9033a00b400e80150c3e030c6e3815b1b460624067823b1bb605945eb870b02e6064c2d288c911de22ac496892111b6242c3be8888833b062406793c10635062618a83df02ca030c0c2864d0de23f0a0b2c0ad002a2f5c9dc80a511921a5430f8bc5018623bc455892111b624e44858165027222646e38888802b005434a8679015b1b648584015978a024400e802f199a19e40568019002905fe048808b17ee2da447840bda772414a006c1891fee0034369902481773664697829b171501a605d8069054202f2058c5370785026e7198e4880f32dd404d40658e062b0c03c819d02fe02dc04680b0809b17ec0328101087205447f6804c833b01e41ba417f833a16bc2d889af00f206742d78a3b0b4a05fc12c824502520dfc37c87e51fb2221c31689030aea0d9a0cec079016e09142d291510e4229340948911160e0dfc0bf825922921eb418a8fd910ee1e543fa89bd140e221c4c4862d120614a49ad8ae307820a9a03cc079029a02948a887210e4636ac85883df27822cfc18a88d5058e010483481a080f3169403c819d06e501e603c810100f21c84020819f06e616947ee80a522a2006492683df216211340d0c6d90ed5067e18a837280f3169472583730bfa0efc03c419d9822067426282db06d106767ee9100833724cc97080ea832f33e45b7418f811610ec7c2418b814a275c528418981ae0374368800c830f0c7c89f4185805e007413841839d020f1a0c0d3731b464f04075417f92da00620bdc34f098903be0779348802f014c00b4177978a31fa0b5c9d305a505961c38a0282c30cec4fb415d80160952090c8272261047e090811e82a7187c2434149949e0d520a1c0a522e104fe5c4863c827b18f4461413b9b8e09a209cc1350a5a06848698e2d1f8904de36b84030e2d04b619d838b1f4627ea085c315021642d4096406d80da3eaa096c315025a4a341458001026e1c2c097413791b202da096c31502521a5434791d7025a24c41458001025e1e0439192ca825b1a3c34a84230c8619248568001025a04be52d827d000504b605b80f30032475401f8dc70082264c9b8867a82570adc01f4129821e0c54092cfa3222104761f88e2882331bf4429410f800a3e8c50e40058246047450c810f22261b042228c5f1f7e36c400289da82231b0422287131f7e133c81680c4821f1c0c8888125023a286450d862d22a2048c08c89470dee267409489f9021e1c2442e8863022220f40fb81db13b647f45064129824a454450d81230232251c08e8a190dee1c0c4ce81290222217438485a5116a0852094c9f90232047450c870303ee25cc0ed89db1cd642a44fa8a0d0b96115c13e908c822321043dd862d0dee010408892ed055a0e5c42886a1033a0684294848b1f2a2852092c8a3133a047450c86f70232251c091915113fe006412c870322220c6467f8c2d0f42217c10a8708824702949c64119823a28643818123098a4444088811882471c0c22282dd003228b48884119933a131402089db016e286c08c8a19023b228c7ec41198df618b4516887701be27fc01f88f314290456156860d06461c6c35a83c907c6494c1c987bf0c5620fc930869f11d64cf2088c041062a267485886b50dee05bc0528c5f14360ab4316869d1086211c42f87a50e12043c12c9270821f1694381801912da27d2085c0a513da28c41c389da81d318cc904827f095a03a406b80e712d503f609086f11b8e10e486b4079846a22fc0fa404180820294512807713be046c1c08a6280ef0104052837d144901067d18a8500f229a4535811915061a1c37b870910b6203c431879510ba2014020803f01fa29e42e588e3088e2f7c154815d026201dc0cb40fd9f46046454181111f462a1403c8a6914d6046454186870dee1c2442e8805007e234c06189df05aa25946d19373278203ac07e810b065903f603c803f14d6234c211842514e24c344cb404184b201044ef80fd021e01e46e383c500324a2454286951fc619444aa9294808303f412c88d3048a01047528a84821f097c4d240fd92ca03f47d18a8481fb01e401f8a69048a454416a89de80f3222c542807904b2253203cc079023a234c07e83bd14c503f644580fc80f3043c4ef888b150a29ac08a811d02322a0c34680a50dee1c2442e87a9134a3ebc18e86eb0dd20d1442d880f10c620f43ca835711a20a94154827304f601e47308a79088e395c331858509f6083476b411d91162a14535868d022a289437d83850e1221743d4811d150618c40798259021e457c4ef410f9116043a08ec88b02232a14088824513bd045608a888b150904562d28a6b0b6229e408a811991a63f6208ac115262600643818a83023a0464133811113bd047629b803508e605b437a8b8725f9046629b88d3022e30e446983a90aa1045e19c8153171e15aa08ac8d308a21c44454930a821f046c0874111821e2a143448a2504fa0df418a8a091349043e53180fd8e462a1207dc37d04fa) (ReplayFast.packedGroup 6 0x172c0a981c5820a06c41c2837d07920f6c4f081c90389072e09e8e3a839302949af81f8838f27841df81c59c7604f44a541b9814a06e20d9c1b10e1605e430280a5036606e60918a5a83670df409441af83660a6414881af1a1506ce69c829f054633a47838b60836306c41c280c3031e1c2c0d880c3070a1a540c741b1814a3e8c52a838b048a27620d7cf07094d016e9b980c326ae4d9c02d934a835b1af444e82ca834b23e40d241ab8186285c00180fb14a9069e50b800313222c0c5408af713161bf409a892b1006362a0d2cfa315a9068e390885d0f5201ea036c6c100d9068609a92d91fea28a460a880c80f704a48ee807a833f000c42c812f0c0a0672087c721021d067652880fb1425064e6bc865b1ac10416061817301863e8c4e78105014a4ecc0088e65063230b40a48179062a030c0c981958b5a27ea0c9c0c302e602940618003002227ec3458447031e14bc30281331cae122c40888151f521e7c41e80a10c5a0464333869904fa0a4416889a2831f029452a837d142d062e052832106fa47fc5254189814a28a41be89e083030294500837d148505e6529818a820b05e408281811aa905e606181788303030c0bc80a52765036e06d871882f33e8c4e7410582f202948aa81050e321b6438585cb17221c6a082d15502f204142e58b230e1504160828ddb00a2007c0529155032a4b5c0be41798e36030c44589cf0c22092c8c241738e42048a0b8d0f91dda0ecc1d54155837a06ec00f815482cf1c4c2228fa90732107a04aca01129602544cf416595822b5456f88af15b505665058875142d05462ed80e2829709fc07741338c0a36bc29786fd088e16b42c041178cb6357a066c807184a335466c8bd51906059c669405f900e03344be8981132a14546b3405b9daa1152024cf9d1a59003602d80090092219c02d8bc506260032024c1cf1dd64d7c2e2853700b606ac6fa80490bea4c5c0ac8f828093016c15d8b55050234fc1f6871502960124205405b8b86004e0048013016e4d7c02f816480273934009805f1a7a004c2e2805b0876401c18b85c5039e14dc08b81711d82409489380ea822f17140e785370b3a3b04812408787d60acc0aa405f839e43e41ed86170c2a4604186405b8a6e4392009c1cf0a6e004c0108eeb1225004e0b280090b8a305c370805f0116073c29b843b00b6168c009808680b7022c2e2843b031e030c98c805b208e4194099405f8186002429b856f1bea3c1c02f85a30c8e2eec9d2833880bf05042e285371bea017c009c537001205040618df506721bd40a881170c8a004a0b2c0090a6e20c40b2856f1bea05cc0a8814110f6045a0b9cf070a6e37d42e280c30b46191c5dd8339138200b46aa819282cb17140e78eeb06264b3c3ab85a2822f171429b8039022e4f1a0aac15510c20eb209ec8a513c1049646380fb115504364e7800317ee280407d8a4281674e8494082cb01aa136a043c2570042224a02fc5370bf6187c02f407b867e04a2030c125006f3a9c02040158c1a4abc964400980fe4dcc01b80e9021243bc004860d259244ac9574009802a060408680151b464dcc7148008805300a48888725222a02cc4d5400980fe0054074806100324dcc084803703023f646d193c1014a332c9f2809b01fe04f434a86d90c86000c38c91f507d215b4411808725860024021c07b0085021e0618601010d04f600a818101fe4dcc04d8da3199601fc074806102123f6436f864d0de2105471384270186385c95592c30c021c4c11f83c680c3368c9b980c300c2191c8fa8e290ada39a2084d3732452328c7d440e980fe00540b28109245203a2084c165278200547ec81311b464dcc06181090e3238a436c9177233904261ef817301860fa43f48713002a01fc01b81651b464dcc714925d1f320424623813c82e700dc0b992c926e601fc00a93c11fb204c40b280e9096205e40c08da301860ebc7cc809b01fe4b0c8538e5281d3030c31988b323a60b5c07441798c6a4a1a0b2c173002a4f047ec8131258a193a09ed1a50c0104c614490491105042692592f9037100de06180151fb24dcc22a80370046448c31a864f04e2368c714407f802a06047ec8da327824dcc061930d00fe448c22a8feb006e008c31a84df0c9e029c138407f802a060407f807f0d2a1a1400a93c11b464c340c09373018602940848c99145a371c6e189971052108c21c86490c86245424591f524c21bd43aa8e670a52215c36089591eba4f9438b81f10c0604c409e81650aa6282c56489bb04be0c420b2c803101a38dc3d885d11502285c90789c2827b43642a98803101638dc43285d126e21bb2084c10911660622084c10900fe00549e08da3261a4dcc06180a527ca38a436c83230e2e027c26f8643122a1bd42c38658821300540c081090279026604c8002827b01fc34a80151fb2368c9b980c302ca06240bc897d13fa04f412f8e29136106260618c5f0fd204420bcc0152782368c9869373018605e463d84df1c5209fa0bcc01500fe4f046d1930d096e060407693730ae2030c21e84390c8624548fa926121ee056c0dd8909178e269c275851b0ff61f749748bdb19162f2460c4165a782368c986937307d222cc00587551eed04f69e08da3261a4dcc0618ccb1c521b6438c83230e2e0fa431e87e902223bac04f84df0c92)) (q (ReplayFast.packedGroup 6 0x20e43b806b01861c6c04f808302020d041bb40838e36100c082815913aa04c438d816300461b2c30c822100d6030c02580f50d6a40bc057808304b23e64735814322ee192c45683790dde394c2b585a50b9202640a49151029d050e36c8022815f3a2c041c6d90ca1012e08491f2804742cc01181550096193c0618f991e0e42c438c8089279a4ca42ae81428097055401190b1004a3ef40ac89d5026201ac43b80c30dde1bc40448ba30e321c5c226809f02c622446ed80af00320ffc00180110106012a0aad0b1004a4dcc7708cca8113030c5554023a162009401080230aa201ac06181550e2e027c38c83e3004642c40128fbd02b22754098887708ae058c4738c671c3e191459d8019000600445fb80890001055685880c30042007c19c864f18ba2eec7838719279a050a0a7c173021d050e1ff8190821f043c72d814280d718cc222806b069e05dc31986c100d60d3c38e8c5f029e030c7d4827f088a10e4983841f1c4600cc9e683ff265215940c8406b829e030c7d4827f0d8201ac21c93070ba6093c2228fa9083e3ff418185f520ee059c7a0406b829e030c7d4827f088a18cc5e2864f227a0b7476289b9095a05542fd82bf00d60c6a0a7c4450c66058432782dd02ba053a0b0c16101863ea413f86c1088a18cc5e2814f10ae0024770930706060fcc21e82c11f3d05865e28c7f029f05bc222863302c20d3c0a78177989e193a0a7cbc50d823ef40b78fa902c20d3c0368ac30c661c742228fd90ba636c43248319029e4a2424e8f91020a35a20b7cbc50d823ef42e541618ba618cc92c8c1e82bb030c36084450c66215c0048717060605dc68283a11c6a2eec37a82c91b9105661f091c682ab030c2228111205643041e341539cd63e642a4414d80121c840b780a5029a1c8c55386f91b561c220a6c72102de029462f8f8b001201944a08708801b00348f541438e42010208dd0d9121631fa084c3b321f222341ed8305098a3b0430b81bb114e0552083c3050e0d03e60478c8f127102d6326912f170902768768288812b06740014071937e0c549c340578ca60c1c0ce4051826a0d941a140499262031491d401180920e141c080510022030c7d189f28023046c0088105062a015c2fa932880af015c34780a5020a0c1c0248695070a000c13e811b0022037c04a863302ba48a403890d70e3a172c1374095823601440248385133e27d408283db03120c94050920d1be204542e58d0e80af1c2c18a811b00920e1402880a513f604141f083db03ce0a340368003241a37c4613405187160252024cfa3016a012402b811b00a101261c58048812b3e8c024c0a506fa050c0248315134501260a1833b0022050c052837d00920cec08283db14520c841e4825f118e28e404a895b013a062c07c81790f4e48a43dc925314bd02561df81be809317d49948104802306c4024870d00220df404a81790a5e041c094860503620e141be894b020a0f6c1e481cb0311041e00880490e1a02540bc8701070a0df411a810714160da40a69106820f07440bc81b1020e28b45004107825216b43028425234638bc50d84470b52000a04ac0490e1a00441be81d1070a06c4052809512963934505812913ea28b40c081b3084a14548d1868502b2286c40483010fce122414b8c3e812b012404a868300921c34008837d13ea0e1450581c3036202940838109020a0f6c1e48189027a4ad4301871702d6325c14b829116863c1c6484109a1fe20943c890cf25b9041e1be83850846056440187b9020a0f6c1e48189027a4c8204ac1c300921c34008838506fa07440d88181012a282c212810507c60f6c09489f5037a04f48d18cb50212286a04ac53700220e14024870d0302070c1be80a5020a0f8c1ed800d0792326c0de8189027a267c04a85e3177e4c841488ecd0f7d0046024870d014a041c4638011039205e2083c0490e1a014639081b88023012438681b90e4206c4024870d0372181400880a513f6015c0a9819500a205845c94051820e376c74580511a0e0cf462b41958c0a1c340528d9f0a2a290c0ca8b931e0207142ef81ae838b18142b8868f0006111c0998d970916473c26f4195814a058615182971b4a34d434790ac82a7012438680a5118e06e4008857103621cbc0b181051f22239c28585071f721c3402b89fb014a3c047bc846b09be058452190cd1495004638680a51b520654008404982a61a540244153809216940d8815306fa0e2c0dc81c502f2172c0b0c161014a04141ed8a290c0a14bc34788770006256c72b881325a507161c581cc82a706c4094815302f2172c39086050a5e071402b81b1020a0f6c77583c9038d071602b81b10c0a14bc0e241d1814a27441c289fa82a704a439088ab18fd01260a985c702e601240e6c37d014a231c0e4c10507c64dcc665404982a6171c0b989fb00921a2c0f38002809306c40a985c70b8a05cc0d98f9b1156015c05289fb062a012421e81e7062a015c0528003215a09f40e491770c8e3b142c58d1106b60f6c1f08959241907266ee8b4680932754328864b000642a44b48f990dde09f45119109009106ce50580a5002227ec0c091a3143618cc7d5891b24063ca4290902c82a705cc0e681b30e1605e40d880a500ae04141ed83c914520c842e581530392232c4ad41cd836606c438581790a5e) (q (ReplayFast.packedGroup 6 0x1f6068819a80b31bf418f915f0f5a1e9c41e87b30b05015e7bd80c30ca2192c3779338803f3e8c07f93c10012017c03580c3050a050c931801f0156016406580d501ae01f4322864920923e6473586f506e2152402b86d91d7e1c5c20e8c7b0159015e06b806b0a4a438c02b407d815600249e080c3050a0164065801f00d6050c93180d501ae4f04004806b0db21b746658ebf0e2e01f430c90bb210231ec20e80e0819700bc14480ca80b3030c00486f30de202ac00f814300d603ac06a80d701e61924735808900b21b6436e8ccb0e2e31ec30c925d00ad03ce055800902861bcc37880eb01aa035c00f864f122a0c6403e40eb80be030c046801d006202440c291251f2a03d454e40d5a78203ac90e913c8157007c1f88b2281333a2c7bc864e803f030c0819345003e00a61f88bee803f035406893c127ca4f040a1814501561ad406a810301860024142805f158602940358029003e3e6494a930d06b202648a88d0880534f040a280ab01860354004828500be00a473580f30c960304220930d06b22312079c0c3028605140148259278202ac9a28009050a2f3c02f8ac3014a01ac323846701e6281c8a886f9021d00a69e080ab0d6a01ac06180d50286002414280a51cea00640148002828b0f7406ac1030186061406a864c8287002403580c3098a07dc0a593b922560fa41f3871912661b2c0b1800b0159050639080608207436c0638b7281ff002402f85ca81ab1bc4065c3711539031e0618fd9030a44ba056c0571cee017c03185cb1fb22f3c06387190d9a3ad405640c79cee172c7af80d5227202b69f280c680af3f64031805f00d6030c34a8bcf139e172c56180ad0336184c38d83f1043e02dc6388003145e015a056c05f00c61a547ec806b01aa01f412c86451f4202b406540f38d6a057c04c40cb8006412456185cb0186273c058cbcf0db2009a056c05f0d2a2b0c06189cf0d0a01ac05b814d10ba1ea4056810f065e44ac1f486f50bca0d7a056c6e5067e283a03ec0d301aa017c34a8fd925120a249f28ac30b96030c4e78d6880c701ac004853f17ae45543078323188e3f64366821b1e4e03ac1f990e5036e0a3c0a386d901861c2c03e8b4f201a452c89c809a80bf01ac061802301e6018c9b9925d00be17d49a692f903e5017e035802300c6002405b85c31a7a02b402f8085886e021202fc0630a6e02b42e180c30046017c7269065110643942b287e90e25017e03193731fb2115403580c301e649740118009016e14dc4e780cb1fa602c42cd8db9119e05b402f8ddf1c69017e87f8f751ba2017a065c5c500c502b60318537018637d47cc8e6b1f6e154204dc0b7021901ce12587e080c703cc011806b0186018c36c914f153a44f473b87190e2e186417e85f50a724d342f8839b078e308c1f9893d120a36e2031c06300e6008c54e801ba52e419431b801a812702b4001406381e6034475a86df0d8e4a5c445802300d645ac0318157028a05047da801b8c9a006c3254063813603cc049806303e1024e1a380ff209a1942031c06b01e6222c0689297095e3ad4761809b0046024c0398f6f00c645ac0e0897103223dec49e40638bfa14e42f89343169607849f28063252501ce061806b004603cc445929701a212bc04d8093019617d429c934d0be22d2c03983c7073a10fc8728146819703cc0688eb50dbe1b1c445806b00464a5c257845301362cec08180030186024c35a80ad02860294065414380d6008c079929701a212bc75a8b3b02061b7c761805f16ea1134783834927ca194431b8e27181e197a081c01922a202dc78380a516ea358c6b88c4917f640a46b584eb1b3612ec08140938116092c4648092813703cc0688eb50dbe1b1c445806b0046026c61e916b0283232414e41099e0e3dec32840d18d960342049c08d03e2024a079d313087217ec07984dd06ee14940848b37127a2922084c5230dde14e49de86d70cdd03ce0618eeb0872008c035814b078e24f429c86c91ec2497a023c00301e6356c6b68661008d03ce0018ae51732111c67a8b6b0526011a065d1d7045e032c099838c815f212c55b8a9b0e6a2ac2056ca0715be18b40b24083833e064a039c7cb0305008e03580230012016e084802518fd008e035802300b601cc21c8877086e020c05685f5269a1a6c7c38bed015e32cc0da8cca815b016c035808302b202b41f1831901d624cc068d1750dbd02b6011806b0106016c0398437087e1c6438d86cb0c320884044864d0c6e3ed40a0800681070234125888d01e901ce21c86ef0de614dc068853d1bd6155c326817101ea01cc1b8834904dd016e0118439087e21dc035868f0d2a190c32480f300b61bcc29b853902e2056426088d70cca02b4146405b8046190c34786950c9203cc21c887700d6030c041800926e6076c41085c511ae016c66540838106008c32186f50e3a050c3888b2307fa30ea0a1c7130ac22c8c7c78262815f0fec20f4083828201ac43b802308721a54321864901e615945f684370abe361c46b856300960c640739373243a3de40be8f650331012e18c8f911645008e43b806b0186008c12585f50a722d2c5f692bb04fe2b643f08df50e6d008e035804b0046002401280830a6e017432788830c6a154202ec05d0111020e2d1802380d6008c365804b01ea020c04fc3e31995) (ReplayFast.packedGroup 6 0x49471440439f6205440218049006d010e7d886f1008631e469d4043876e1bc49328f87007b0fb471440378a9e0034187928d050e192c340800d0a9e0c3c9468287062a1c2c009c0b7139e000c000812f005e03ec9b5400d862a1a3c34a801304d6191432489cf001a010c01b83b70a9e3ec485480b7000200f413c8151269a00e402485cb00b2335c72c89a9013501268aa92610746311a01ec695008600dc2a780130d1e42a41358315016e000c4e78001005e00f4092812f001a06ac02490fb0129012613e8a43147e1234099403d81f6297a01bc695062a004c13589cf04b200dc02180b7029a21743d48140806f010c34a868f0006003418a801304d6273c32482590d0a0b3402380e92222231488a862d00e21bf401e892d008200dc19087ad0f4e1cb441e852f02322c4435a8f87009100f646284470dfa04843928515015e121401e82e32699011e00189cf2152032a021c01305ae111201bc0370251003600982d7001a004c32286d90d5900360218695062a004c13589cf04b200340a6885d0f5205042a7800c808700342a780430d2a004c135831513e627f46e3812911561a3c001800d0c921914132826d01d22f3c9b48447008e0ccc43e80b9142e122c0994047804e371c4a588ab0a8e1bd4226813d123e172c65c4043862a1a543ce8695001a371c18a801304d6273c324864504ca09b412c82cd1d4e1e9c71b8047156e25dc074807125a6010c55840478d2a0c54009826b139e096475387a70d1e000c0068dc70c921914132826d0e4a2c6c31680e926d21bf4021892b0a5e2c42021c5f7093e4a847778546804f16941dd8ac2801b1a5418a801304d6273c34790a90002003405b80bb000500360138043001a0c54342868f002609641358695139e1c8c5198a6513de2a4c55986fb0b72396a006c3150026009c021869504d6273c12c86850dee068c3848723001a36aa021cdc7002619241e9831504d6009c34790a90d2a273c000825900062164017804700860c7c07b404780262f1416f40279b8e009c5e284a2804f009c18e800b076e004c34790a90d2a0c5413589cf0002371c12c80b7000621640178eeb008703ec4ad8a3900a2292a017c27d13b9009e1db80130d1e1a5418a826b139e371c324826d24ca128c05b8eeb004e0edc932800b2152000401793670756172c0cf8ac31ae500be00583b7010e4c3417284de804f32040774013802600bc09d802f076e475400986950d1e0c544e780431262193c5b986f10a9e0d8c0238ba31dd602dc56186d9004e000a021c013087200bc7bd8695062a273c347854f06c6011c8568ac31ad100be0178075062e004c34a83150186273c017804712da01cc561868f215a35a402187111ef214ea03ac6950026011c4b6807315860c5406189cf1b8e1a3c0538f0100ea03941468d68808f004c34a804700e7073c19a93731c521b64770402f80261a5403f802f008f1cdc2e5402f805e1c4402380130dba3e1c48b86d90093047438c40478e22004c36c86dd05b20b9c38b84450e6100be34a801300fe25b43478bcf27820c547208111008606b417486dd20fe36ca009c6950d1e0c540098047005e0f147b782790b96153c5e7813700862314052865880873dec7808282805f2c8c05183150d2a004c1f48043009200bc4624049978a3ea436084f9265e1c5a017c04300260fa4023868f0146021422b80a5009200bc56c856300e500be34786950032000c1668047072a01c422387110086028c042845700260c5401780b1011a02a2058c43f120a440a054c08b187a2f1a017c68f008e010c32180130146021422b80a5005e0cc448292a700e704dc7bd8658809310fc38980b32742156c129404380264f041f480470d1e028c042845700321a540528931018a193c024813100e61bbc09b80a901624afc1748f010db2000c0218000816306340bf90648153159c2b5871104ad028e0238013014a1a3c34a801900064a2456185cb246202c2023c009002500e6001812f04fa28dc113895a80271a3c85680131ef6006434a868f002200040978001000609f436e8a3f148614540cb40138d1e1a5400c8003062a24c4327828b0c6a043c4e7800102063c0436c80131fd6010a009c68f12620a2c32786350d2a0c5408789cf02063c0400c80390dba0004001801305ce4b3c9a6827d147e277452b903080271b6434a868f00320c543278635021e273c01c81031e021bc406282e70e2618040098ba3008d00e60818f010d1e1a5400c800312620a2c18a864f0c6a043c09289cf0de203141e2827901461c4c05484b303c607bc01c816912661c5c916819b0c2a011a081c64f0c6a040c087c931111e0d4c1c441039262031436e864f0c6a1a3c14580190d2a0c5408692471f0e12ba07fc5b90b662bda07ad35f00bd03ce18a801e81d72ffc5f3829b165503865ad8d29250a349206bc89b2355035630b8ad726ad031e00f806b00b602dc061870b0206031c00180670197000405dc12f04fa4daa056c0111c7d02ae5368a2714f629f4543405b8e16015a02cc003025e09f42d38a5080af017c06180ab00b6015c08180c7003e1ac45038ac30b9602ec056801122a2000c4fe89b1147e196c32a865704be0162056c0111ae902ae38580c700b6017c2e58ac3002235d48a8868b0005016e00f806b00b5)))) (q (q (ReplayFast.packedGroup 6 0x286c5768a8b241e1ebc40587130bf2003c86a8e03000900b600480c3014100a6732871b0e32000c30186b525f5009e1ca905c8027355c6a985cf194900167d18005004e004c18a8a1e80270014009801d80321312009c92100263f6400140139502004c5888ae71242001450f81a510ee030c00f801901fe2bdc50b8a55162a109419086ff0c5a1d6463f8b02802700142ff8713077e287a002cfa3000a004c55787211561004e3928723162100160098005062a017c7d1899115ee04d418a89c31242030c00c8fd9162a00ec0018a810c5a069c9b9801d031e1ad441a4025862a017a009c0c31f46001450b400f9f4600b400f8029004a004c46283d71b02009400988c5001e4402009c02511f6004c462802500770f6c59180568027003400991d5003500c600c801a804b00944d8802d862a2312012c2cd003e014c4fe89fb14de0b340078ad511f628fc4628fd90032017c0018adf159218b437f81390a5a43c44be8a2d1731003e064800f0bf23894462400f801e2354462400f804a28fc18f897d15b604b400789b114de231400c805f15be2b2408a81a1140d009600f800f819209e4012833b002a003a012d1d5067600da004c019004e009438180c30012007a013c027005300640124027803e0014390814d10ba1ea405280c30a9e371c5088060804b001405b402394be2c3446092da80331b040358de1002b01ac006806c800b0c540618005002a0f7c33990b0802b009c00a80250096016a00ad373000b007c00c8a2d00d6005439b8027018645440328004802b01ac00c8a2d002a040402e855900990056013801501e600a4322805a803300b400a8027004603cc008872122a2006412c80c30252010401f807b0f5e202c018812b131e34c44bf4031818604a40d2813912f500b65488019005a1914063402d802a009c00c80c3030a21dc63f802981863e6424c815323cd009e0bd83db0e3243e41d98015027e38440ea888c803b027c38c40158e06007401385cb004e0b0c182832322aa0f8c00a80290bee28b44f286311fe100a60148018802b4be4623801511d6106c9304029818606a428484af182642f4367926106a2270496440278186009c1618305064601bc30692af0052006460989c124c100a65168106804f00a401380df005a0f6c46f8bed0e3617747eb80da805b0194342801d01860c5400f80058e42001401f812300ee4bb416a893f12f62c5c4c44029862a01aa013c315018d00764a685f51c0a26e429c808880274a3413586c304a21932007c01b0013001c004871b1ec20474009801b0086001c01b800d251a0c54166801d005a00c406780dd09aa30f404e845b1bb600f401d80270a4e20e400788f6804f1354048808b005a0074047808d0c3e009c67580288077135406e80cf0122022c04685cb0c3e158c293803a807b00c406e845b019e010c00686510c960964377803d115a2134293861f1fa900f626a88cd140e23ec45088f70b5e025a01dcd7100f203343108d78805334dc6cc8c091a9633046d28cdf1b3a3164078804505da090c1048113046d006e18a800703a6011c18a8037003602dc0218007001a4a34897864d00060a2c377863500021c6c619845704360d74041401b862a02dc0038037001a4a3400980030516049438d887300fa006c06a86ef0a8615044f8864c803700dc003801326e63c5c006928d274e0ce409389692131004e0e98007806e00349468315061e001c004861726e602dc14383f30e163994024400783ce0034009800700360cd40688e2880370b94003800d0052006c30c850100a9006e00987130036176437a4029806e0034009831704b2001c9468b7300360c54323806701a201f430c92cd011a39041258279047600a4040870b0b5602f405f888910f205d472d4029847600b48448da71746019c36f871506f226b443f4007801a00dc9468b7300261c4c00d831501b2039c3098029220a02dc00382e50076191c45e86db09be1c2c086403b801a4a345b983150c963bc437a891f0e1600f2003c22101a64a343268651250218d44b784db03de001a009c00d0e22073c171864d0dde004c18b86db00b2036445e4013801a0b8c32683150e22073c89786ef01a218d47ab8067016a0f1400d86030dbe1ad438a831705ce01640fd8613042e0874014875502120c5405b800d0c9a18ac89780131f4e02545ba816480270034328864d0c5644bc01b8315059a004c0859295251600ec23e892f00d2013c11480710796250c4a98951129e227c4ab40718156257c4b0919912c5016606886e700f9006e00686f10c9a0b8c00d4047816e011a00dc07100b201cc00680d10036185c7144073801a03441108e2880e30034378834880370034378864b00b23f640688ef1061e462c45e86b50e26193437982cd0322006c08f80fd03de070c13c861908061c2c51e85cb107247848a88092809f03ac0278881129e24dc13e80e080b3003437880d1006e192c060928d005a00c406c833900121864720824b0881010e18a89ce807b273c2e58ac30006000408b8d74806f0edc00680370de249940688043007a1c6a021c3b724ca0eac714403780860c542a780b7001a0edc01b936726e6019c882805900e21c548c08e2880e31c2c6a784d501f10166006854f0e164dcc9b3830f251a0a1c0e980498006) (ReplayFast.packedGroup 4 0xa40138015001a001c0f3808d21fe3dfc10e81bb175600cc01a833710ae1e4c8e4871925e21bd416289331f46006c32280ed0046041467b8cf1186200ac6768c65091e31f2014c02711aa0052013c01f001b0034003c8d9004e00540618fa3003e001c18a80d1062e1c6c33c85d4804f030c46c8037018d00567d181e7215a030c018806b0186079c0018015005e004400040158046079c00180150022079c001862d04be009c3d1802c804f079c00186ff1c721eb43d3883d0f66031c056868501ad0096001803b008a09f45e7803f0b962b0c697401b8186006400d81e70006273c000802f04be005607d80248013371c0e1812101864d7c01390d9000a14b400a80230012006c00383f1062a3d8433c8e288013002401440278012009a01cc009007100be004802e808f002404a40458012046a021c00902490106004812e80070024001403f80122bd201ec009262100ee0048a4a805b002451440258012268a011c00921d62aec01188d51515008e00480230076297c58d90eb1576030c50d802d12720c547ec805f0006003c58088c10dfe16cc050905b04fa00140c383c922a9008e00490eb15760094004803b0186286c0168b1b16020284011403b801243ac0798aba805b445418a8009077e03d45808a2d139a2bc40168b1b0186)) (q (ReplayFast.packedGroup 3 0x17c3218649060e005c164801b000230c402087250079001638b8027002a030c36080e3004a00841f68005005200340b58017003633cc77d8012804b030c00386d7005a008436581e70006009c00a83ed005205ac00b8043001e0094000819b084a00e409083d90d5e2e0a010c71b10ae00ac013801501861c64842802101a63bcc10b802d059202640c8402d801a017a010c02b001a009c8d4800503ce186401086f3063a4bc402f8ccd018600a401381e70006006c082800f004a0004020802f0b6601448a14021804e005438c90852392003406183b10dea2eec7d082c50b0e16542a1802102b6098c441402b800a) (q (ReplayFast.packedGroup 2 0x18c0238bcf0b962b0c95940019f46009c00a802107d600a400681e70186000c0028715000e00640a589490262008c00b8043001e000400d803923a239ac783922d08c637b45b440078042001438a81e7000600a40138015000e192418380172246006c4764005804200a40138015001a001c0f380c3000a) (ReplayFast.packedGroup 1 0x10006003400e40039f4600a40008009003e0052000cfa3001e004401380150002002c014800d03ce030c001801900be052c8e48f87051a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33747 : (runProg 6 (evenMask 217) (s33747,get4 s33747 0) p33747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h88 h92 h100 h112 h114 h120 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u50 := (R u114 Z2560 114)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u118 := (R u126 (R u120 (R u114 Z2809 114) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33747 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z713 7),Z5371,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u88 Z1646 88),Z7012,(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R Z2396 u112 112)⟩,⟨⟨Z194,Z4084,Z194,Z194⟩,⟨Z943,Z5564,Z943,Z943⟩,⟨Z1837,Z7295,Z1837,Z1837⟩,(R Z2663 u123 123)⟩,⟨⟨(R u71 Z364 71),Z4548,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z5784,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),Z7547,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z574 76),Z5010,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u20 Z1399 20),Z6858,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2210,Z7783,Z2210,Z2210⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z749 71),Z5410,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z7069,Z1706,Z1706⟩,Z2463⟩,⟨⟨Z286,(R Z4268 u100 100),Z286,Z286⟩,⟨(R u20 Z986 20),Z5612,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1903,Z7341,Z1903,Z1903⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u65 Z421 65),Z4644,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z6715,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2056 u56 56),(R Z7595 u92 92),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z609,(R Z5215 u112 112),Z609,Z609⟩,⟨Z1484,Z6887,Z1484,Z1484⟩,⟨(R Z2240 u123 123),Z7844,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R Z5457 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u100 100),(R Z7130 u92 92),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u7 Z306 7),Z4352,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1067,(R Z5661 u100 100),Z1067,Z1067⟩,⟨(R (R Z1945 u46 46) u54 54),Z7393,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 (R u120 Z2853 120) 127)⟩,⟨⟨(R u76 Z470 76),Z4935,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6773,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R Z7650 u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3359⟩,⟨⟨Z651,(R Z5285 u112 112),Z651,Z651⟩,⟨(R u126 Z1544 126),Z6920,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2268 u12 12),Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z878 20),Z5513,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1821,(R Z7178 u92 92),Z1821,Z1821⟩,Z2632⟩,⟨⟨(R u71 Z328 71),Z4432,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1110,Z5715,Z1110,Z1110⟩,⟨(R Z1974 u118 118),Z7486,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z515 u12 12),Z4970,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1358,Z6815,Z1358,Z1358⟩,⟨Z2173,(R Z7751 u92 92),Z2173,Z2173⟩,Z3417⟩,⟨⟨Z686,Z5338,Z686,Z686⟩,⟨(R u127 Z1588 127),Z6946,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2330,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3712,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z720 7),Z5378,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z7032,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2425 u63 63)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4116,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z966 u84 84),Z5579,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1844,Z7300,Z1844,Z1844⟩,(R u20 Z2675 20)⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z4582,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u71 Z1174 71),(R Z5800 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z7562,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u76 Z581 76),(R Z5022 u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1407,Z6864,Z1407,Z1407⟩,⟨Z2217,Z7801,Z2217,Z2217⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z779 u12 12),Z5429,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1734,Z7075,Z1734,Z1734⟩,(R Z2476 u46 46)⟩,⟨⟨Z290,Z4306,Z290,Z290⟩,⟨(R (R u20 Z996 20) u24 24),Z5620,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1911,(R Z7356 u92 92),Z1911,Z1911⟩,Z2764⟩,⟨⟨(R u65 Z428 65),(R Z4660 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R Z6721 u92 92),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z7603,Z2083,Z2083⟩,Z3319⟩,⟨⟨Z628,(R Z5240 u112 112),Z628,Z628⟩,⟨(R Z1495 u125 125),Z6892,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2244,Z3564⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),Z5468,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R Z7135 u92 92),Z1787,Z1787⟩,(R u114 Z2602 114)⟩,⟨⟨(R u7 Z315 7),Z4372,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1074,(R Z5670 u100 100),Z1074,Z1074⟩,⟨Z1951,Z7418,Z1951,Z1951⟩,(R u120 Z2858 120)⟩,⟨⟨(R u76 Z477 76),Z4948,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1322,(R Z6783 u92 92),Z1322,Z1322⟩,⟨Z2131,Z7676,Z2131,Z2131⟩,Z3376⟩,⟨⟨Z657,(R Z5296 u112 112),Z657,Z657⟩,⟨Z1553,Z6926,Z1553,Z1553⟩,(R u76 Z2284 76),Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,(R Z5522 u100 100),Z907,Z907⟩,⟨Z1825,(R Z7217 u92 92),Z1825,Z1825⟩,Z2638⟩,⟨⟨(R u71 Z332 71),Z4452,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1127 u118 118),(R Z5733 u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1981 7),Z7498,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u76 Z520 76),(R Z4979 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1367,(R Z6840 u92 92),Z1367,Z1367⟩,⟨(R Z2185 u122 122),(R Z7755 u92 92),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3425⟩,⟨⟨Z692,Z5343,Z692,Z692⟩,⟨(R u127 Z1592 127),Z6965,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2339,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z733 71),Z5386,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z7056,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u127 Z2441 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4227 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z972 20),(R (R Z5591 u100 100) u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1893,Z7316,Z1893,Z1893⟩,(R u114 Z2694 114)⟩,⟨⟨(R u1 Z389 1),(R Z4596 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R Z5821 u112 112),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2030,Z7576,Z2030,Z2030⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5034,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1461,Z6876,Z1461,Z1461⟩,⟨Z2224,Z7819,Z2224,Z2224⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z790 76),(R Z5436 u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1738 u50 50),(R Z7085 u92 92),(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R u121 (R u114 Z2535 114) 121)⟩,⟨⟨Z295,Z4320,Z295,Z295⟩,⟨Z1049,Z5630,Z1049,Z1049⟩,⟨Z1921,(R Z7360 u92 92),Z1921,Z1921⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z440,Z4702,Z440,Z440⟩,⟨(R u121 Z1276 121),Z6733,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2099 57),Z7616,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3326⟩,⟨⟨Z635,(R Z5256 u100 100),Z635,Z635⟩,⟨(R Z1499 u125 125),Z6896,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2250,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),Z5479,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,Z7154,Z1805,Z1805⟩,(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨⟨(R u71 Z319 71),(R Z4395 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5678 u100 100),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z1957,(R Z7446 u92 92),Z1957,Z1957⟩,(R u127 Z2865 127)⟩,⟨⟨(R u76 Z481 76),Z4957,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1338 u92 92) u122 122),Z6799,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7741 u92 92),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3385⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5315 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),Z6933,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R (R Z2316 u46 46) u61 61),Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3898,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z911 u84 84),(R Z5535 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1829,(R Z7253 u92 92),Z1829,Z1829⟩,Z2645⟩,⟨⟨(R u7 Z336 7),(R Z4472 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z5748,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),(R Z7522 u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z526 76),(R Z4984 u112 112),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z6844 u92 92),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2189,(R Z7761 u92 92),Z2189,Z2189⟩,Z3441⟩,⟨⟨Z699,Z5348,Z699,Z699⟩,⟨(R u127 Z1598 127),(R Z6992 u92 92),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R Z2346 u125 125),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),(R Z5398 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z7062,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2449 u112 112)⟩,⟨⟨Z269,Z4248,Z269,Z269⟩,⟨(R u20 Z979 20),(R Z5601 u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1898,Z7330,Z1898,Z1898⟩,Z2735⟩,⟨⟨(R u1 Z398 1),(R Z4622 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z5845 u112 112),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2052,(R Z7591 u92 92),Z2052,Z2052⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5049,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1475,Z6881,Z1475,Z1475⟩,⟨Z2233,Z7828,Z2233,Z2233⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z801 76),(R Z5444 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u114 Z1755 114),Z7105,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u121 Z2544 121)⟩,⟨⟨(R u7 Z302 7),Z4332,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1056,Z5645,Z1056,Z1056⟩,⟨Z1925,Z7379,Z1925,Z1925⟩,(R (R Z2846 u56 56) u63 63)⟩,⟨⟨(R Z462 u12 12),Z4716,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1282,Z6764,Z1282,Z1282⟩,⟨(R u121 Z2115 121),Z7630,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3351⟩,⟨⟨Z646,Z5272,Z646,Z646⟩,⟨(R u126 Z1536 126),Z6900,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2259,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R Z5490 u112 112),Z864,Z864⟩,⟨(R Z1816 u100 100),Z7168,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2620⟩,⟨⟨(R u71 Z324 71),Z4414,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u88 Z1104 88),(R (R Z5689 u100 100) u112 112),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z1965,(R Z7450 u92 92),Z1965,Z1965⟩,(R u120 (R u88 Z2911 88) 120)⟩,⟨⟨Z486,Z4962,Z486,Z486⟩,⟨Z1346,(R Z6808 u92 92),Z1346,Z1346⟩,⟨Z2166,(R Z7746 u92 92),Z2166,Z2166⟩,Z3408⟩,⟨⟨Z680,Z5319,Z680,Z680⟩,⟨Z1582,Z6939,Z1582,Z1582⟩,Z2322,Z3642⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4060,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z922 20),(R Z5552 u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1833,Z7263,Z1833,Z1833⟩,Z2655⟩,⟨⟨(R u7 Z343 7),(R Z4506 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5769 u112 112),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u7 Z1996 7),(R Z7526 u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z535,(R Z4991 u100 100),Z535,Z535⟩,⟨(R Z1393 u123 123),Z6849,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2196,(R Z7766 u92 92),Z2196,Z2196⟩,Z3449⟩,⟨⟨Z704,(R (R Z5356 u100 100) u112 112),Z704,Z704⟩,⟨(R u64 Z1616 64),(R Z6997 u92 92),(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u126 Z2384 126),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z714 7),Z5373,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1655 u92 92) u128 128),Z7016,(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,Z2401⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4096 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z954,(R Z5567 u112 112),Z954,Z954⟩,⟨Z1838,(R Z7297 u92 92),Z1838,Z1838⟩,(R Z2665 u123 123)⟩,⟨⟨(R u71 Z365 71),Z4556,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5794,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),Z7548,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3071⟩,⟨⟨(R u76 Z576 76),Z5012,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1401,Z6859,Z1401,Z1401⟩,⟨Z2212,Z7789,Z2212,Z2212⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z751 71),Z5413,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z7070,Z1712,Z1712⟩,(R u64 Z2464 64)⟩,⟨⟨Z287,(R Z4288 u112 112),Z287,Z287⟩,⟨(R u20 Z990 20),Z5613,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1905,(R Z7353 u92 92),Z1905,Z1905⟩,Z2757⟩,⟨⟨(R u65 Z422 65),(R Z4654 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),Z6716,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2059 120),(R Z7596 u92 92),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z620,Z5220,Z620,Z620⟩,⟨Z1485,Z6888,Z1485,Z1485⟩,⟨(R Z2241 u123 123),Z7846,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),Z5462,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z7131 u92 92),Z1765,Z1765⟩,(R u114 Z2589 114)⟩,⟨⟨(R u7 Z309 7),Z4356,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1070,(R Z5663 u100 100),Z1070,Z1070⟩,⟨(R (R Z1948 u46 46) u54 54),Z7398,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u120 Z2854 120)⟩,⟨⟨Z472,Z4937,Z472,Z472⟩,⟨(R (R Z1313 u30 30) u58 58),Z6775,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z7669,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3372⟩,⟨⟨Z652,Z5290,Z652,Z652⟩,⟨(R u126 Z1545 126),(R Z6922 u92 92),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2271,Z3596⟩⟩,⟨⟨⟨Z87,Z3862,Z87,Z87⟩,⟨Z895,(R Z5514 u112 112),Z895,Z895⟩,⟨Z1822,Z7202,Z1822,Z1822⟩,Z2634⟩,⟨⟨(R u71 Z329 71),Z4440,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u88 Z1113 88),(R Z5718 u112 112),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R Z1975 u118 118),(R Z7491 u92 92),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z517 u12 12),Z4971,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1363,Z6816,Z1363,Z1363⟩,⟨Z2177,(R Z7752 u92 92),Z2177,Z2177⟩,Z3420⟩,⟨⟨Z687,(R Z5340 u100 100),Z687,Z687⟩,⟨(R u127 Z1589 127),Z6957,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2332,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z722 7),Z5380,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1669 1),Z7037,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R Z2426 u63 63)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4196,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z967 u84 84),Z5582,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z7301,Z1871,Z1871⟩,(R u20 Z2676 20)⟩,⟨⟨(R u71 Z369 71),Z4584,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),Z5809,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z7564,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u76 Z585 76),Z5025,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u20 Z1409 20),Z6865,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2219,Z7808,Z2219,Z2219⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z780 u12 12),Z5432,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1735 u50 50),Z7076,(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2507⟩,⟨⟨Z292,Z4308,Z292,Z292⟩,⟨Z1023,Z5621,Z1023,Z1023⟩,⟨Z1914,(R Z7357 u92 92),Z1914,Z1914⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u65 Z430 65),(R Z4666 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z6722,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z7607,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3321⟩,⟨⟨Z629,Z5245,Z629,Z629⟩,⟨(R Z1496 u125 125),Z6893,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2245,Z3566⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),Z5471,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,(R Z7136 u92 92),Z1788,Z1788⟩,(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z316 7),(R Z4374 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1075,(R (R Z5673 u100 100) u112 112),Z1075,Z1075⟩,⟨Z1952,Z7421,Z1952,Z1952⟩,(R u127 (R u120 Z2859 120) 127)⟩,⟨⟨(R u76 Z478 76),Z4950,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1331,Z6791,Z1331,Z1331⟩,⟨Z2136,Z7683,Z2136,Z2136⟩,Z3380⟩,⟨⟨Z663,Z5305,Z663,Z663⟩,⟨Z1554,Z6927,Z1554,Z1554⟩,(R (R Z2289 u100 100) u112 112),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u114 Z908 114),(R (R Z5525 u100 100) u112 112),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1826,Z7223,Z1826,Z1826⟩,Z2639⟩,⟨⟨(R u71 Z333 71),Z4456,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,(R Z5734 u112 112),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z7499,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z522 76),Z4980,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1378,(R Z6841 u92 92),Z1378,Z1378⟩,⟨(R Z2186 u122 122),(R Z7757 u92 92),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3427⟩,⟨⟨Z693,Z5344,Z693,Z693⟩,⟨(R u127 Z1594 127),Z6969,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R Z2342 u125 125),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),Z5388,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R Z7058 u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u127 Z2443 127)⟩,⟨⟨Z247,(R Z4228 u112 112),Z247,Z247⟩,⟨(R u20 Z973 20),(R Z5593 u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1894,Z7320,Z1894,Z1894⟩,(R u120 Z2697 120)⟩,⟨⟨(R u1 Z392 1),Z4604,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u88 Z1222 88),Z5830,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2035,(R Z7588 u92 92),Z2035,Z2035⟩,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z594 76),(R Z5037 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6878,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2226,Z7823,Z2226,Z2226⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z795 76),Z5438,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1743,Z7090,Z1743,Z1743⟩,(R u121 (R u114 Z2538 114) 121)⟩,⟨⟨Z296,(R Z4324 u100 100),Z296,Z296⟩,⟨Z1051,(R Z5633 u112 112),Z1051,Z1051⟩,⟨Z1922,(R Z7361 u92 92),Z1922,Z1922⟩,(R Z2771 u125 125)⟩,⟨⟨Z446,Z4703,Z446,Z446⟩,⟨(R u121 Z1277 121),(R Z6738 u92 92),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2100 57),Z7623,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3328⟩,⟨⟨Z637,Z5266,Z637,Z637⟩,⟨(R u126 Z1530 126),Z6897,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2253,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R Z5481 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u100 100),Z7156,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2613⟩,⟨⟨(R u71 Z320 71),(R Z4396 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5680 u100 100) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1959,(R Z7447 u92 92),Z1959,Z1959⟩,(R u127 Z2866 127)⟩,⟨⟨(R u76 Z482 76),Z4958,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1339 u122 122),Z6801,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7742 u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5316,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1578 u63 63),Z6934,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R (R Z2318 u46 46) u61 61),Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3918,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z5540,Z917,Z917⟩,⟨Z1830,(R Z7254 u92 92),Z1830,Z1830⟩,Z2646⟩,⟨⟨(R u7 Z338 7),(R Z4474 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z5754 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R Z7523 u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z529 76),Z4986,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z6845 u92 92),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2191,(R Z7763 u92 92),Z2191,Z2191⟩,Z3443⟩,⟨⟨Z700,Z5350,Z700,Z700⟩,⟨Z1600,(R Z6993 u92 92),Z1600,Z1600⟩,(R Z2347 u125 125),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),(R Z5399 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z7063,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2459⟩,⟨⟨Z270,Z4256,Z270,Z270⟩,⟨(R u20 Z980 20),Z5606,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1899,(R Z7333 u92 92),Z1899,Z1899⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z410,(R Z4624 u112 112),Z410,Z410⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5848 u112 112),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R Z2053 u56 56),(R Z7592 u92 92),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5052,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1476,Z6884,Z1476,Z1476⟩,⟨(R Z2236 u123 123),Z7834,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3521⟩⟩,⟨⟨⟨Z35,Z3787,Z35,Z35⟩,⟨(R Z808 u112 112),(R Z5445 u100 100),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1756,(R Z7108 u92 92),Z1756,Z1756⟩,(R u121 Z2547 121)⟩,⟨⟨(R u7 Z303 7),Z4340,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1058,Z5648,Z1058,Z1058⟩,⟨Z1928,Z7383,Z1928,Z1928⟩,(R Z2848 u56 56)⟩,⟨⟨(R Z464 u12 12),Z4924,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1288,Z6767,Z1288,Z1288⟩,⟨(R u121 Z2117 121),(R Z7643 u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3352⟩,⟨⟨Z647,Z5275,Z647,Z647⟩,⟨(R u126 Z1539 126),Z6901,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2264 u12 12),Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z866 20),(R Z5492 u112 112),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1817,Z7172,Z1817,Z1817⟩,Z2623⟩,⟨⟨(R u71 Z325 71),Z4416,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u88 Z1105 88),(R (R Z5691 u100 100) u112 112),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z1968,(R Z7451 u92 92),Z1968,Z1968⟩,(R u120 (R u88 Z2914 88) 120)⟩,⟨⟨Z491,Z4964,Z491,Z491⟩,⟨Z1347,Z6809,Z1347,Z1347⟩,⟨Z2167,(R Z7748 u92 92),Z2167,Z2167⟩,Z3412⟩,⟨⟨Z681,(R Z5320 u112 112),Z681,Z681⟩,⟨(R u127 Z1583 127),Z6940,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2323,Z3644⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4064,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z924 20),Z5555,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1834,Z7267,Z1834,Z1834⟩,Z2658⟩,⟨⟨(R u71 Z361 71),(R Z4508 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5770 u112 112),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u7 Z1997 7),(R Z7527 u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z538,(R (R Z4995 u100 100) u112 112),Z538,Z538⟩,⟨Z1395,Z6851,Z1395,Z1395⟩,⟨Z2198,(R Z7768 u92 92),Z2198,Z2198⟩,Z3451⟩,⟨⟨Z705,(R Z5359 u100 100),Z705,Z705⟩,⟨(R u88 Z1634 88),(R Z6999 u92 92),(R u88 Z1634 88),(R u88 Z1634 88)⟩,(R u126 Z2391 126),Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z716 7),(R Z5375 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z7018,Z1659,Z1659⟩,Z2402⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4106,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,(R Z5570 u112 112),Z958,Z958⟩,⟨Z1839,Z7298,Z1839,Z1839⟩,Z2666⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z4562 u112 112),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u71 Z1171 71),(R Z5797 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z7557,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u64 Z3088 64)⟩,⟨⟨(R u76 Z577 76),(R Z5014 u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u20 Z1403 20),Z6860,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2213,Z7798,Z2213,Z2213⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,(R Z5424 u112 112),Z758,Z758⟩,⟨Z1723,(R Z7072 u92 92),Z1723,Z1723⟩,Z2472⟩,⟨⟨Z288,Z4296,Z288,Z288⟩,⟨(R (R u20 Z992 20) u24 24),Z5615,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1908,(R Z7354 u92 92),Z1908,Z1908⟩,Z2758⟩,⟨⟨(R u65 Z424 65),(R Z4655 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z6717,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2072 120),Z7598,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z621,(R Z5228 u112 112),Z621,Z621⟩,⟨Z1487,Z6889,Z1487,Z1487⟩,⟨Z2242,Z7849,Z2242,Z2242⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),Z5464,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,(R Z7132 u92 92),Z1768,Z1768⟩,(R u114 Z2590 114)⟩,⟨⟨(R u7 Z312 7),Z4362,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1072,(R (R Z5665 u100 100) u112 112),Z1072,Z1072⟩,⟨(R (R Z1949 u46 46) u54 54),Z7409,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u120 Z2855 120)⟩,⟨⟨Z473,Z4939,Z473,Z473⟩,⟨(R (R Z1314 u30 30) u58 58),Z6779,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z7671,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373⟩,⟨⟨Z653,(R Z5293 u112 112),Z653,Z653⟩,⟨(R u126 Z1546 126),Z6923,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u76 Z2272 76),Z3606⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨(R u114 Z897 114),Z5516,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1823,(R Z7205 u92 92),Z1823,Z1823⟩,Z2635⟩,⟨⟨(R u71 Z330 71),(R Z4442 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u88 Z1114 88),Z5723,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R Z1976 u118 118),Z7492,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z518 u12 12),(R Z4972 u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1364,(R Z6819 u92 92),Z1364,Z1364⟩,⟨Z2180,(R Z7753 u92 92),Z2180,Z2180⟩,Z3422⟩,⟨⟨Z689,Z5341,Z689,Z689⟩,⟨Z1590,(R Z6961 u92 92),Z1590,Z1590⟩,Z2334,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),(R Z5383 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z7054,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u127 Z2439 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4204,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z968 u84 84),(R Z5588 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,Z7302,Z1879,Z1879⟩,(R u20 Z2686 20)⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4590,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u88 Z1210 88),Z5812,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u71 Z2022 71),(R Z7568 u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u76 Z587 76),Z5027,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u20 Z1412 20),Z6867,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2220,Z7810,Z2220,Z2220⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z783 u12 12),Z5434,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1736 u50 50),Z7077,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u57 Z2518 57)⟩,⟨⟨Z293,Z4314,Z293,Z293⟩,⟨Z1032,Z5623,Z1032,Z1032⟩,⟨Z1919,(R Z7358 u92 92),Z1919,Z1919⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u65 Z431 65),(R Z4668 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z6729,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z7610,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3323⟩,⟨⟨Z631,(R Z5248 u100 100),Z631,Z631⟩,⟨(R Z1497 u125 125),Z6894,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2247,Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R Z5474 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,Z7147,Z1790,Z1790⟩,(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z317 7),(R Z4376 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R Z5675 u100 100),Z1076,Z1076⟩,⟨Z1954,(R Z7444 u92 92),Z1954,Z1954⟩,(R u127 (R u120 Z2860 120) 127)⟩,⟨⟨(R u76 Z479 76),Z4953,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1336 u92 92) u122 122),Z6793,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2151,(R Z7737 u92 92),Z2151,Z2151⟩,Z3382⟩,⟨⟨(R Z673 u30 30),Z5308,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1558,Z6928,Z1558,Z1558⟩,Z2295,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 Z909 114),(R Z5528 u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1827,Z7225,Z1827,Z1827⟩,Z2642⟩,⟨⟨Z334,Z4462,Z334,Z334⟩,⟨(R u7 Z1141 7),(R Z5736 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R Z7502 u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u76 Z523 76),Z4981,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1379,(R Z6842 u92 92),Z1379,Z1379⟩,⟨(R Z2187 u122 122),(R Z7758 u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3428⟩,⟨⟨Z695,(R Z5345 u112 112),Z695,Z695⟩,⟨(R u127 Z1595 127),(R Z6972 u92 92),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2344 u125 125),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3721,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z739 71),(R Z5390 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z7059,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u127 Z2444 127)⟩,⟨⟨Z267,Z4236,Z267,Z267⟩,⟨(R u20 Z974 20),(R Z5594 u100 100),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1895,(R Z7322 u92 92),Z1895,Z1895⟩,(R u120 (R u114 Z2703 114) 120)⟩,⟨⟨(R u1 Z395 1),Z4614,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u120 (R u88 Z1223 88) 120),Z5833,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2041,(R Z7589 u92 92),Z2041,Z2041⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5040 u112 112),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6879,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2228,Z7825,Z2228,Z2228⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z796 76),Z5439,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u114 Z1744 114),(R Z7097 u92 92),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u121 (R u114 Z2541 114) 121)⟩,⟨⟨Z297,Z4328,Z297,Z297⟩,⟨Z1053,(R Z5634 u112 112),Z1053,Z1053⟩,⟨Z1923,Z7373,Z1923,Z1923⟩,Z2825⟩,⟨⟨Z459,Z4704,Z459,Z459⟩,⟨(R u121 Z1279 121),Z6746,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),Z7627,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3333⟩,⟨⟨Z638,Z5268,Z638,Z638⟩,⟨(R u126 Z1533 126),Z6898,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2254,Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z5486,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),Z7165,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2616⟩,⟨⟨(R u71 Z321 71),Z4404,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5685 u100 100),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z1961,(R Z7448 u92 92),Z1961,Z1961⟩,(R u127 Z2868 127)⟩,⟨⟨Z483,(R Z4959 u112 112),Z483,Z483⟩,⟨(R (R Z1340 u92 92) u122 122),Z6802,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7743 u92 92),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5317,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1579 u63 63),(R Z6936 u92 92),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2319 u46 46) u61 61),Z3637⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3931,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z918 20),(R Z5544 u112 112),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1831,(R Z7255 u92 92),Z1831,Z1831⟩,Z2649⟩,⟨⟨(R u7 Z339 7),(R (R Z4486 u100 100) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5759,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),(R Z7524 u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z531,Z4987,Z531,Z531⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z6846 u92 92),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2193,(R Z7764 u92 92),Z2193,Z2193⟩,Z3445⟩,⟨⟨Z701,(R Z5353 u100 100),Z701,Z701⟩,⟨Z1606,(R Z6995 u92 92),Z1606,Z1606⟩,(R u126 Z2380 126),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z746 71),(R Z5401 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z7064,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2461⟩,⟨⟨Z272,Z4262,Z272,Z272⟩,⟨(R u20 Z984 20),Z5608,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1900,Z7338,Z1900,Z1900⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u65 Z415 65),Z4632,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5864,Z1235,Z1235⟩,⟨(R Z2054 u56 56),(R Z7593 u92 92),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z599,(R Z5201 u112 112),Z599,Z599⟩,⟨Z1479,Z6885,Z1479,Z1479⟩,⟨(R Z2238 u123 123),Z7838,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,(R (R Z5447 u100 100) u112 112),Z811,Z811⟩,⟨(R u114 Z1757 114),(R Z7128 u92 92),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 Z304 7),(R Z4342 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1060,(R Z5653 u100 100),Z1060,Z1060⟩,⟨Z1931,Z7384,Z1931,Z1931⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨(R u76 Z467 76),Z4927,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1302,(R Z6769 u92 92),Z1302,Z1302⟩,⟨(R u121 Z2119 121),(R Z7646 u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3353⟩,⟨⟨Z649,(R Z5278 u112 112),Z649,Z649⟩,⟨(R u126 Z1541 126),Z6918,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2266 u12 12),Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z869,Z5501,Z869,Z869⟩,⟨Z1819,Z7173,Z1819,Z1819⟩,Z2625⟩,⟨⟨(R u71 Z326 71),(R Z4422 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1107,(R Z5700 u100 100),Z1107,Z1107⟩,⟨(R Z1971 u118 118),Z7481,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u120 (R u88 Z2923 88) 120)⟩,⟨⟨Z493,Z4966,Z493,Z493⟩,⟨Z1349,Z6811,Z1349,Z1349⟩,⟨Z2169,(R Z7749 u92 92),Z2169,Z2169⟩,Z3413⟩,⟨⟨Z683,Z5325,Z683,Z683⟩,⟨Z1585,Z6941,Z1585,Z1585⟩,Z2325,Z3645⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4072,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u20 Z926 20),Z5557,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1835,Z7293,Z1835,Z1835⟩,(R Z2660 u123 123)⟩,⟨⟨(R u71 Z362 71),(R Z4528 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5772 u112 112),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u71 Z2007 71),(R Z7529 u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z545,(R Z5000 u100 100),Z545,Z545⟩,⟨(R u20 Z1396 20),Z6854,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2204,Z7777,Z2204,Z2204⟩,Z3454⟩,⟨⟨(R u7 Z707 7),(R Z5361 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1635,(R Z7000 u92 92),Z1635,Z1635⟩,(R u126 Z2393 126),Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z719 7),Z5377,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z7025,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2423⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4114,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z964 u84 84),Z5577,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1843,Z7299,Z1843,Z1843⟩,Z2674⟩,⟨⟨(R u71 Z367 71),(R Z4564 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R Z5798 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z7561,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u64 Z3090 64)⟩,⟨⟨(R u76 Z579 76),Z5019,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u20 Z1405 20),Z6861,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2216,Z7799,Z2216,Z2216⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,Z5427,Z774,Z774⟩,⟨Z1730,Z7073,Z1730,Z1730⟩,(R u64 Z2474 64)⟩,⟨⟨Z289,Z4298,Z289,Z289⟩,⟨(R u20 Z994 20),(R Z5618 u112 112),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1909,(R Z7355 u92 92),Z1909,Z1909⟩,Z2761⟩,⟨⟨(R u65 Z427 65),(R Z4656 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z6718,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7601,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3317⟩,⟨⟨Z625,Z5233,Z625,Z625⟩,⟨Z1490,(R Z6891 u92 92),Z1490,Z1490⟩,Z2243,Z3563⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3809,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R Z5466 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z7133 u92 92),Z1773,Z1773⟩,(R u114 Z2596 114)⟩,⟨⟨(R u7 Z314 7),Z4364,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1073,(R Z5668 u100 100),Z1073,Z1073⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7413 u92 92),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u127 (R u120 Z2856 120) 127)⟩,⟨⟨Z476,(R Z4945 u112 112),Z476,Z476⟩,⟨Z1319,Z6780,Z1319,Z1319⟩,⟨(R u121 Z2128 121),Z7674,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375⟩,⟨⟨Z654,(R Z5294 u112 112),Z654,Z654⟩,⟨Z1547,Z6925,Z1547,Z1547⟩,(R u76 Z2278 76),Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 Z899 114),Z5519,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1824,Z7206,Z1824,Z1824⟩,Z2637⟩,⟨⟨(R u71 Z331 71),(R Z4444 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u88 Z1116 88),Z5730,(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z1977,Z7494,Z1977,Z1977⟩,(R u57 Z2945 57)⟩,⟨⟨Z519,Z4977,Z519,Z519⟩,⟨Z1365,(R Z6839 u92 92),Z1365,Z1365⟩,⟨(R Z2183 u122 122),(R Z7754 u92 92),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3424⟩,⟨⟨Z690,Z5342,Z690,Z690⟩,⟨Z1591,Z6962,Z1591,Z1591⟩,Z2336,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),Z5385,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z7055,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2440⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4208 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,(R Z5589 u100 100),Z969,Z969⟩,⟨Z1885,Z7303,Z1885,Z1885⟩,(R u120 (R u114 Z2693 114) 120)⟩,⟨⟨Z387,(R Z4594 u112 112),Z387,Z387⟩,⟨(R u120 (R u88 Z1212 88) 120),(R Z5818 u112 112),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨(R u71 Z2023 71),Z7574,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u76 Z590 76),(R Z5029 u112 112),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1447,Z6874,Z1447,Z1447⟩,⟨Z2222,Z7813,Z2222,Z2222⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z785 76),Z5435,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1737 u50 50),Z7078,(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R u57 Z2522 57)⟩,⟨⟨Z294,Z4318,Z294,Z294⟩,⟨Z1046,(R Z5625 u112 112),Z1046,Z1046⟩,⟨Z1920,(R Z7359 u92 92),Z1920,Z1920⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z436,Z4696,Z436,Z436⟩,⟨(R u121 Z1274 121),Z6732,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),Z7614,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3324⟩,⟨⟨Z632,(R (R Z5251 u100 100) u112 112),Z632,Z632⟩,⟨(R Z1498 u125 125),Z6895,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2248,Z3569⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),Z5476,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z7148,Z1791,Z1791⟩,(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨⟨(R u71 Z318 71),Z4392,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R Z5676 u100 100),Z1082,Z1082⟩,⟨Z1955,(R Z7445 u92 92),Z1955,Z1955⟩,(R u127 Z2862 127)⟩,⟨⟨(R u76 Z480 76),(R Z4954 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z6796 u92 92),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7739 u92 92),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5314,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1564,Z6932,Z1564,Z1564⟩,Z2310,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z910 114),(R Z5530 u100 100),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1828,(R Z7252 u92 92),Z1828,Z1828⟩,Z2643⟩,⟨⟨(R u7 Z335 7),Z4464,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5745,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z7506,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 Z525 76),Z4982,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1384,(R Z6843 u92 92),Z1384,Z1384⟩,⟨(R Z2188 u122 122),(R Z7759 u92 92),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3430⟩,⟨⟨Z696,Z5347,Z696,Z696⟩,⟨(R u127 Z1597 127),Z6976,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R Z2345 u125 125),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),Z5395,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z7061,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u127 Z2446 127)⟩,⟨⟨Z268,Z4246,Z268,Z268⟩,⟨(R u20 Z978 20),(R Z5596 u100 100),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1897,Z7328,Z1897,Z1897⟩,Z2719⟩,⟨⟨(R u1 Z396 1),Z4616,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R Z5843 u112 112),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2048,(R Z7590 u92 92),Z2048,Z2048⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5047,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6880,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2230,Z7827,Z2230,Z2230⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z798,Z5441,Z798,Z798⟩,⟨(R u114 Z1746 114),Z7102,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u121 (R u114 Z2542 114) 121)⟩,⟨⟨Z298,Z4330,Z298,Z298⟩,⟨Z1054,(R Z5636 u112 112),Z1054,Z1054⟩,⟨Z1924,Z7377,Z1924,Z1924⟩,Z2838⟩,⟨⟨(R Z461 u12 12),Z4714,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1280 121),(R Z6754 u92 92),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2112 121),Z7628,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3337⟩,⟨⟨Z644,(R Z5270 u112 112),Z644,Z644⟩,⟨(R u126 Z1535 126),Z6899,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2256,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,(R Z5489 u112 112),Z859,Z859⟩,⟨(R Z1815 u100 100),Z7167,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2619⟩,⟨⟨(R u71 Z322 71),Z4408,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u88 Z1103 88),(R (R Z5688 u100 100) u112 112),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z1963,(R Z7449 u92 92),Z1963,Z1963⟩,(R u120 Z2910 120)⟩,⟨⟨Z484,Z4961,Z484,Z484⟩,⟨Z1341,Z6804,Z1341,Z1341⟩,⟨Z2164,(R Z7745 u92 92),Z2164,Z2164⟩,Z3390⟩,⟨⟨Z679,Z5318,Z679,Z679⟩,⟨Z1580,Z6937,Z1580,Z1580⟩,(R (R Z2320 u46 46) u61 61),Z3641⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,⟨(R u20 Z919 20),Z5549,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1832,Z7261,Z1832,Z1832⟩,Z2651⟩,⟨⟨(R u7 Z341 7),(R (R Z4488 u100 100) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z5766,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),(R Z7525 u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z532,Z4989,Z532,Z532⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z6847 u92 92),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2194,(R Z7765 u92 92),Z2194,Z2194⟩,Z3446⟩,⟨⟨Z702,(R Z5354 u100 100),Z702,Z702⟩,⟨Z1612,(R Z6996 u92 92),Z1612,Z1612⟩,(R u126 Z2382 126),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),Z5408,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z7068,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u64 Z2462 64)⟩,⟨⟨Z285,Z4264,Z285,Z285⟩,⟨(R u20 Z985 20),(R Z5610 u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1902,Z7339,Z1902,Z1902⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u65 Z418 65),Z4642,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z6713,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2055 u56 56),(R Z7594 u92 92),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z603,Z5206,Z603,Z603⟩,⟨Z1481,Z6886,Z1481,Z1481⟩,⟨(R Z2239 u123 123),Z7843,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R Z5452 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1758 114),(R Z7129 u92 92),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u7 Z305 7),(R Z4344 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1064,(R (R Z5656 u100 100) u112 112),Z1064,Z1064⟩,⟨Z1937,Z7388,Z1937,Z1937⟩,(R u120 Z2852 120)⟩,⟨⟨(R u76 Z469 76),(R Z4930 u112 112),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6770,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2121 121),(R Z7648 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3355⟩,⟨⟨Z650,Z5283,Z650,Z650⟩,⟨(R u126 Z1542 126),Z6919,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2267 u12 12),Z3594⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z875 20),Z5504,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1820,Z7176,Z1820,Z1820⟩,Z2626⟩,⟨⟨(R u71 Z327 71),Z4428,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R Z5703 u100 100),Z1108,Z1108⟩,⟨(R Z1973 u118 118),Z7484,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩,⟨⟨(R Z514 u12 12),Z4968,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1355,Z6814,Z1355,Z1355⟩,⟨Z2171,(R Z7750 u92 92),Z2171,Z2171⟩,Z3415⟩,⟨⟨Z684,(R Z5333 u112 112),Z684,Z684⟩,⟨(R u127 Z1586 127),Z6942,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2326,Z3647⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4076 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z928,(R Z5559 u112 112),Z928,Z928⟩,⟨Z1836,Z7294,Z1836,Z1836⟩,(R Z2661 u123 123)⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4546,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z5781,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u71 Z2010 71),(R Z7530 u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z573 76),(R Z5005 u112 112),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1398,Z6856,Z1398,Z1398⟩,⟨Z2207,Z7780,Z2207,Z2207⟩,Z3456⟩,⟨⟨(R u7 Z710 7),(R Z5366 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u88 Z1640 88),Z7007,(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R u126 Z2394 126),Z3694⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33747 ok33747)
